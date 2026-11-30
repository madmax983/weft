//! Source text with line lookup for diagnostics.
//!
//! A unit can have more than one file: the root file and its module files
//! (`mod name`). The source of a unit puts the text of each file one after the
//! other, so that each byte of the unit has its own offset. A span is then
//! unique in its unit, and it tells which file it is in. This is the source map
//! of `rustc`.

use crate::ast::Span;

/// A named source text with a line index. It holds one or more files.
#[derive(Clone, Debug)]
pub struct SourceFile {
    /// The name of the first file, as shown in diagnostics.
    pub name: String,
    /// The text of all the files, one after the other.
    pub text: String,
    line_starts: Vec<u32>,
    parts: Vec<Part>,
}

/// One file in a [`SourceFile`].
#[derive(Clone, Debug)]
struct Part {
    /// The file name, as shown in diagnostics.
    name: String,
    /// The offset of the first byte of the file.
    base: u32,
    /// The length of the file text.
    len: usize,
    /// The index in `line_starts` of the first line of the file.
    first_line: usize,
}

impl SourceFile {
    /// Makes a source file and indexes its lines.
    pub fn new(name: impl Into<String>, text: impl Into<String>) -> Self {
        let name = name.into();
        let mut f = Self {
            name: name.clone(),
            text: String::new(),
            line_starts: Vec::new(),
            parts: Vec::new(),
        };
        f.push_part(name, text);
        f
    }

    /// Adds the text of one more file after the current text. Returns the
    /// offset of its first byte: parse the file at this offset
    /// ([`parse_file_in`](crate::parse_file_in)). A line break goes between two
    /// files, so that each file starts on a new line.
    pub fn push_part(&mut self, name: impl Into<String>, text: impl Into<String>) -> u32 {
        if !self.text.is_empty() && !self.text.ends_with('\n') {
            self.text.push('\n');
        }
        let base = u32::try_from(self.text.len()).unwrap_or(u32::MAX);
        let text = text.into();
        self.parts.push(Part {
            name: name.into(),
            base,
            len: text.len(),
            first_line: 0,
        });
        self.text.push_str(&text);
        self.index_lines();
        base
    }

    /// Makes the line index again from the parts.
    fn index_lines(&mut self) {
        self.line_starts.clear();
        for p in &mut self.parts {
            p.first_line = self.line_starts.len();
            self.line_starts.push(p.base);
            let lo = p.base as usize;
            let hi = lo + p.len;
            for (i, b) in self.text.as_bytes()[lo..hi].iter().enumerate() {
                if *b == b'\n' && lo + i + 1 < hi {
                    self.line_starts
                        .push(u32::try_from(lo + i + 1).unwrap_or(u32::MAX));
                }
            }
        }
        if self.text.ends_with('\n') {
            // The empty line after the last line break.
            self.line_starts
                .push(u32::try_from(self.text.len()).unwrap_or(u32::MAX));
        }
    }

    /// Returns the part that holds byte offset `offset`.
    fn part(&self, offset: u32) -> Option<&Part> {
        let i = self.parts.partition_point(|p| p.base <= offset);
        self.parts.get(i.saturating_sub(1))
    }

    /// Returns the number of files.
    pub fn file_count(&self) -> usize {
        self.parts.len()
    }

    /// Returns the name of the file that holds byte offset `offset`.
    pub fn name_at(&self, offset: u32) -> &str {
        self.part(offset).map_or(&self.name, |p| &p.name)
    }

    /// Returns the text of the first file.
    pub fn root_text(&self) -> &str {
        let len = self.parts.first().map_or(self.text.len(), |p| p.len);
        &self.text[..len]
    }

    /// Returns the 1-based line and column of a byte offset, in the file that
    /// holds the offset.
    pub fn line_col(&self, offset: u32) -> (usize, usize) {
        let line = match self.line_starts.binary_search(&offset) {
            Ok(i) => i,
            Err(i) => i.saturating_sub(1),
        };
        // The empty line after the last line break of a file has the offset
        // of the next file. The next file holds that offset.
        let first = self.part(offset).map_or(0, |p| p.first_line);
        let line = line.max(first);
        let start = self.line_starts.get(line).copied().unwrap_or(0);
        (line - first + 1, offset.saturating_sub(start) as usize + 1)
    }

    /// Returns the 1-based line of the start of a span, in the file that
    /// holds the span.
    pub fn line(&self, span: Span) -> usize {
        self.line_col(span.lo).0
    }

    /// Returns where byte offset `at` is, as a note shows it: the line, and
    /// also the file name when `at` is in another file than `from`.
    pub fn line_ref(&self, at: u32, from: u32) -> String {
        let line = self.line_col(at).0;
        let (here, there) = (self.part(at), self.part(from));
        match here {
            Some(p) if there.is_none_or(|t| t.base != p.base) => format!("{}:{line}", p.name),
            _ => line.to_string(),
        }
    }

    /// Returns the text of a 1-based line of the first file, without the line
    /// break.
    pub fn line_text(&self, line: usize) -> &str {
        let last = self
            .parts
            .get(1)
            .map_or(self.line_starts.len(), |p| p.first_line);
        if line == 0 || line > last {
            return "";
        }
        let Some(&start) = self.line_starts.get(line - 1) else {
            return "";
        };
        let end = self
            .line_starts
            .get(line)
            .map_or(self.text.len(), |&e| e as usize);
        self.text[start as usize..end].trim_end_matches(['\n', '\r'])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn line_col_finds_lines() {
        let f = SourceFile::new("t", "ab\ncd\n");
        assert_eq!(f.line_col(0), (1, 1));
        assert_eq!(f.line_col(3), (2, 1));
        assert_eq!(f.line_col(4), (2, 2));
        assert_eq!(f.line_text(2), "cd");
        assert_eq!(f.line_text(9), "");
    }

    #[test]
    fn each_part_counts_its_own_lines() {
        let mut f = SourceFile::new("main.wf", "mod log\nfn main() {}\n");
        let base = f.push_part("log.wf", "fn a() {}\nfn b() {}");
        assert_eq!(base, 21);
        assert_eq!(f.name_at(0), "main.wf");
        assert_eq!(f.name_at(20), "main.wf");
        assert_eq!(f.name_at(base), "log.wf");
        assert_eq!(f.line_col(8), (2, 1));
        assert_eq!(f.line_col(base), (1, 1));
        assert_eq!(f.line_col(base + 10), (2, 1));
        assert_eq!(f.line_col(base + 13), (2, 4));
        assert_eq!(f.line_ref(base + 10, 0), "log.wf:2");
        assert_eq!(f.line_ref(8, 0), "2");
        assert_eq!(f.root_text(), "mod log\nfn main() {}\n");
        assert_eq!(f.file_count(), 2);
    }

    #[test]
    fn a_line_break_goes_between_parts() {
        let mut f = SourceFile::new("a.wf", "mod b");
        let base = f.push_part("b.wf", "fn x() {}\n");
        assert_eq!(base, 6);
        assert_eq!(&f.text[base as usize..], "fn x() {}\n");
        assert_eq!(f.line_col(base), (1, 1));
        assert_eq!(f.line_col(4), (1, 5));
        assert_eq!(f.root_text(), "mod b");
    }
}
