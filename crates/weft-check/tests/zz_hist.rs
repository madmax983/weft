#![allow(clippy::unwrap_used, clippy::expect_used)]
use std::fs;
use std::path::Path;
use weft_check::check_source;
use weft_check::proof::coverage;
use weft_sema::Options;

#[test]
fn zz_hist() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let only = std::env::var("ZZ_ONLY").ok();
    let mut paths: Vec<_> = fs::read_dir(root.join("tests/programs"))
        .unwrap()
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "wf"))
        .filter(|p| {
            only.as_ref()
                .is_none_or(|o| o.split(',').any(|o| p.to_string_lossy().contains(o)))
        })
        .collect();
    paths.sort();
    let mut out = String::new();
    for path in paths {
        let src = fs::read_to_string(&path).unwrap();
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        let c = check_source(&name, &src, Options::from_markers(&src));
        let cov = coverage(&c);
        for (j, k, class) in cov.classes(&c) {
            let f = &cov.functions[j];
            let b = &f.bodies[k];
            let why: Vec<String> = b
                .unproved()
                .map(|(c, u)| format!("{} {}: {}", c.name(), u.kind(), u.reason()))
                .collect();
            out.push_str(&format!(
                "{}\t{name}\t{}\t{k}\t{}\n",
                class.name(),
                f.name,
                why.join(" + ")
            ));
        }
    }
    fs::write(std::env::var("ZZ_OUT").unwrap(), out).unwrap();
}
