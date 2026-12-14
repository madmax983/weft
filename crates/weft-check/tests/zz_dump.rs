use std::{fs, path::Path};
use weft_check::check_source;
use weft_sema::Options;
#[test]
fn g20_dump() {
    let file = std::env::var("G13_FILE").unwrap();
    let name = std::env::var("G13_FN").unwrap();
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/programs")
        .join(&file);
    let src = fs::read_to_string(&path).unwrap();
    let c = check_source("t.wf", &src, Options::from_markers(&src));
    let built = weft_sema::irbuild::build(&c.analysis);
    let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
    let comps = comps.unwrap();
    for comp in &comps {
        if comp.facts.name != name {
            continue;
        }
        if std::env::var("G13_VARS").is_ok() {
            for k in comp.emitted.vars.keys() {
                println!("var {:?} = {:?}", comp.emitted.vars.get(k), k);
            }
            for (i, cl) in prog.program.closures.iter().enumerate() {
                println!("closure {i}: {:?}", cl.captures);
            }
        }
        let gen = weft_check::invalidated_at(&comp.facts).unwrap();
        for (k, m) in weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen)
            .unwrap()
            .into_iter()
            .enumerate()
        {
            println!("== body {k} nodes {}", m.nodes.len());
            match &m.mirror {
                Ok(b) => {
                    for (n, d) in b.nodes.iter().enumerate() {
                        println!(
                            "{n}: {:?} succ {:?} kill {:?} uses {:?} gen {:?}",
                            d.instr, d.succs, d.kill, d.uses, d.gen
                        );
                    }
                    println!("params {:?} clos {:?}", b.params, b.clos);
                    println!(
                        "errors {:?} accepts {}",
                        weft_verified::ir_embed::embed_errors(b),
                        weft_verified::ir_embed::accepts(b)
                    );
                }
                Err(e) => println!("OUT {e}"),
            }
        }
    }
}
