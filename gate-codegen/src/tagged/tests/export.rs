//! Test-only export of the graph before reduction, the optimized graph,
//! and the actual Rust bodies passed to rustc by check_emitted.
use super::*;
use std::path::PathBuf;

fn directory(name: &str) -> Option<PathBuf> {
    let dir = PathBuf::from(std::env::var_os("GATE_TDFA_FIXTURES")?).join(name);
    fs::create_dir_all(&dir).unwrap();
    Some(dir)
}

pub(super) fn body(fixture: &str, backend: &str, rust: &str) {
    if let Some(dir) = directory(fixture) {
        fs::write(dir.join(format!("{backend}.rs")), rust).unwrap();
    }
}

pub(super) fn graph(fixture: &str, stage: &str, graph: &Graph, groups: &[usize]) {
    if let Some(dir) = directory(fixture) {
        let out = fs::File::create(dir.join(format!("{stage}.json"))).unwrap();
        reference::write_graph(std::io::BufWriter::new(out), graph, groups).unwrap();
    }
}
