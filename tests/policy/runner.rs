// Exhaust the control flow of small forward-only tapes independently of
// which expressions the compiler can emit. One bit per instruction
// models every possible sequence of predicate results.
#[allow(dead_code, unused_imports)]
mod policy;
mod source;
use policy::{Atom, Edge, Test};

fn extend(code: &mut Vec<Test>, left: usize, answers: &mut String) {
    if left == 0 {
        policy::validate(code, code.len()).unwrap();
        for bits in 0..1usize << code.len() {
            let answer = policy::run(code, |atom| {
                let Atom::Member(pc, _) = atom else {
                    unreachable!()
                };
                bits & (1 << pc) != 0
            })
            .unwrap();
            answers.push(if answer { '1' } else { '0' });
        }
        return;
    }
    let edges = || {
        [Edge::Stop(false), Edge::Stop(true)]
            .into_iter()
            .chain((0..left - 1).map(Edge::Skip))
    };
    for yes in edges() {
        for no in edges() {
            code.push(Test {
                atom: Atom::Member(code.len(), "x"),
                yes,
                no,
            });
            extend(code, left - 1, answers);
            code.pop();
        }
    }
}

fn main() {
    let mut answers = String::new();
    for size in 1..=4 {
        extend(&mut Vec::new(), size, &mut answers);
    }
    assert_eq!(answers.len(), 235160);
    println!("{answers}");
}
