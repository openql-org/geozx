// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
//! The red identity X(0) = wire, derived from each minimal ruleset. Together with the
//! completeness of the rulesets that contain it, this gives completeness of the minimal
//! ones. Every derivation is a list of rules and pictures, and only the rules decide.
use geozx::{
    rewrite::{Verification, axiom::*},
    *,
};
use std::collections::BTreeMap;
use std::sync::Arc;

const WORK: usize = 1_000_000;
const ZERO: RationalPhase = RationalPhase::ZERO;
fn phase(text: &str) -> RationalPhase {
    let mut parts = text.split('/').map(|n| n.parse().unwrap());
    let n = parts.next().unwrap();
    RationalPhase::new(n, parts.next().unwrap_or(1)).unwrap()
}
/// A diagram from paths such as `i-h1-z1:1/2-o`. The first letter of a name gives its kind
/// (z, x, h, or the input and output boundaries i and o), and a phase follows a colon at
/// the first use. The words s, t, and p are the closed diagrams X(0) - Z(0), X(0) - Z(0)
/// with three wires, and X(pi) - Z(0).
fn picture(text: &str) -> Graph {
    let mut graph = Graph::default();
    let site = graph.space().standard_site().unwrap();
    let mut names = BTreeMap::new();
    for (k, word) in text.split_whitespace().enumerate() {
        let path = match word {
            "s" => format!("xs{k}-zs{k}"),
            "t" => format!("xs{k}-zs{k}-xs{k}-zs{k}"),
            "p" => format!("xs{k}:1-zs{k}"),
            _ => word.to_string(),
        };
        let mut last = None;
        for part in path.split('-') {
            let (name, angle) = part.split_once(':').unwrap_or((part, "0"));
            let id = *names.entry(name.to_string()).or_insert_with(|| {
                let (kind, angle) = match &name[..1] {
                    "z" => (NodeKind::ZSpider, Some(phase(angle))),
                    "x" => (NodeKind::XSpider, Some(phase(angle))),
                    "h" => (NodeKind::Hadamard, None),
                    _ => (NodeKind::Boundary, None),
                };
                graph.add_node(kind, site, angle).unwrap()
            });
            if let Some(last) = last {
                graph.add_edge(last, id, EdgeKind::Plain).unwrap();
            }
            last = Some(id);
        }
    }
    let ends = |letter| {
        let named = names.iter().filter(|(name, _)| name.starts_with(letter));
        named.map(|(_, id)| *id).collect::<Vec<_>>()
    };
    let (inputs, outputs) = (ends('i'), ends('o'));
    graph.set_boundaries(inputs, outputs).unwrap();
    graph
}
/// Kinds, phases, and neighbors of all nodes, to discard different diagrams quickly.
fn signature(graph: &Graph) -> Vec<String> {
    let label = |id| {
        let node = graph.node(id).unwrap();
        format!("{:?}{:?}", node.kind, node.phase)
    };
    let nodes = graph.nodes().map(|(id, _)| {
        let mut near = vec![];
        for port in graph.ports(id).unwrap() {
            near.push(label(
                graph.edge(port.edge).unwrap().endpoints[1 - port.end],
            ));
        }
        near.sort();
        format!("{} {near:?}", label(id))
    });
    let mut nodes: Vec<_> = nodes.collect();
    nodes.sort();
    nodes
}
/// The occurrence with every order of the legs at each node, or of the ends of a wire.
fn leg_orders(graph: &Graph, at: &Occurrence) -> Vec<Occurrence> {
    let host = |port: &Port| graph.edge(port.edge).unwrap().endpoints[port.end];
    let mut orders: Vec<Vec<Port>> = vec![vec![]];
    for leg in &at.legs {
        let mut next: Vec<Vec<Port>> = vec![];
        for order in &orders {
            let free = at.legs.iter().filter(|p| !order.contains(p));
            for port in free.filter(|p| at.nodes.is_empty() || host(p) == host(leg)) {
                next.push([&order[..], &[*port]].concat());
            }
        }
        orders = next;
    }
    let with = |legs| Occurrence { legs, ..at.clone() };
    orders.into_iter().map(with).collect()
}
/// Prove an equation by the given rules, each leading to the next picture.
fn prove(start: &str, steps: &[(Step, &str)]) -> Arc<Lemma> {
    let mut proof = Derivation::new(&picture(start)).unwrap();
    for (step, text) in steps {
        let target = picture(text);
        let wanted = signature(&target);
        let found = find_occurrences(proof.current(), step.clone(), 1000, WORK).unwrap();
        let orders = found.iter().flat_map(|at| leg_orders(proof.current(), at));
        let at = orders.into_iter().find(|at| {
            let mut graph = proof.current().clone();
            apply(&mut graph, step.clone(), at, Verification::NotRequested).unwrap();
            signature(&graph) == wanted && same_diagram(&graph, &target, WORK).unwrap()
        });
        let at = at.unwrap_or_else(|| panic!("no step to {text}"));
        proof
            .step(step.clone(), &at, Verification::NotRequested)
            .unwrap();
    }
    // Both ends also have equal matrices.
    let end = picture(steps.last().unwrap().1);
    let limits = EvaluationLimits::default();
    assert_eq!(evaluate(proof.start(), limits), evaluate(&end, limits));
    Lemma::new(proof, &end, WORK).unwrap()
}
fn by(step: impl Into<Step>) -> Step {
    step.into()
}
fn back(step: impl Into<Step>) -> Step {
    step.into().reversed()
}
fn fuse(alpha: &str, beta: &str, legs: [usize; 2]) -> Axiom {
    Axiom::S1 {
        alpha: phase(alpha),
        beta: phase(beta),
        legs,
        wires: 1,
    }
}
fn color(alpha: &str, legs: usize) -> Axiom {
    Axiom::H {
        alpha: phase(alpha),
        legs,
    }
}

/// H - X(0) - H = wire, from H and S2 only.
fn sandwich() -> Arc<Lemma> {
    let steps = [(by(color("0", 2)), "i-z1-o"), (by(Axiom::S2), "i-o")];
    prove("i-h1-x1-h2-o", &steps)
}
/// X(0) and H on a wire commute.
fn commute(sandwich: &Arc<Lemma>) -> Arc<Lemma> {
    let steps = [
        (back(sandwich), "i-h1-x1-h2-x2-h3-o"),
        (by(sandwich), "i-h1-x1-o"),
    ];
    prove("i-x1-h1-o", &steps)
}

/// Lemmas of the ruleset with E, EU, and EU-ZXZ.
struct Minimal {
    sandwich: Arc<Lemma>,
    /// t p X(0) = wire.
    red: Arc<Lemma>,
}
impl Minimal {
    fn new() -> Self {
        let sandwich = sandwich();
        let commute = commute(&sandwich);
        let steps = [
            (back(&sandwich), "i-h1-x1-h2-x2-o t p"),
            (back(&commute), "i-h1-x1-x2-h2-o t p"),
            (back(Axiom::S2), "i-h1-x1-z1-x2-h2-o t p"),
            (
                back(Axiom::euler_zxz([ZERO; 3]).unwrap()),
                "i-h1-z1-x1-z2-h2-o",
            ),
            (by(Axiom::S2), "i-h1-x1-z2-h2-o"),
            (by(Axiom::S2), "i-h1-x1-h2-o"),
            (by(&sandwich), "i-o"),
        ];
        let red = prove("i-x1-o t p", &steps);
        Self { sandwich, red }
    }
    /// t p X(a) - X(b) = X(a+b), with further legs on both spiders.
    fn red_fusion(&self, a: &str, b: &str, legs: [usize; 2]) -> Arc<Lemma> {
        let sum = phase(a).checked_add(phase(b)).unwrap();
        let sum = format!("{}/{}", sum.numerator(), sum.denominator());
        let count = legs[0] + legs[1];
        // Every leg passes through `inner`; the first legs start at the first spider.
        let draw = |core: &str, ends: [&str; 2], inner: &dyn Fn(usize) -> String| {
            let mut text = core.to_string();
            for k in 0..count {
                let end = ends[usize::from(k >= legs[0])];
                text += &format!(" {end}-{}o{k}", inner(k));
            }
            text
        };
        let plain = |_| String::new();
        let mut steps = vec![];
        let two = ["xa", "xb"];
        let mut pictures = vec![
            (
                back(&self.sandwich),
                draw(&format!("xa:{a}-h1-x1-h2-xb:{b} t p"), two, &plain),
            ),
            (
                by(&self.red),
                draw(&format!("xa:{a}-h1-h2-xb:{b}"), two, &plain),
            ),
        ];
        let some = |done: usize| {
            move |k: usize| {
                let word = format!("h1{k}-x1{k}-h2{k}-");
                if k < done { word } else { String::new() }
            }
        };
        for done in 1..=count {
            let core = format!("xa:{a}-h1-h2-xb:{b}");
            pictures.push((back(&self.sandwich), draw(&core, two, &some(done))));
        }
        let outer = |k: usize| format!("x1{k}-h2{k}-");
        let half = |k: usize| {
            if k < legs[0] {
                outer(k)
            } else {
                some(count)(k)
            }
        };
        pictures.push((
            by(color(a, legs[0] + 1)),
            draw(&format!("za:{a}-h2-xb:{b}"), ["za", "xb"], &half),
        ));
        pictures.push((
            by(color(b, legs[1] + 1)),
            draw(&format!("za:{a}-zb:{b}"), ["za", "zb"], &outer),
        ));
        let core = |kind: &str| format!("{kind}:{sum}");
        let single = |kind: &str| draw(&core(kind), [kind; 2], &outer);
        // A lone name in a picture is a node, also without legs.
        pictures.push((by(fuse(a, b, legs)), single("zc")));
        pictures.push((
            back(Axiom::H {
                alpha: phase(&sum),
                legs: count,
            }),
            draw(&core("xc"), ["xc"; 2], &some(count)),
        ));
        for done in (0..count).rev() {
            pictures.push((
                by(&self.sandwich),
                draw(&core("xc"), ["xc"; 2], &some(done)),
            ));
        }
        for (step, text) in &pictures {
            steps.push((step.clone(), text.as_str()));
        }
        let start = draw(&format!("xa:{a}-xb:{b} t p"), two, &plain);
        prove(&start, &steps)
    }
}
#[test]
fn the_red_identity_follows_from_the_minimal_ruleset() {
    let rules = Minimal::new();
    let red = &rules.red;
    let leaf = &rules.red_fusion("0", "0", [2, 0]);
    // Hopf law with its scalars.
    let hopf = prove(
        "s s x1-z1-x1-o1 z1-o2",
        &[
            (back(red), "s s x1-z1 x1-x2-z1 x1-o1 z1-o2 t p"),
            (back(leaf), "s s x1-z1 x1-x2-z1 x2-x3 x1-o1 z1-o2 t p t p"),
            (
                back(Axiom::S2),
                "s s x1-z1 x1-z2-x2-z1 x2-x3 x1-o1 z1-o2 t p t p",
            ),
            (
                back(fuse("0", "0", [2, 0])),
                "s s x1-z1 x1-z2-x2-z1 z2-z3 x2-x3 x1-o1 z1-o2 t p t p",
            ),
            (by(Axiom::B2), "s x4-o2 x4-z3 x4-z4 z4-o1 z4-x3 t p t p"),
            (by(Axiom::B1), "x5-o1 x6-x4 x4-o2 x4-z3 t p t p"),
            (by(leaf), "x5-o1 z3-x4-o2 t p"),
            (by(red), "x5-o1 z3-o2"),
        ],
    );
    let end = "z1:1/4-x1:7/4";
    let inverse = prove(
        "s t",
        &[
            (back(Axiom::E), &format!("s t {end}")),
            (
                back(&rules.red_fusion("7/4", "0", [1, 0])),
                &format!("s t {end}-x2 t p"),
            ),
            (
                back(&rules.red_fusion("0", "0", [3, 0])),
                &format!("s x3-z3-x3-z3 x3-x4 {end}-x2 t p t p"),
            ),
            (
                back(Axiom::B1),
                &format!("s s x3-z3-x3-z3 x3-z5-x5 {end}-z5 t p t p"),
            ),
            (
                back(&rules.red_fusion("0", "0", [2, 2])),
                &format!("s s x3-z3-x3-x6-z3 x6-z5-x5 {end}-z5 t p t p t p"),
            ),
            (
                by(&hopf),
                &format!("x7-x6-z6 x6-z5-x5 {end}-z5 t p t p t p"),
            ),
            (by(leaf), &format!("z6-x6-z5-x5 {end}-z5 t p t p")),
            (by(red), &format!("z6-z5-x5 {end}-z5 t p")),
            (by(fuse("0", "0", [2, 0])), &format!("z5-x5 {end}-z5 t p")),
            (by(Axiom::S2), &format!("{end}-x5 t p")),
            (by(&rules.red_fusion("7/4", "0", [1, 0])), end),
            (by(Axiom::E), ""),
        ],
    );
    // t p t p is empty.
    let twice = prove(
        "",
        &[
            (back(Axiom::E), end),
            (back(fuse("1/4", "0", [0, 1])), "z1:1/4-z2-x1:7/4"),
            (back(fuse("0", "0", [2, 0])), "z1:1/4-z2-x1:7/4 z2-z3"),
            (back(red), "z1:1/4-z2-x1:7/4 z2-x2-z3 t p"),
            (back(red), "z1:1/4-z2-x3-x1:7/4 z2-x2-z3 t p t p"),
            (back(leaf), "z1:1/4-z2-x3-x1:7/4 z2-x2-z3 x2-x4 t p t p t p"),
            (
                back(leaf),
                "z1:1/4-z2-x3-x1:7/4 z2-x2-z3 x2-x4 x3-x5 t p t p t p t p",
            ),
            (
                back(Axiom::B1),
                "z1:1/4-z2-x3-x1:7/4 z2-x2-z3 x2-z4-x3 z4-x6 s t p t p t p t p",
            ),
            (
                by(Axiom::B2),
                "z1:1/4-x7-x6 x7-z5-z3 z5-x1:7/4 t p t p t p t p",
            ),
            (by(leaf), "z1:1/4-x7-z5-z3 z5-x1:7/4 t p t p t p"),
            (by(red), "z1:1/4-z5-z3 z5-x1:7/4 t p t p"),
            (by(fuse("1/4", "0", [0, 2])), "z5:1/4-z3 z5-x1:7/4 t p t p"),
            (by(fuse("1/4", "0", [1, 0])), "z5:1/4-x1:7/4 t p t p"),
            (by(Axiom::E), "t p t p"),
        ],
    );
    // X(0) absorbs Z(-pi/2), and hence Z(pi) in a closed diagram.
    let absorb = prove(
        "x1-z1:3/2-o",
        &[
            (back(&rules.sandwich), "x1-z1:3/2-h1-x2-h2-o"),
            (
                by(Axiom::Eu),
                "x1-z1:3/2-z2:1/2-x3-z3:1/2-x2-h2-o x3-z4:3/2",
            ),
            (
                by(&twice),
                "x1-z1:3/2-z2:1/2-x3-z3:1/2-x2-h2-o x3-z4:3/2 t p t p",
            ),
            (
                by(fuse("3/2", "1/2", [1, 1])),
                "x1-z1-x3-z3:1/2-x2-h2-o x3-z4:3/2 t p t p",
            ),
            (by(Axiom::S2), "x1-x3-z3:1/2-x2-h2-o x3-z4:3/2 t p t p"),
            (by(leaf), "z4:3/2-x3-z3:1/2-x2-h2-o t p"),
            (by(red), "z4:3/2-z3:1/2-x2-h2-o"),
            (by(fuse("3/2", "1/2", [0, 1])), "z3-x2-h2-o"),
            (back(color("0", 1)), "x4-h1-x2-h2-o"),
            (by(&rules.sandwich), "x4-o"),
        ],
    );
    let absorb_pi = prove(
        "x1-z1:1",
        &[
            (back(&absorb), "x1-z2:3/2-z1:1"),
            (by(fuse("3/2", "1", [1, 0])), "x1-z1:1/2"),
            (back(&absorb), "x1-z2:3/2-z1:1/2"),
            (by(fuse("3/2", "1/2", [1, 0])), "x1-z1"),
        ],
    );
    let identity = prove(
        "i-o",
        &[
            (back(red), "i-x1-o t x2:1-z2"),
            (back(color("0", 1)), "i-x1-o t x2:1-h1-x3"),
            (by(color("1", 1)), "i-x1-o t z1:1-x3"),
            (by(&absorb_pi), "i-x1-o t s"),
            (by(&inverse), "i-x1-o"),
        ],
    );
    assert_eq!(identity.sides(), &[picture("i-o"), picture("i-x1-o")]);
    let proof = identity.derivation();
    assert_eq!(proof.uses_only(Ruleset::Minimal), Ok(true));
    assert_eq!(proof.uses_only(Ruleset::MinimalHadamard), Ok(false));
}

/// Lemmas of the ruleset with IV and EU-ZHZ.
struct MinimalHadamard {
    sandwich: Arc<Lemma>,
    commute: Arc<Lemma>,
}
impl MinimalHadamard {
    fn new() -> Self {
        let sandwich = sandwich();
        let commute = commute(&sandwich);
        Self { sandwich, commute }
    }
    /// X(a) is Z(a) with H and X(0) on every leg.
    fn recolor(&self, a: &str, legs: usize) -> Arc<Lemma> {
        let draw = |core: &str, word: &dyn Fn(usize) -> String| {
            let legs = (0..legs).map(|k| format!("{core}:{a}-{}o{k}", word(k)));
            legs.collect::<Vec<_>>().join(" ")
        };
        let mut pictures = vec![];
        for done in 1..=legs {
            let word = |k| {
                let word = format!("h1{k}-x1{k}-h2{k}-");
                if k < done { word } else { String::new() }
            };
            pictures.push((back(&self.sandwich), draw("xa", &word)));
        }
        pictures.push((by(color(a, legs)), draw("za", &|k| format!("x1{k}-h2{k}-"))));
        for done in 1..=legs {
            let word = |k| {
                if k < done {
                    format!("h2{k}-x1{k}-")
                } else {
                    format!("x1{k}-h2{k}-")
                }
            };
            pictures.push((by(&self.commute), draw("za", &word)));
        }
        let steps: Vec<_> = pictures.iter().map(|(s, t)| (s.clone(), &t[..])).collect();
        prove(&draw("xa", &|_| String::new()), &steps)
    }
}
#[test]
fn the_red_identity_follows_from_the_minimal_hadamard_ruleset() {
    let rules = MinimalHadamard::new();
    let (sandwich, commute) = (&rules.sandwich, &rules.commute);
    let recolor = &rules.recolor("0", 3);
    // Two X(0) with leaves X(0) on a wire lose the leaves.
    let square = "zc-h7-x7-z5 s";
    let leaves = prove(
        "i-x1-x2-o x1-x3 x2-x4",
        &[
            (back(Axiom::S2), "i-x1-z1-x2-o x1-x3 x2-x4"),
            (
                back(fuse("0", "0", [2, 0])),
                "i-x1-z1-x2-o z1-z2 x1-x3 x2-x4",
            ),
            (back(Axiom::B1), "i-x1-z1-x2-o z1-z2 x1-z5-x2 z5-x5 s"),
            (
                by(recolor),
                "za-h1-x1-i za-h2-x2-z1 za-h3-x3-z5 z1-xb-z5 xb-o z1-z2 z5-x5 s",
            ),
            (
                by(recolor),
                "za-h1-x1-i za-h2-x2-z1 za-h3-x3-z5 zb-h4-x4-o zb-h5-x5-z1 zb-h6-x6-z5 z1-z2 z5-x8 s",
            ),
            (
                by(&rules.recolor("0", 1)),
                &format!(
                    "za-h1-x1-i za-h2-x2-z1 za-h3-x3-z5 zb-h4-x4-o zb-h5-x5-z1 zb-h6-x6-z5 z1-z2 {square}"
                ),
            ),
            (
                back(sandwich),
                &format!(
                    "za-h1-x1-i za-h2-x2-z1 za-h3-x3-z5 zb-h4-x4-o zb-h5-x5-z1 zb-h6-x6-z5 z1-h8-x8-h9-z2 {square}"
                ),
            ),
            (
                by(commute),
                &format!(
                    "za-h1-x1-i za-x2-h2-z1 za-h3-x3-z5 zb-h4-x4-o zb-h5-x5-z1 zb-h6-x6-z5 z1-h8-x8-h9-z2 {square}"
                ),
            ),
            (
                by(commute),
                &format!(
                    "za-h1-x1-i za-x2-h2-z1 za-h3-x3-z5 zb-h4-x4-o zb-x5-h5-z1 zb-h6-x6-z5 z1-h8-x8-h9-z2 {square}"
                ),
            ),
            (
                back(recolor),
                &format!(
                    "za-h1-x1-i za-xa-zb xa-h9-z2 za-h3-x3-z5 zb-h4-x4-o zb-h6-x6-z5 {square}"
                ),
            ),
            (
                by(commute),
                &format!(
                    "za-h1-x1-i za-xa-zb xa-h9-z2 za-x3-h3-z5 zb-h4-x4-o zb-h6-x6-z5 {square}"
                ),
            ),
            (
                by(commute),
                &format!(
                    "za-h1-x1-i za-xa-zb xa-h9-z2 za-x3-h3-z5 zb-h4-x4-o zb-x6-h6-z5 {square}"
                ),
            ),
            (
                by(commute),
                "za-h1-x1-i za-xa-zb xa-h9-z2 za-x3-h3-z5 zb-h4-x4-o zb-x6-h6-z5 zc-x7-h7-z5 s",
            ),
            (
                back(recolor),
                "za-h1-x1-i za-xa-zb xa-h9-z2 za-xb-zb zb-h4-x4-o xb-zc s",
            ),
            (by(Axiom::B2), "x9-h1-x1-i x9-h4-x4-o x9-z9-h9-z2 z9-zc"),
            (
                by(fuse("0", "0", [2, 0])),
                "x9-h1-x1-i x9-h4-x4-o x9-z9-h9-z2",
            ),
            (by(Axiom::S2), "x9-h1-x1-i x9-h4-x4-o x9-h9-z2"),
            (by(color("0", 3)), "z9-x1-i z9-x4-o z9-z2"),
            (by(fuse("0", "0", [2, 0])), "z9-x1-i z9-x4-o"),
            (by(Axiom::S2), "i-x1-x4-o"),
        ],
    );
    // Four X(0) on a wire are two.
    let four = prove(
        "i-x1-x2-x3-x4-o",
        &[
            (back(&leaves), "i-x1-x2-x3-x4-o x1-x5 x2-x6"),
            (back(&leaves), "i-x1-x2-x3-x4-o x1-x5 x2-x6 x3-x7 x4-x8"),
            (
                back(Axiom::S2),
                "i-x1-z1-x2-x3-x4-o x1-x5 x2-x6 x3-x7 x4-x8",
            ),
            (
                back(fuse("0", "0", [2, 0])),
                "i-x1-z1-x2-x3-x4-o z1-z2 x1-x5 x2-x6 x3-x7 x4-x8",
            ),
            (
                back(Axiom::B1),
                "i-x1-z1-x2-x3-x4-o z1-z2 x1-z3-x2 z3-x5 x3-x7 x4-x8 s",
            ),
            (
                back(Axiom::B1),
                "i-x1-z1-x2-x3-x4-o z1-z2 x1-z3-x2 z3-z4-x3 z4-x5 x4-x8 s s",
            ),
            (
                by(Axiom::B2),
                "i-z5-x3-x4-o z5-x9-z2 x9-z4-x3 z4-x5 x4-x8 s",
            ),
            (by(Axiom::B2), "i-x10-z10-x4-o x10-x5 z10-z2 x4-x8"),
            (by(fuse("0", "0", [2, 0])), "i-x10-z10-x4-o x10-x5 x4-x8"),
            (by(Axiom::S2), "i-x10-x4-o x10-x5 x4-x8"),
            (by(&leaves), "i-x1-x2-o"),
        ],
    );
    // X(0) is the inverse of H H, so X(0) X(0) cancels.
    let unwind = prove(
        "i-x1-h1-h2-o",
        &[(by(commute), "i-h1-x1-h2-o"), (by(sandwich), "i-o")],
    );
    let square = prove(
        "i-x1-x2-o",
        &[
            (back(&unwind), "i-x1-x2-x3-h1-h2-o"),
            (back(&unwind), "i-x1-x2-x3-x4-h1-h2-h3-h4-o"),
            (by(&four), "i-x1-x2-h1-h2-h3-h4-o"),
            (by(&unwind), "i-x1-h3-h4-o"),
            (by(&unwind), "i-o"),
        ],
    );
    // Z(a) commutes with H H.
    let pass = |a: &str| {
        let b = phase(a).checked_add(phase("1/2")).unwrap();
        let b = format!("{}/{}", b.numerator(), b.denominator());
        let scalars = "t x9:1-z9:7/4";
        let split = Axiom::euler_zhz([phase(a), ZERO]).unwrap();
        let join = Axiom::euler_zhz([ZERO, phase("3/2")]).unwrap();
        prove(
            &format!("i-z1:{a}-h1-h2-o"),
            &[
                (back(sandwich), &format!("i-h3-x1-h4-z1:{a}-h1-h2-o")),
                (back(Axiom::S2), &format!("i-h3-x1-h4-z1:{a}-h1-z2-h2-o")),
                (
                    by(split),
                    &format!("i-h3-x1-h4-x2:1/2-z3:1/2-x3:{b}-h2-o {scalars}"),
                ),
                (
                    back(color("1/2", 2)),
                    &format!("i-h3-x1-h4-x2:1/2-h5-x4:1/2-h6-x3:{b}-h2-o {scalars}"),
                ),
                (
                    by(color("1/2", 2)),
                    &format!("i-h3-x1-z4:1/2-x4:1/2-h6-x3:{b}-h2-o {scalars}"),
                ),
                (
                    by(color(&b, 2)),
                    &format!("i-h3-x1-z4:1/2-x4:1/2-z5:{b}-o {scalars}"),
                ),
                (back(join), &format!("i-h3-z6-h4-z7:3/2-z5:{b}-o")),
                (by(Axiom::S2), &format!("i-h3-h4-z7:3/2-z5:{b}-o")),
                (by(fuse("3/2", &b, [1, 1])), &format!("i-h3-h4-z7:{a}-o")),
            ],
        )
    };
    // X(a) and X(-a) cancel.
    let quarter = &rules.recolor("1/4", 2);
    let opposite = &rules.recolor("7/4", 2);
    let cancel = prove(
        "i-x1:1/4-x2:7/4-o",
        &[
            (by(quarter), "i-x3-h1-z1:1/4-h2-x4-x2:7/4-o"),
            (by(opposite), "i-x3-h1-z1:1/4-h2-x4-x5-h3-z2:7/4-h4-x6-o"),
            (by(&square), "i-x3-h1-z1:1/4-h2-h3-z2:7/4-h4-x6-o"),
            (by(&pass("1/4")), "i-x3-h1-h2-h3-z1:1/4-z2:7/4-h4-x6-o"),
            (by(fuse("1/4", "7/4", [1, 1])), "i-x3-h1-h2-h3-z1-h4-x6-o"),
            (by(Axiom::S2), "i-x3-h1-h2-h3-h4-x6-o"),
            (by(&unwind), "i-h3-h4-x6-o"),
            (by(&unwind), "i-o"),
        ],
    );
    // The formula for the real angles pi/2 and -pi/2.
    let turn = Axiom::EulerZhz {
        alpha: [phase("1/2"), phase("3/2")],
        beta: [phase("7/4"), phase("1"), phase("1/4")],
        gamma: ZERO,
    };
    let hadamards = prove(
        "i-h1-h2-o",
        &[
            (back(Axiom::S2), "i-h1-h2-z1-o"),
            (back(fuse("1/2", "3/2", [1, 1])), "i-h1-h2-z1:1/2-z2:3/2-o"),
            (back(&pass("1/2")), "i-z1:1/2-h1-h2-z2:3/2-o"),
            (back(Axiom::S2), "i-z1:1/2-h1-z3-h2-z2:3/2-o"),
            (
                back(fuse("3/2", "1/2", [1, 1])),
                "i-z1:1/2-h1-z3:3/2-z4:1/2-h2-z2:3/2-o",
            ),
            (by(turn), "i-x1:7/4-z1:1-x2:1/4-z4:1/2-h2-z2:3/2-o t p"),
            (
                by(turn),
                "i-x1:7/4-z1:1-x2:1/4-x3:7/4-z2:1-x4:1/4-o t p t p",
            ),
            (by(&cancel), "i-x1:7/4-z1:1-z2:1-x4:1/4-o t p t p"),
            (by(fuse("1", "1", [1, 1])), "i-x1:7/4-z1-x4:1/4-o t p t p"),
            (by(Axiom::S2), "i-x1:7/4-x4:1/4-o t p t p"),
            (by(&cancel), "i-o t p t p"),
            (back(color("0", 1)), "i-o t x1:1-h1-x2 t p"),
            (by(color("1", 1)), "i-o t z1:1-x2 t p"),
            (by(Axiom::Iv { alpha: phase("1") }), "i-o t p"),
            (back(color("0", 1)), "i-o t x1:1-h1-x2"),
            (by(color("1", 1)), "i-o t z1:1-x2"),
            (by(Axiom::Iv { alpha: phase("1") }), "i-o"),
        ],
    );
    let identity = prove(
        "i-x1-o",
        &[(back(&hadamards), "i-x1-h1-h2-o"), (by(&unwind), "i-o")],
    );
    let proof = identity.derivation();
    assert_eq!(proof.uses_only(Ruleset::MinimalHadamard), Ok(true));
    assert_eq!(proof.uses_only(Ruleset::Minimal), Ok(false));
}
#[test]
fn only_proved_local_equations_become_lemmas() {
    let error = Err(Error::InvalidGraphRewrite);
    let start = |text| Derivation::new(&picture(text)).unwrap();
    // Equal matrices are not enough.
    let empty = picture("");
    let limits = EvaluationLimits::default();
    let scalar = picture("s t");
    assert_eq!(evaluate(&scalar, limits), evaluate(&empty, limits));
    assert_eq!(Lemma::new(start("s t"), &empty, WORK), error);
    // A side with a bare wire next to nodes could not be found in other diagrams.
    let mixed = "i-o s";
    assert_eq!(Lemma::new(start(mixed), &picture(mixed), WORK), error);
    // Replacements act at one site.
    let mut space = EuclideanSpace::new(1);
    for x in [0., 1.] {
        space.add_site(Point::new(vec![x]).unwrap()).unwrap();
    }
    let two = Graph::new(space);
    let proof = Derivation::new(&two).unwrap();
    assert_eq!(Lemma::new(proof, &two, WORK), error);
    // Work limits are passed on.
    let limit = Err(Error::GraphLikeLimit(Some("max_work")));
    assert_eq!(Lemma::new(start("s"), &picture("s"), 1), limit);
    // A lemma applies in both directions.
    let lemma = sandwich();
    assert_eq!(by(&lemma).sides().as_ref(), Ok(lemma.sides()));
    let [left, right] = back(&lemma).sides().unwrap();
    assert_eq!([right, left], *lemma.sides());
    assert_eq!(back(back(&lemma)), by(&lemma));
}
