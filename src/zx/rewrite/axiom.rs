// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Axioms of published complete ZX-calculi as audited replacements of subdiagrams in
//! either direction, and recorded derivations.
use super::euler::{Form, certify, solve};
use super::{
    SemanticVerification, Verification, audit_change, boundaries, join_identity, transport_terms,
};
use crate::{
    EdgeKind, Error, Graph, NodeId, NodeKind, Port, RationalPhase as Phase, Result, SiteId,
    evaluate,
};
use std::collections::BTreeMap;
use std::sync::Arc;

/// An axiom with its parameters. Every one is an exact equation, including scalars.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Axiom {
    /// Fuse two Z spiders joined by `wires` >= 1 wires, with `legs` further legs each.
    S1 {
        alpha: Phase,
        beta: Phase,
        legs: [usize; 2],
        wires: usize,
    },
    /// A two-legged phase-free spider is a wire.
    S2,
    /// The same for a bent wire; as an undirected replacement it equals S2.
    S3,
    /// A Z spider pi/4 joined to an X spider -pi/4 is the empty diagram.
    E,
    /// A Z spider copies a phase-free X state.
    B1,
    /// Bialgebra.
    B2,
    /// A Z spider pi passes an X phase and negates it.
    K { alpha: Phase },
    /// Supplementarity of the phases alpha and alpha + pi.
    Sup { alpha: Phase },
    /// Euler decomposition of H.
    Eu,
    /// An X spider with H on every leg is a Z spider.
    H { alpha: Phase, legs: usize },
    /// Commutation of a controlled and an anti-controlled operation.
    C {
        alpha: Phase,
        beta: Phase,
        gamma: Phase,
    },
    /// The relation between two triangles and a Z spider pi.
    Bw,
    /// Z(a1), X(a2), Z(a3) on a wire is X(b1), Z(b2), X(b3) with the phase gamma.
    /// `Axiom::euler_zxz` finds the right side.
    EulerZxz {
        alpha: [Phase; 3],
        beta: [Phase; 3],
        gamma: Phase,
    },
    /// The same for Z(a1), H, Z(a2). `Axiom::euler_zhz` finds the right side.
    EulerZhz {
        alpha: [Phase; 2],
        beta: [Phase; 3],
        gamma: Phase,
    },
    /// Two closed diagrams with inverse values, the first with any phase, are the empty
    /// diagram.
    Iv { alpha: Phase },
}
impl Axiom {
    /// The Euler exchange with the phases of the closed formula. Rational phases on the
    /// left often have irrational ones on the right; these give UnsupportedPhase. Large
    /// denominators give EvaluationLimit.
    pub fn euler_zxz(alpha: [Phase; 3]) -> Result<Self> {
        let (beta, gamma) = solve(Form::Zxz(alpha), false)?;
        Ok(Self::EulerZxz { alpha, beta, gamma })
    }
    /// The Euler form of Z(a1), H, Z(a2), with the same errors.
    pub fn euler_zhz(alpha: [Phase; 2]) -> Result<Self> {
        let (beta, gamma) = solve(Form::Zhz(alpha), false)?;
        Ok(Self::EulerZhz { alpha, beta, gamma })
    }
    /// Short name; the first twelve are those of the Clifford+T axiomatisation.
    pub fn name(self) -> &'static str {
        match self {
            Self::S1 { .. } => "S1",
            Self::S2 => "S2",
            Self::S3 => "S3",
            Self::E => "E",
            Self::B1 => "B1",
            Self::B2 => "B2",
            Self::K { .. } => "K",
            Self::Sup { .. } => "SUP",
            Self::Eu => "EU",
            Self::H { .. } => "H",
            Self::C { .. } => "C",
            Self::Bw => "BW",
            Self::EulerZxz { .. } => "EU-ZXZ",
            Self::EulerZhz { .. } => "EU-ZHZ",
            Self::Iv { .. } => "IV",
        }
    }
    /// Left and right sides as open diagrams with equal boundaries. Euler exchanges with
    /// wrong phases give SemanticMismatch, decided exactly for all rational phases.
    pub fn equation(self) -> Result<[Graph; 2]> {
        let quarter = |n| Phase::new(n, 4);
        let (zero, pi) = (Phase::ZERO, quarter(4)?);
        // A phase-free Z spider joined to a phase-free X spider has the value sqrt(2).
        let root = [x(zero), z(zero)];
        Ok(match self {
            Self::S1 {
                alpha,
                beta,
                legs: [m, n],
                wires,
            } => {
                if wires == 0 {
                    return Err(Error::InvalidArity {
                        expected: 1,
                        actual: 0,
                    });
                }
                let mut ends = vec![0; m];
                ends.resize(m + n, 1);
                let fused = [z(alpha.checked_add(beta)?)];
                [
                    diagram(&[z(alpha), z(beta)], &vec![[0, 1]; wires], &[], &ends)?,
                    diagram(&fused, &[], &[], &vec![0; ends.len()])?,
                ]
            }
            Self::S2 => [diagram(&[z(zero)], &[], &[0], &[0])?, wire(1)?],
            Self::S3 => [wire(0)?, diagram(&[z(zero)], &[], &[], &[0, 0])?],
            Self::E => [
                diagram(&[z(quarter(1)?), x(quarter(-1)?)], &[[0, 1]], &[], &[])?,
                diagram(&[], &[], &[], &[])?,
            ],
            Self::B1 => [
                diagram(
                    &[&root[..], &root].concat(),
                    &[[0, 1], [2, 3]],
                    &[],
                    &[3, 3],
                )?,
                diagram(&[x(zero), x(zero)], &[], &[], &[0, 1])?,
            ],
            Self::B2 => [
                diagram(
                    &[&[z(zero), x(zero), z(zero), x(zero)], &root[..]].concat(),
                    &[[0, 1], [1, 2], [2, 3], [3, 0], [4, 5]],
                    &[0, 2],
                    &[1, 3],
                )?,
                diagram(&root, &[[0, 1]], &[0, 0], &[1, 1])?,
            ],
            Self::K { alpha } => [
                diagram(
                    &[&[x(alpha), z(pi)], &root[..]].concat(),
                    &[[0, 1], [2, 3]],
                    &[0],
                    &[1],
                )?,
                diagram(
                    &[z(pi), x(alpha.negated()), x(alpha), z(pi)],
                    &[[0, 1], [2, 3]],
                    &[0],
                    &[1],
                )?,
            ],
            Self::Sup { alpha } => {
                let opposite = alpha.checked_add(pi)?;
                let left = [x(zero), z(alpha), z(opposite)];
                let right = [x(zero), z(alpha.checked_add(opposite)?)];
                [
                    diagram(&left, &[[0, 1], [0, 2]], &[], &[0])?,
                    diagram(&right, &[[0, 1], [0, 1]], &[], &[0])?,
                ]
            }
            Self::Eu => {
                let half = z(quarter(2)?);
                let right = [half, x(zero), half, z(quarter(-2)?)];
                [
                    diagram(&[HADAMARD], &[], &[0], &[0])?,
                    diagram(&right, &[[0, 1], [1, 2], [1, 3]], &[0], &[2])?,
                ]
            }
            Self::H { alpha, legs } => {
                let mut nodes = vec![x(alpha)];
                nodes.resize(legs + 1, HADAMARD);
                let edges: Vec<_> = (1..=legs).map(|k| [0, k]).collect();
                let ends: Vec<_> = (1..=legs).collect();
                [
                    diagram(&nodes, &edges, &[], &ends)?,
                    diagram(&[z(alpha)], &[], &[], &vec![0; legs])?,
                ]
            }
            Self::C { alpha, beta, gamma } => {
                // The right side is the mirror image with gamma negated.
                let side = |gamma: Phase, inputs: [usize; 3]| {
                    let nodes = [
                        x(gamma),
                        z(zero),
                        x(gamma.negated()),
                        z(alpha),
                        z(beta),
                        x(zero),
                        z(alpha),
                        x(pi),
                        z(beta),
                        z(zero),
                    ];
                    let edges = [
                        [0, 1],
                        [1, 2],
                        [0, 3],
                        [2, 3],
                        [2, 4],
                        [3, 5],
                        [5, 6],
                        [4, 7],
                        [7, 8],
                        [5, 9],
                        [7, 9],
                    ];
                    diagram(&nodes, &edges, &inputs, &[9])
                };
                [side(gamma, [0, 1, 4])?, side(gamma.negated(), [4, 1, 0])?]
            }
            Self::Bw => {
                let leaf = z(quarter(1)?);
                let left = [z(zero), x(zero), leaf, leaf, x(zero), leaf];
                let edges = [[0, 1], [1, 2], [1, 3], [0, 4], [4, 5], [4, 6]];
                let mut nodes = left.to_vec();
                nodes.push(z(quarter(-2)?));
                nodes.extend([x(zero), leaf, z(zero), x(zero), leaf, leaf]);
                let more = [[6, 7], [7, 8], [7, 9], [9, 10], [10, 11], [10, 12]];
                let right = [
                    z(zero),
                    x(pi),
                    leaf,
                    leaf,
                    x(pi),
                    leaf,
                    leaf,
                    x(quarter(2)?),
                ];
                [
                    diagram(&nodes, &[edges, more].concat(), &[0], &[9])?,
                    diagram(&right, &[&edges[..], &[[6, 7]]].concat(), &[0], &[7])?,
                ]
            }
            Self::EulerZxz { alpha, beta, gamma } => {
                let [a, b, c] = alpha;
                let left = diagram(&[z(a), x(b), z(c)], &[[0, 1], [1, 2]], &[0], &[2])?;
                [left, euler_side(Form::Zxz(alpha), beta, gamma)?]
            }
            Self::EulerZhz { alpha, beta, gamma } => {
                let nodes = [z(alpha[0]), HADAMARD, z(alpha[1])];
                let left = diagram(&nodes, &[[0, 1], [1, 2]], &[0], &[2])?;
                [left, euler_side(Form::Zhz(alpha), beta, gamma)?]
            }
            Self::Iv { alpha } => {
                let nodes = [x(zero), z(alpha), x(zero), z(zero)];
                let edges = [[0, 1], [2, 3], [2, 3], [2, 3]];
                [
                    diagram(&nodes, &edges, &[], &[])?,
                    diagram(&[], &[], &[], &[])?,
                ]
            }
        })
    }
}
/// X(b1), Z(b2), X(b3) with closed diagrams of values 1/sqrt(2) and sqrt(2) exp(i gamma).
fn euler_side(form: Form, beta: [Phase; 3], gamma: Phase) -> Result<Graph> {
    if !certify(form, beta, gamma)? {
        return Err(Error::SemanticMismatch);
    }
    let wire = [x(beta[0]), z(beta[1]), x(beta[2])];
    let closed = [x(Phase::ZERO), z(Phase::ZERO), x(Phase::ONE), z(gamma)];
    let edges = [[0, 1], [1, 2], [3, 4], [3, 4], [3, 4], [5, 6]];
    diagram(&[&wire[..], &closed].concat(), &edges, &[0], &[2])
}
type Generator = (NodeKind, Option<Phase>);
const HADAMARD: Generator = (NodeKind::Hadamard, None);
fn z(phase: Phase) -> Generator {
    (NodeKind::ZSpider, Some(phase))
}
fn x(phase: Phase) -> Generator {
    (NodeKind::XSpider, Some(phase))
}
/// A diagram of Plain edges; inputs and outputs name the generators they attach to.
fn diagram(
    generators: &[Generator],
    edges: &[[usize; 2]],
    inputs: &[usize],
    outputs: &[usize],
) -> Result<Graph> {
    let mut graph = Graph::default();
    let mut ids = vec![];
    for &(kind, phase) in generators {
        ids.push(graph.add_node(kind, SiteId(0), phase)?);
    }
    for &[a, b] in edges {
        graph.add_edge(ids[a], ids[b], EdgeKind::Plain)?;
    }
    let mut attach = |ends: &[usize]| {
        let ends = ends.iter().map(|&end| {
            let id = graph.add_node(NodeKind::Boundary, SiteId(0), None)?;
            graph.add_edge(id, ids[end], EdgeKind::Plain)?;
            Ok(id)
        });
        ends.collect::<Result<Vec<_>>>()
    };
    let (inputs, outputs) = (attach(inputs)?, attach(outputs)?);
    graph.set_boundaries(inputs, outputs)?;
    Ok(graph)
}
/// One wire between two boundaries, the first `inputs` of which are inputs.
fn wire(inputs: usize) -> Result<Graph> {
    let mut graph = Graph::default();
    let a = graph.add_node(NodeKind::Boundary, SiteId(0), None)?;
    let b = graph.add_node(NodeKind::Boundary, SiteId(0), None)?;
    graph.add_edge(a, b, EdgeKind::Plain)?;
    let mut ends = vec![a, b];
    let outputs = ends.split_off(inputs);
    graph.set_boundaries(ends, outputs)?;
    Ok(graph)
}

/// An axiom, read in one direction and possibly with the two colors exchanged. Diagrams
/// are undirected, so upside-down versions need no separate form.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AxiomStep {
    pub axiom: Axiom,
    /// Replace the right side by the left side.
    pub reversed: bool,
    pub colors_swapped: bool,
}
impl From<Axiom> for AxiomStep {
    fn from(axiom: Axiom) -> Self {
        Self {
            axiom,
            reversed: false,
            colors_swapped: false,
        }
    }
}
impl AxiomStep {
    pub fn reversed(self) -> Self {
        Self {
            reversed: !self.reversed,
            ..self
        }
    }
    pub fn swap_colors(self) -> Self {
        Self {
            colors_swapped: !self.colors_swapped,
            ..self
        }
    }
    /// The replaced diagram, then the inserted one.
    pub fn sides(self) -> Result<[Graph; 2]> {
        let mut sides = self.axiom.equation()?;
        if self.reversed {
            sides.reverse();
        }
        if self.colors_swapped {
            for side in &mut sides {
                let spiders = side.nodes().filter(|(_, n)| n.phase.is_some());
                let spiders: Vec<_> = spiders.map(|(id, _)| id).collect();
                for id in spiders {
                    side.flip_spider(id)?;
                }
            }
        }
        Ok(sides)
    }
}

/// A published complete set of axioms. The completeness theorems are cited in the
/// documentation; only membership is decided here.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Ruleset {
    /// The twelve axioms in both colors, for phases that are multiples of pi/4.
    CliffordT,
    /// S1, S2, E, B1, B2, EU, H, and EU-ZXZ, without exchanged colors.
    Minimal,
    /// S1, S2, B1, B2, H, EU-ZHZ, and IV, without exchanged colors.
    MinimalHadamard,
}
impl Ruleset {
    /// Whether a step is an axiom of the set in one of the two directions. The minimal
    /// sets contain an Euler exchange only with the phases of the closed formula, for
    /// some real angles that represent the given phases.
    pub fn contains(self, step: AxiomStep) -> Result<bool> {
        let sides = step.sides()?;
        if self == Self::CliffordT {
            let mut nodes = sides.iter().flat_map(Graph::nodes);
            let quarters = nodes.all(|(_, n)| n.phase.is_none_or(|p| 4 % p.denominator() == 0));
            let extra = matches!(
                step.axiom,
                Axiom::EulerZxz { .. } | Axiom::EulerZhz { .. } | Axiom::Iv { .. }
            );
            return Ok(quarters && !extra);
        }
        let angles = self == Self::Minimal;
        let formula = |form, beta, gamma| {
            let found = [false, true].map(|turned| solve(form, turned));
            found.contains(&Ok((beta, gamma)))
        };
        let listed = match step.axiom {
            Axiom::S1 { .. } | Axiom::S2 | Axiom::B1 | Axiom::B2 | Axiom::H { .. } => true,
            Axiom::E | Axiom::Eu => angles,
            Axiom::EulerZxz { alpha, beta, gamma } => {
                angles && formula(Form::Zxz(alpha), beta, gamma)
            }
            Axiom::EulerZhz { alpha, beta, gamma } => {
                !angles && formula(Form::Zhz(alpha), beta, gamma)
            }
            Axiom::Iv { .. } => !angles,
            _ => false,
        };
        Ok(listed && !step.colors_swapped)
    }
}

/// One step of a derivation: an axiom, or an equation proved before.
#[derive(Debug, Clone, PartialEq)]
pub enum Step {
    Axiom(Box<AxiomStep>),
    Lemma { lemma: Arc<Lemma>, reversed: bool },
}
impl From<Axiom> for Step {
    fn from(axiom: Axiom) -> Self {
        AxiomStep::from(axiom).into()
    }
}
impl From<AxiomStep> for Step {
    fn from(step: AxiomStep) -> Self {
        Self::Axiom(Box::new(step))
    }
}
impl From<&Arc<Lemma>> for Step {
    fn from(lemma: &Arc<Lemma>) -> Self {
        Self::Lemma {
            lemma: lemma.clone(),
            reversed: false,
        }
    }
}
impl Step {
    pub fn reversed(self) -> Self {
        match self {
            Self::Axiom(step) => step.reversed().into(),
            Self::Lemma { lemma, reversed } => Self::Lemma {
                lemma,
                reversed: !reversed,
            },
        }
    }
    /// The replaced diagram, then the inserted one.
    pub fn sides(&self) -> Result<[Graph; 2]> {
        match self {
            Self::Axiom(step) => step.sides(),
            Self::Lemma { lemma, reversed } => {
                let mut sides = lemma.sides.clone();
                if *reversed {
                    sides.reverse();
                }
                Ok(sides)
            }
        }
    }
}

/// Where a replaced diagram sits in a graph.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Occurrence {
    /// Site of all replaced and inserted nodes.
    pub site: SiteId,
    /// Images of the nodes other than boundaries, in ascending order of their IDs.
    pub nodes: Vec<NodeId>,
    /// For each input, then each output, the port where that leg meets its node. A bare
    /// wire uses the two ports of one Plain edge. Legs of one node may be listed in any
    /// order; the order decides where the inserted diagram attaches them.
    pub legs: Vec<Port>,
}
#[derive(Clone, Copy)]
enum End {
    Node(usize),
    Wire(usize),
}
/// A side of an equation with nodes, inner edges, and leg attachments by position.
struct Pattern {
    nodes: Vec<Generator>,
    edges: Vec<[usize; 2]>,
    legs: Vec<End>,
}
impl Pattern {
    fn new(graph: &Graph) -> Result<Self> {
        let inner = graph.nodes().filter(|(_, n)| n.kind != NodeKind::Boundary);
        let (ids, nodes): (Vec<_>, Vec<_>) = inner.map(|(id, n)| (id, (n.kind, n.phase))).unzip();
        let ends: Vec<_> = graph.inputs().iter().chain(graph.outputs()).collect();
        let place = |id: NodeId| match ids.iter().position(|&n| n == id) {
            Some(k) => End::Node(k),
            None => End::Wire(ends.iter().take_while(|&&&e| e != id).count()),
        };
        let mut edges = vec![];
        for (_, edge) in graph.edges() {
            if let [End::Node(a), End::Node(b)] = edge.endpoints.map(place) {
                edges.push([a.min(b), a.max(b)]);
            }
        }
        edges.sort();
        let mut legs = vec![];
        for &&end in &ends {
            let port = graph.ports(end)?[0];
            legs.push(place(graph.edge(port.edge)?.endpoints[1 - port.end]));
        }
        Ok(Self { nodes, edges, legs })
    }
    /// Whether the occurrence is an exact copy: all other incidences of the matched nodes
    /// are inner Plain edges in the right number.
    fn occurs(&self, graph: &Graph, at: &Occurrence) -> Result<bool> {
        if at.nodes.len() != self.nodes.len() || at.legs.len() != self.legs.len() {
            return Ok(false);
        }
        let mut edges = vec![];
        for (k, &id) in at.nodes.iter().enumerate() {
            let node = graph.node(id)?;
            if (node.kind, node.phase) != self.nodes[k]
                || node.site != at.site
                || at.nodes[..k].contains(&id)
            {
                return Ok(false);
            }
            for port in graph.ports(id)? {
                if at.legs.contains(&port) {
                    continue;
                }
                let edge = graph.edge(port.edge)?;
                let far = Port {
                    end: 1 - port.end,
                    ..port
                };
                let other = at.nodes.iter().position(|&n| n == edge.endpoints[far.end]);
                let (Some(j), false) = (other, at.legs.contains(&far)) else {
                    return Ok(false);
                };
                if edge.kind != EdgeKind::Plain {
                    return Ok(false);
                }
                if port.end == 0 {
                    edges.push([j.min(k), j.max(k)]);
                }
            }
        }
        edges.sort();
        for (k, port) in at.legs.iter().enumerate() {
            let edge = graph.edge(port.edge)?;
            let Some(&end) = edge.endpoints.get(port.end) else {
                return Ok(false);
            };
            let attached = match self.legs[k] {
                End::Node(j) => at.nodes[j] == end,
                End::Wire(j) => {
                    at.legs[j].edge == port.edge
                        && edge.kind == EdgeKind::Plain
                        && graph.node(end)?.site == at.site
                }
            };
            if !attached || at.legs[..k].contains(port) {
                return Ok(false);
            }
        }
        Ok(edges == self.edges)
    }
}
/// Numbers of Plain, Hadamard, and Transport edges between two nodes in ID order.
type Links = BTreeMap<[NodeId; 2], [usize; 3]>;
fn links(graph: &Graph) -> Links {
    let mut links = Links::new();
    for (_, edge) in graph.edges() {
        let [a, b] = edge.endpoints;
        links.entry([a.min(b), a.max(b)]).or_default()[edge.kind as usize] += 1;
    }
    links
}
fn between(links: &Links, a: NodeId, b: NodeId) -> [usize; 3] {
    links.get(&[a.min(b), a.max(b)]).copied().unwrap_or([0; 3])
}
/// Depth-first enumeration of tuples of host nodes. `fits` sees the earlier choices;
/// `visit` returns false to stop.
struct Search<'a> {
    hosts: Vec<NodeId>,
    size: usize,
    work: usize,
    fits: &'a dyn Fn(&[NodeId], NodeId) -> bool,
}
impl Search<'_> {
    fn run(
        &mut self,
        chosen: &mut Vec<NodeId>,
        visit: &mut dyn FnMut(&[NodeId]) -> bool,
    ) -> Result<bool> {
        if chosen.len() == self.size {
            return Ok(visit(chosen));
        }
        for k in 0..self.hosts.len() {
            self.work = self
                .work
                .checked_sub(1)
                .ok_or(Error::GraphLikeLimit(Some("max_work")))?;
            let id = self.hosts[k];
            if !chosen.contains(&id) && (self.fits)(chosen, id) {
                chosen.push(id);
                let more = self.run(chosen, visit)?;
                chosen.pop();
                if !more {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }
}
/// List at most `max_matches` occurrences in ascending ID order. Each choice of nodes, or
/// each wire, is listed once, with the legs of a node in port order. The empty diagram
/// occurs once at every site. `max_work` bounds the candidate nodes tried.
pub fn find_occurrences(
    graph: &Graph,
    step: impl Into<Step>,
    max_matches: usize,
    max_work: usize,
) -> Result<Vec<Occurrence>> {
    graph.validate()?;
    let pattern = Pattern::new(&step.into().sides()?[0])?;
    let mut found = vec![];
    if pattern.nodes.is_empty() {
        let bare = |site, legs| Occurrence {
            site,
            nodes: vec![],
            legs,
        };
        if pattern.legs.is_empty() {
            let sites = graph.space().sites().take(max_matches);
            found.extend(sites.map(|(site, _)| bare(site, vec![])));
        } else {
            let plain = graph.edges().filter(|(_, e)| e.kind == EdgeKind::Plain);
            for (edge, e) in plain.take(max_matches) {
                let legs = [0, 1].map(|end| Port { edge, end });
                found.push(bare(graph.node(e.endpoints[0])?.site, legs.to_vec()));
            }
        }
        return Ok(found);
    }
    let links = links(graph);
    let mut ports = BTreeMap::<_, Vec<_>>::new();
    for (edge, e) in graph.edges() {
        for (end, id) in e.endpoints.into_iter().enumerate() {
            ports.entry(id).or_default().push(Port { edge, end });
        }
    }
    let ports = |id| ports.get(&id).map_or(&[][..], Vec::as_slice);
    let count = |a, b| pattern.edges.iter().filter(|&&e| e == [a, b]).count();
    let degree = |k: usize| {
        let inner = pattern.edges.iter().flatten().filter(|&&j| j == k).count();
        let legs = pattern.legs.iter();
        inner
            + legs
                .filter(|l| matches!(l, End::Node(j) if *j == k))
                .count()
    };
    let node = |id| graph.node(id).expect("listed node");
    let fits = |chosen: &[NodeId], id| {
        let k = chosen.len();
        (node(id).kind, node(id).phase) == pattern.nodes[k]
            && ports(id).len() == degree(k)
            && chosen.iter().enumerate().all(|(j, &other)| {
                node(other).site == node(id).site && between(&links, other, id)[0] >= count(j, k)
            })
    };
    let mut search = Search {
        hosts: graph.nodes().map(|(id, _)| id).collect(),
        size: pattern.nodes.len(),
        work: max_work,
        fits: &fits,
    };
    search.run(&mut vec![], &mut |nodes| {
        if found.len() == max_matches {
            return false;
        }
        // The first Plain edges between matched nodes are inner; the rest are legs.
        let mut inner = pattern.edges.clone();
        let mut inside = vec![];
        for (edge, e) in graph.edges().filter(|(_, e)| e.kind == EdgeKind::Plain) {
            let ends = e.endpoints.map(|id| nodes.iter().position(|&n| n == id));
            if let [Some(a), Some(b)] = ends
                && let Some(at) = inner.iter().position(|&p| p == [a.min(b), a.max(b)])
            {
                inner.remove(at);
                inside.push(edge);
            }
        }
        let mut free: Vec<_> = nodes
            .iter()
            .map(|&id| ports(id).iter().filter(|p| !inside.contains(&p.edge)))
            .collect();
        // No side has both nodes and bare wires.
        let legs = pattern.legs.iter().filter_map(|leg| match *leg {
            End::Node(k) | End::Wire(k) => free[k].next().copied(),
        });
        found.push(Occurrence {
            site: node(nodes[0]).site,
            legs: legs.collect(),
            nodes: nodes.to_vec(),
        });
        true
    })?;
    Ok(found)
}
/// Changes made by one step. The scalar and factor of the graph never change.
#[derive(Debug, Clone, PartialEq)]
pub struct StepReport {
    pub step: Step,
    pub occurrence: Occurrence,
    pub added_nodes: Vec<NodeId>,
    pub semantics: SemanticVerification,
}
/// Replace one occurrence, check boundaries, transport terms, and (by default) the exact
/// matrix, then commit. Errors leave the graph unchanged; an occurrence that does not
/// match gives StaleRewriteMatch. A wire closed into a loop, or joined to two edges that
/// are not Plain, keeps an Identity node.
pub fn apply(
    graph: &mut Graph,
    step: impl Into<Step>,
    occurrence: &Occurrence,
    verification: Verification,
) -> Result<StepReport> {
    let step = step.into();
    graph.validate()?;
    graph.space().site(occurrence.site)?;
    let [source, target] = step.sides()?;
    let (source, target) = (Pattern::new(&source)?, Pattern::new(&target)?);
    // Unknown IDs in the occurrence are the only errors here.
    if !source.occurs(graph, occurrence).unwrap_or(false) {
        return Err(Error::StaleRewriteMatch);
    }
    let matrix = match verification {
        Verification::Exact(limits) => Some(evaluate(graph, limits)?),
        Verification::NotRequested => None,
    };
    let mut changed = graph.clone();
    replace(&mut changed, &source, &target, occurrence)?;
    let audit = audit_change(
        super::CostRelation::UnchangedTerms,
        &changed,
        &boundaries(graph)?,
        &transport_terms(graph)?,
        matrix.as_ref(),
        verification,
    );
    let semantics = audit?.semantics;
    let added = changed.nodes().filter(|(id, _)| graph.node(*id).is_err());
    let report = StepReport {
        step,
        occurrence: occurrence.clone(),
        added_nodes: added.map(|(id, _)| id).collect(),
        semantics,
    };
    *graph = changed;
    Ok(report)
}
fn replace(graph: &mut Graph, source: &Pattern, target: &Pattern, at: &Occurrence) -> Result<()> {
    let mut old = at.nodes.clone();
    let mut legs = at.legs.clone();
    for (k, end) in source.legs.iter().enumerate() {
        // Cut a bare wire once; its second half becomes a new edge.
        if let End::Wire(j) = *end
            && k < j
        {
            let cut = graph.add_node(NodeKind::Identity, at.site, None)?;
            let far = graph.edge(legs[k].edge)?.endpoints[legs[k].end];
            graph.reconnect(legs[k], cut)?;
            let edge = graph.add_edge(cut, far, EdgeKind::Plain)?;
            legs[j] = Port { edge, end: 0 };
            old.push(cut);
        }
    }
    let mut new = vec![];
    for &(kind, phase) in &target.nodes {
        new.push(graph.add_node(kind, at.site, phase)?);
    }
    for &[a, b] in &target.edges {
        graph.add_edge(new[a], new[b], EdgeKind::Plain)?;
    }
    let mut joints = vec![];
    for (k, end) in target.legs.iter().enumerate() {
        match *end {
            End::Node(j) => graph.reconnect(legs[k], new[j])?,
            End::Wire(j) if k < j => {
                let joint = graph.add_node(NodeKind::Identity, at.site, None)?;
                graph.reconnect(legs[k], joint)?;
                graph.reconnect(legs[j], joint)?;
                joints.push(joint);
            }
            End::Wire(_) => {}
        }
    }
    for id in old {
        graph.remove_node(id)?;
    }
    for id in joints {
        splice(graph, id)?;
    }
    Ok(())
}
/// Remove an Identity node between two different edges if one is Plain and none is a
/// transport. Two H edges stay apart, since cancelling them is a derived rule.
fn splice(graph: &mut Graph, id: NodeId) -> Result<()> {
    let ports = graph.ports(id)?;
    let kinds = [
        graph.edge(ports[0].edge)?.kind,
        graph.edge(ports[1].edge)?.kind,
    ];
    if ports[0].edge != ports[1].edge
        && kinds.contains(&EdgeKind::Plain)
        && !kinds.contains(&EdgeKind::Transport)
    {
        join_identity(graph, id)?;
    }
    Ok(())
}
/// Write a graph with the generators used by the axioms: every Hadamard edge becomes an H
/// node, and Identity nodes inside wires are removed. The matrix and scalar are unchanged.
pub fn expose_generators(graph: &Graph) -> Result<Graph> {
    graph.validate()?;
    let mut result = graph.clone();
    for (id, edge) in graph.edges() {
        if edge.kind == EdgeKind::Hadamard {
            let [a, b] = edge.endpoints;
            let h = result.add_node(NodeKind::Hadamard, graph.node(a)?.site, None)?;
            result.remove_edge(id)?;
            result.add_edge(a, h, EdgeKind::Plain)?;
            result.add_edge(h, b, EdgeKind::Plain)?;
        }
    }
    for (id, node) in graph.nodes() {
        if node.kind == NodeKind::Identity {
            splice(&mut result, id)?;
        }
    }
    Ok(result)
}
/// Whether two graphs are the same diagram: equal spaces, scalars, and factors, and a
/// bijection of nodes that keeps kinds, phases, sites, edges, and ordered boundaries.
/// IDs and layouts are ignored. The search may take exponential time; `max_work` bounds
/// the candidate nodes tried.
pub fn same_diagram(a: &Graph, b: &Graph, max_work: usize) -> Result<bool> {
    a.validate()?;
    b.validate()?;
    let shape = |g: &Graph| {
        let ends = [g.inputs().len(), g.outputs().len()];
        (g.node_count(), g.edge_count(), ends, g.scalar(), g.factor())
    };
    if shape(a) != shape(b) || a.space() != b.space() {
        return Ok(false);
    }
    // Boundaries come first, so their images are fixed.
    let order = |g: &Graph| {
        let mut ids = [g.inputs(), g.outputs()].concat();
        let inner = g.nodes().filter(|(_, n)| n.kind != NodeKind::Boundary);
        ids.extend(inner.map(|(id, _)| id));
        ids
    };
    let (left, right) = (order(a), order(b));
    let fixed = a.inputs().len() + a.outputs().len();
    let (la, lb) = (links(a), links(b));
    let key = |g: &Graph, id| {
        let node = g.node(id).expect("listed node");
        (node.kind, node.phase, node.site)
    };
    let fits = |chosen: &[NodeId], id| {
        let k = chosen.len();
        key(a, left[k]) == key(b, id)
            && (k >= fixed || right[k] == id)
            && between(&la, left[k], left[k]) == between(&lb, id, id)
            && (0..k).all(|j| between(&la, left[j], left[k]) == between(&lb, chosen[j], id))
    };
    let mut search = Search {
        hosts: right.clone(),
        size: left.len(),
        work: max_work,
        fits: &fits,
    };
    Ok(!search.run(&mut vec![], &mut |_| false)?)
}

/// A sequence of steps from a starting diagram. It proves that the starting and the
/// current diagram are equal in the calculus.
#[derive(Debug, Clone, PartialEq)]
pub struct Derivation {
    start: Graph,
    current: Graph,
    steps: Vec<(Step, Occurrence)>,
}
impl Derivation {
    /// Start from the diagram written with the generators of the axioms.
    pub fn new(start: &Graph) -> Result<Self> {
        let start = expose_generators(start)?;
        Ok(Self {
            current: start.clone(),
            start,
            steps: vec![],
        })
    }
    pub fn start(&self) -> &Graph {
        &self.start
    }
    pub fn current(&self) -> &Graph {
        &self.current
    }
    pub fn steps(&self) -> &[(Step, Occurrence)] {
        &self.steps
    }
    /// Apply and record one step. A failed step changes nothing.
    pub fn step(
        &mut self,
        step: impl Into<Step>,
        occurrence: &Occurrence,
        verification: Verification,
    ) -> Result<StepReport> {
        let step = step.into();
        let report = apply(&mut self.current, step.clone(), occurrence, verification)?;
        self.steps.push((step, occurrence.clone()));
        Ok(report)
    }
    /// Whether every recorded step, also inside the lemmas used, belongs to one ruleset.
    pub fn uses_only(&self, ruleset: Ruleset) -> Result<bool> {
        for (step, _) in &self.steps {
            let member = match step {
                Step::Axiom(step) => ruleset.contains(**step)?,
                Step::Lemma { lemma, .. } => lemma.derivation.uses_only(ruleset)?,
            };
            if !member {
                return Ok(false);
            }
        }
        Ok(true)
    }
    /// Repeat all steps from the start and compare the result with `end`, also written
    /// with the generators of the axioms.
    pub fn proves(&self, end: &Graph, verification: Verification, max_work: usize) -> Result<bool> {
        let mut graph = self.start.clone();
        for (step, occurrence) in &self.steps {
            apply(&mut graph, step.clone(), occurrence, verification)?;
        }
        same_diagram(&graph, &expose_generators(end)?, max_work)
    }
}

/// An equation with its derivation, for use as a step in later derivations.
#[derive(Debug, Clone, PartialEq)]
pub struct Lemma {
    sides: [Graph; 2],
    derivation: Derivation,
}
impl Lemma {
    /// Replay a derivation without matrices and keep the equation of its start and `end`.
    /// The error is InvalidGraphRewrite if they are not proved equal, if a side has both
    /// nodes and bare wires, or if there are H or transport edges or several sites.
    pub fn new(derivation: Derivation, end: &Graph, max_work: usize) -> Result<Arc<Self>> {
        let sides = [derivation.start.clone(), expose_generators(end)?];
        let local = |side: &Graph| {
            let mut edges = side.edges().map(|(_, edge)| edge);
            let plain = edges.all(|edge| edge.kind == EdgeKind::Plain);
            plain && side.space().sites().count() == 1
        };
        let mut valid = sides.iter().all(local);
        for side in &sides {
            let pattern = Pattern::new(side)?;
            let bare = pattern.legs.iter().any(|end| matches!(end, End::Wire(_)));
            valid &= !bare || pattern.nodes.is_empty();
        }
        if !valid || !derivation.proves(&sides[1], Verification::NotRequested, max_work)? {
            return Err(Error::InvalidGraphRewrite);
        }
        Ok(Arc::new(Self { sides, derivation }))
    }
    /// The two equal diagrams.
    pub fn sides(&self) -> &[Graph; 2] {
        &self.sides
    }
    pub fn derivation(&self) -> &Derivation {
        &self.derivation
    }
}
