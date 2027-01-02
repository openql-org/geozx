// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project

//! Versioned JSON interchange for complete graphs, and Graphviz and SVG drawings.
use crate::{
    Cyclotomic8, EdgeKind, Error, EuclideanSpace, GlobalFactor, Graph, LayoutPoint, NodeKind,
    Point, RationalPhase, Result,
};
use std::{collections::BTreeMap, fmt::Write};

#[derive(Debug, Clone, Copy)]
pub struct InterchangeLimits {
    pub max_bytes: usize,
    /// JSON values, including nested ones.
    pub max_values: usize,
}
impl Default for InterchangeLimits {
    fn default() -> Self {
        Self {
            max_bytes: 16_000_000,
            max_values: 2_000_000,
        }
    }
}
const NODES: [(NodeKind, &str); 5] = [
    (NodeKind::Boundary, "boundary"),
    (NodeKind::ZSpider, "z"),
    (NodeKind::XSpider, "x"),
    (NodeKind::Hadamard, "hadamard"),
    (NodeKind::Identity, "identity"),
];
const EDGES: [(EdgeKind, &str); 3] = [
    (EdgeKind::Plain, "plain"),
    (EdgeKind::Hadamard, "hadamard"),
    (EdgeKind::Transport, "transport"),
];
fn name<K: PartialEq>(table: &[(K, &'static str)], kind: &K) -> &'static str {
    let entry = table.iter().find(|(k, _)| k == kind);
    entry.map_or("", |(_, name)| name)
}

/// Write a validated graph. Sites, nodes, and edges are numbered by position, in
/// identifier order; the tensor, scalar, geometry, and layout are retained.
pub fn write_graph(graph: &Graph) -> Result<String> {
    graph.validate()?;
    let space = graph.space();
    let sites: BTreeMap<_, _> = space.sites().enumerate().map(|(i, s)| (s.0, i)).collect();
    let nodes: BTreeMap<_, _> = graph.nodes().enumerate().map(|(i, n)| (n.0, i)).collect();
    let points = space.sites().map(|(_, p)| format!("{:?}", p.coordinates()));
    let node_list = graph.nodes().map(|(_, n)| {
        let mut text = format!(
            "{{\"kind\":\"{}\",\"site\":{}",
            name(&NODES, &n.kind),
            sites[&n.site]
        );
        if let Some(p) = n.phase {
            text += &format!(",\"phase\":\"{}/{}\"", p.numerator(), p.denominator());
        }
        if let Some(layout) = n.layout {
            text += &format!(",\"layout\":{:?}", layout.coordinates());
        }
        text + "}"
    });
    let edge_list = graph.edges().map(|(_, e)| {
        let [a, b] = e.endpoints.map(|id| nodes[&id]);
        format!("[{a},{b},\"{}\"]", name(&EDGES, &e.kind))
    });
    let boundary = |ids: &[crate::NodeId]| -> Vec<usize> { ids.iter().map(|i| nodes[i]).collect() };
    let (scalar, factor) = (graph.scalar(), graph.factor());
    let coefficients = scalar.coefficients().map(|c| format!("\"{c}\""));
    let join = |items: Vec<String>| items.join(",\n");
    Ok(format!(
        "{{\"format\":\"geozx-graph\",\"version\":1,\"dimension\":{},\n\"sites\":[{}],\n\
         \"nodes\":[\n{}],\n\"edges\":[\n{}],\n\"inputs\":{:?},\"outputs\":{:?},\n\
         \"scalar\":{{\"coefficients\":[{}],\"exponent\":{}}},\n\
         \"factor\":{{\"sqrt2_power\":\"{}\",\"phase\":\"{}/{}\"}}}}\n",
        space.dimension(),
        join(points.collect()),
        join(node_list.collect()),
        join(edge_list.collect()),
        boundary(graph.inputs()),
        boundary(graph.outputs()),
        coefficients.join(","),
        scalar.exponent(),
        factor.sqrt2_power,
        factor.phase.numerator(),
        factor.phase.denominator()
    ))
}

fn label(graph: &Graph, id: crate::NodeId, kind: NodeKind, phase: Option<RationalPhase>) -> String {
    let ordinal = |list: &[crate::NodeId]| list.iter().position(|&b| b == id);
    match (kind, phase) {
        (NodeKind::Hadamard, _) => "H".into(),
        (NodeKind::Boundary, _) => match (ordinal(graph.inputs()), ordinal(graph.outputs())) {
            (Some(i), _) => format!("in {i}"),
            (None, i) => format!("out {}", i.unwrap_or_default()),
        },
        (_, Some(p)) if p != RationalPhase::ZERO => match (p.numerator(), p.denominator()) {
            (1, 1) => "π".into(),
            (1, d) => format!("π/{d}"),
            (n, d) => format!("{n}π/{d}"),
        },
        _ => String::new(),
    }
}
/// Render a graph for Graphviz. This is a picture, not an interchange format.
pub fn write_dot(graph: &Graph) -> Result<String> {
    graph.validate()?;
    let mut text = String::from("graph geozx {\n  rankdir=LR;\n");
    for (id, node) in graph.nodes() {
        let label = label(graph, id, node.kind, node.phase);
        let style = match node.kind {
            NodeKind::ZSpider => "shape=circle,style=filled,fillcolor=\"#ccffcc\"",
            NodeKind::XSpider => "shape=circle,style=filled,fillcolor=\"#ff8888\"",
            NodeKind::Hadamard => "shape=box,style=filled,fillcolor=\"#ffff88\"",
            NodeKind::Identity => "shape=point",
            NodeKind::Boundary => "shape=plaintext",
        };
        // Writing to a String cannot fail.
        let _ = writeln!(text, "  n{} [label=\"{label}\",{style}];", id.index());
    }
    for (_, edge) in graph.edges() {
        let [a, b] = edge.endpoints.map(|id| id.index());
        let style = match edge.kind {
            EdgeKind::Plain => "",
            EdgeKind::Hadamard => " [color=blue,style=dashed]",
            EdgeKind::Transport => " [style=bold]",
        };
        let _ = writeln!(text, "  n{a} -- n{b}{style};");
    }
    text.push_str("}\n");
    Ok(text)
}

/// Horizontal and vertical positions for drawing: complete stored layouts, or columns
/// by distance from the inputs with outputs last.
fn positions(graph: &Graph) -> BTreeMap<crate::NodeId, [f64; 2]> {
    let layouts = graph
        .nodes()
        .map(|(id, n)| Some((id, n.layout?.coordinates())));
    if let Some(stored) = layouts.collect() {
        return stored;
    }
    let mut near: BTreeMap<_, Vec<_>> = BTreeMap::new();
    for (_, edge) in graph.edges() {
        let [a, b] = edge.endpoints;
        near.entry(a).or_default().push(b);
        near.entry(b).or_default().push(a);
    }
    let mut columns: Vec<Vec<crate::NodeId>> = vec![];
    let mut seen: std::collections::BTreeSet<_> = graph.outputs().iter().copied().collect();
    // Parts with inputs come first, then every other part from its first node.
    let starts = graph.nodes().map(|(id, _)| vec![id]);
    for mut layer in std::iter::once(graph.inputs().to_vec()).chain(starts) {
        while !layer.is_empty() {
            layer.retain(|&id| seen.insert(id));
            let next = layer
                .iter()
                .filter_map(|id| near.get(id))
                .flatten()
                .copied();
            let next = next.filter(|id| !seen.contains(id)).collect();
            columns.push(std::mem::replace(&mut layer, next));
        }
    }
    columns.push(graph.outputs().to_vec());
    let mut result = BTreeMap::new();
    for (x, column) in columns.iter().filter(|c| !c.is_empty()).enumerate() {
        for (y, &id) in column.iter().enumerate() {
            result.insert(id, [x as f64, y as f64]);
        }
    }
    result
}
/// Draw a graph as a standalone SVG image. Drawing positions have no geometric meaning.
pub fn write_svg(graph: &Graph) -> Result<String> {
    graph.validate()?;
    let positions = positions(graph);
    let mut low = [f64::INFINITY; 2];
    let mut high = [f64::NEG_INFINITY; 2];
    for position in positions.values() {
        for k in 0..2 {
            low[k] = low[k].min(position[k]);
            high[k] = high[k].max(position[k]);
        }
    }
    if positions.is_empty() {
        (low, high) = ([0.; 2], [0.; 2]);
    }
    let place = |id| {
        let position: [f64; 2] = positions[&id];
        [0, 1].map(|k| 30. + 60. * (position[k] - low[k]))
    };
    let size = [0, 1].map(|k| 60. + 60. * (high[k] - low[k]));
    if size.iter().any(|x| !x.is_finite()) {
        return Err(Error::NonFiniteCoordinate);
    }
    let mut text = format!(
        "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"{0}\" height=\"{1}\" \
         viewBox=\"0 0 {0} {1}\" font-family=\"sans-serif\" font-size=\"10\" \
         text-anchor=\"middle\">\n<rect width=\"100%\" height=\"100%\" fill=\"white\"/>\n",
        size[0], size[1]
    );
    // Parallel edges bend apart and self-loops become circles.
    let mut drawn: BTreeMap<_, usize> = BTreeMap::new();
    for (_, edge) in graph.edges() {
        let [a, b] = edge.endpoints;
        let copy = drawn.entry((a.min(b), a.max(b))).or_default();
        let bend = [0., 24., -24., 48., -48.][*copy % 5];
        *copy += 1;
        let ([ax, ay], [bx, by]) = (place(a), place(b));
        let style = match edge.kind {
            EdgeKind::Plain => "stroke=\"black\"",
            EdgeKind::Hadamard => "stroke=\"#2266ff\" stroke-dasharray=\"4 2\"",
            EdgeKind::Transport => "stroke=\"black\" stroke-width=\"3\"",
        };
        let _ = if a == b {
            let radius = 10 + 3 * *copy;
            let y = ay - radius as f64;
            writeln!(
                text,
                "<circle cx=\"{ax}\" cy=\"{y}\" r=\"{radius}\" fill=\"none\" {style}/>"
            )
        } else {
            let (x, y) = ((ax + bx) / 2. + bend, (ay + by) / 2. + bend);
            writeln!(
                text,
                "<path d=\"M{ax} {ay}Q{x} {y} {bx} {by}\" fill=\"none\" {style}/>"
            )
        };
    }
    for (id, node) in graph.nodes() {
        let [x, y] = place(id);
        let shape = match node.kind {
            NodeKind::ZSpider => format!(
                "<circle cx=\"{x}\" cy=\"{y}\" r=\"11\" fill=\"#ccffcc\" stroke=\"black\"/>"
            ),
            NodeKind::XSpider => format!(
                "<circle cx=\"{x}\" cy=\"{y}\" r=\"11\" fill=\"#ff8888\" stroke=\"black\"/>"
            ),
            NodeKind::Hadamard => format!(
                "<rect x=\"{}\" y=\"{}\" width=\"14\" height=\"14\" fill=\"#ffff88\" stroke=\"black\"/>",
                x - 7.,
                y - 7.
            ),
            NodeKind::Boundary | NodeKind::Identity => {
                format!("<circle cx=\"{x}\" cy=\"{y}\" r=\"3\"/>")
            }
        };
        let label = label(graph, id, node.kind, node.phase);
        let baseline = if node.kind == NodeKind::Boundary {
            y - 8.
        } else {
            y + 3.5
        };
        let _ = writeln!(
            text,
            "{shape}<text x=\"{x}\" y=\"{baseline}\">{label}</text>"
        );
    }
    text.push_str("</svg>\n");
    Ok(text)
}

/// Read version 1 of the interchange format. Unknown, missing, and duplicate members
/// are errors, and the resulting graph is validated before it is returned.
pub fn read_graph(source: &str, limits: InterchangeLimits) -> Result<Graph> {
    if source.len() > limits.max_bytes {
        return Err(Error::InterchangeLimit(Some("max_bytes")));
    }
    let mut parser = Parser {
        source: source.as_bytes(),
        at: 0,
        values: limits.max_values,
    };
    let document = parser.value(0)?;
    parser.space();
    if parser.at != source.len() {
        return Err(parser.error());
    }
    let mut root = document.object()?;
    if root.take("format")?.string()? != "geozx-graph" || root.take("version")?.index()? != 1 {
        return Err(Error::InterchangeSyntax { offset: 0 });
    }
    let dimension = root.take("dimension")?.index()?;
    let mut space = EuclideanSpace::new(dimension);
    let points = root.take("sites")?.array()?;
    if dimension == 0 && points.len() != 1 {
        return Err(Error::ZeroDimensionalSite);
    }
    for point in points {
        let coordinates = point.array()?.into_iter().map(|c| c.float());
        let point = Point::new(coordinates.collect::<Result<_>>()?)?;
        if dimension > 0 || !point.coordinates().is_empty() {
            space.add_site(point)?;
        }
    }
    let sites: Vec<_> = space.sites().map(|(id, _)| id).collect();
    let mut graph = Graph::new(space);
    let mut nodes = vec![];
    for node in root.take("nodes")?.array()? {
        let mut node = node.object()?;
        let kind = node.take("kind")?.kind(&NODES)?;
        let site = node.take("site")?.index()?;
        let site = *sites.get(site).ok_or(Error::UnknownSite)?;
        let phase = node.optional("phase").map(Value::phase).transpose()?;
        let id = graph.add_node(kind, site, phase)?;
        if let Some(layout) = node.optional("layout") {
            let [x, y] = layout.exactly()?;
            graph.set_layout(id, Some(LayoutPoint::new(x.float()?, y.float()?)?))?;
        }
        node.finish()?;
        nodes.push(id);
    }
    let node = |value: Value| {
        let id = nodes.get(value.index()?).copied();
        id.ok_or(Error::UnknownNode)
    };
    for edge in root.take("edges")?.array()? {
        let [a, b, kind] = edge.exactly()?;
        graph.add_edge(node(a)?, node(b)?, kind.kind(&EDGES)?)?;
    }
    let mut boundary = |key| -> Result<Vec<_>> {
        let list = root.take(key)?.array()?;
        list.into_iter().map(node).collect()
    };
    let (inputs, outputs) = (boundary("inputs")?, boundary("outputs")?);
    graph.set_boundaries(inputs, outputs)?;
    let mut scalar = root.take("scalar")?.object()?;
    let mut coefficients = [0; 4];
    let values: [Value; 4] = scalar.take("coefficients")?.exactly()?;
    for (slot, value) in coefficients.iter_mut().zip(values) {
        *slot = value.integer()?;
    }
    let exponent = scalar.take("exponent")?.index()?;
    let exponent = u32::try_from(exponent).map_err(|_| Error::ArithmeticOverflow)?;
    scalar.finish()?;
    graph.multiply_scalar(Cyclotomic8::new(coefficients, exponent))?;
    let mut factor = root.take("factor")?.object()?;
    let sqrt2_power = factor.take("sqrt2_power")?.integer()?;
    let phase = factor.take("phase")?.phase()?;
    factor.finish()?;
    graph.multiply_factor(GlobalFactor { sqrt2_power, phase })?;
    root.finish()?;
    graph.validate()?;
    Ok(graph)
}

/// The JSON subset used by the format: no literals and no string escapes.
enum Data {
    Number(String),
    Text(String),
    Array(Vec<Value>),
    Object(BTreeMap<String, Value>),
}
struct Value {
    data: Data,
    offset: usize,
}
struct Members {
    members: BTreeMap<String, Value>,
    offset: usize,
}
impl Members {
    fn error(&self) -> Error {
        Error::InterchangeSyntax {
            offset: self.offset,
        }
    }
    fn optional(&mut self, key: &str) -> Option<Value> {
        self.members.remove(key)
    }
    fn take(&mut self, key: &str) -> Result<Value> {
        self.optional(key).ok_or_else(|| self.error())
    }
    fn finish(self) -> Result<()> {
        if self.members.is_empty() {
            Ok(())
        } else {
            Err(self.error())
        }
    }
}
impl Value {
    fn error(&self) -> Error {
        Error::InterchangeSyntax {
            offset: self.offset,
        }
    }
    fn object(self) -> Result<Members> {
        let offset = self.offset;
        match self.data {
            Data::Object(members) => Ok(Members { members, offset }),
            _ => Err(self.error()),
        }
    }
    fn array(self) -> Result<Vec<Value>> {
        match self.data {
            Data::Array(items) => Ok(items),
            _ => Err(self.error()),
        }
    }
    fn exactly<const N: usize>(self) -> Result<[Value; N]> {
        let error = self.error();
        self.array()?.try_into().map_err(|_| error)
    }
    fn string(&self) -> Result<&str> {
        match &self.data {
            Data::Text(text) => Ok(text),
            _ => Err(self.error()),
        }
    }
    fn number<T: std::str::FromStr>(&self) -> Result<T> {
        match &self.data {
            Data::Number(text) => text.parse().map_err(|_| self.error()),
            _ => Err(self.error()),
        }
    }
    fn index(&self) -> Result<usize> {
        self.number()
    }
    fn float(&self) -> Result<f64> {
        self.number()
    }
    /// Integers beyond binary64 precision are strings.
    fn integer(&self) -> Result<i128> {
        self.string()?.parse().map_err(|_| self.error())
    }
    fn phase(self) -> Result<RationalPhase> {
        let parts = self.string()?.split_once('/');
        let (n, d) = parts.ok_or_else(|| self.error())?;
        match (n.parse(), d.parse()) {
            (Ok(n), Ok(d)) => RationalPhase::new(n, d),
            _ => Err(self.error()),
        }
    }
    fn kind<K: Copy>(&self, table: &[(K, &str)]) -> Result<K> {
        let text = self.string()?;
        let entry = table.iter().find(|(_, name)| *name == text);
        entry.map(|(kind, _)| *kind).ok_or_else(|| self.error())
    }
}
struct Parser<'a> {
    source: &'a [u8],
    at: usize,
    values: usize,
}
impl Parser<'_> {
    fn error(&self) -> Error {
        Error::InterchangeSyntax { offset: self.at }
    }
    fn peek(&self) -> u8 {
        self.source.get(self.at).copied().unwrap_or(0)
    }
    fn space(&mut self) {
        while matches!(self.peek(), b' ' | b'\n' | b'\r' | b'\t') {
            self.at += 1;
        }
    }
    fn accept(&mut self, byte: u8) -> bool {
        self.space();
        let found = self.peek() == byte;
        self.at += usize::from(found);
        found
    }
    fn expect(&mut self, byte: u8) -> Result<()> {
        if self.accept(byte) {
            Ok(())
        } else {
            Err(self.error())
        }
    }
    fn text(&mut self) -> Result<String> {
        self.expect(b'"')?;
        let start = self.at;
        while matches!(self.peek(), b' '..=b'~') && !matches!(self.peek(), b'"' | b'\\') {
            self.at += 1;
        }
        let text = String::from_utf8_lossy(&self.source[start..self.at]).into_owned();
        self.at += 1;
        if self.source.get(self.at - 1) != Some(&b'"') {
            self.at -= 1;
            return Err(self.error());
        }
        Ok(text)
    }
    fn value(&mut self, depth: usize) -> Result<Value> {
        self.space();
        let offset = self.at;
        self.values = self
            .values
            .checked_sub(1)
            .ok_or(Error::InterchangeLimit(Some("max_values")))?;
        // The format nests four levels; deeper input cannot be valid.
        if depth > 4 {
            return Err(self.error());
        }
        let data = match self.peek() {
            b'"' => Data::Text(self.text()?),
            b'[' => {
                self.at += 1;
                let mut items = vec![];
                if !self.accept(b']') {
                    loop {
                        items.push(self.value(depth + 1)?);
                        if !self.accept(b',') {
                            break;
                        }
                    }
                    self.expect(b']')?;
                }
                Data::Array(items)
            }
            b'{' => {
                self.at += 1;
                let mut members = BTreeMap::new();
                loop {
                    let key = self.text()?;
                    self.expect(b':')?;
                    let value = self.value(depth + 1)?;
                    if members.insert(key, value).is_some() {
                        return Err(self.error());
                    }
                    if !self.accept(b',') {
                        break;
                    }
                }
                self.expect(b'}')?;
                Data::Object(members)
            }
            _ => {
                let number = |b| matches!(b, b'0'..=b'9' | b'-' | b'+' | b'.' | b'e' | b'E');
                while number(self.peek()) {
                    self.at += 1;
                }
                let text = String::from_utf8_lossy(&self.source[offset..self.at]);
                if text.is_empty() {
                    return Err(self.error());
                }
                Data::Number(text.into_owned())
            }
        };
        Ok(Value { data, offset })
    }
}
