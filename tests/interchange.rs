// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026, 2027 OpenQL Project
use geozx::{interchange::*, *};

fn sample() -> Graph {
    let mut space = EuclideanSpace::new(2);
    let a = space
        .add_site(Point::new(vec![0.1, -2.5e-7]).unwrap())
        .unwrap();
    let b = space.add_site(Point::new(vec![3., 4.]).unwrap()).unwrap();
    let mut g = Graph::new(space);
    let phase = |n, d| Some(RationalPhase::new(n, d).unwrap());
    let input = g.add_node(NodeKind::Boundary, a, None).unwrap();
    let z = g.add_node(NodeKind::ZSpider, a, phase(1, 3)).unwrap();
    let gone = g.add_node(NodeKind::ZSpider, a, phase(0, 1)).unwrap();
    let x = g.add_node(NodeKind::XSpider, b, phase(1, 1)).unwrap();
    let h = g.add_node(NodeKind::Hadamard, b, None).unwrap();
    let identity = g.add_node(NodeKind::Identity, b, None).unwrap();
    let output = g.add_node(NodeKind::Boundary, b, None).unwrap();
    g.remove_node(gone).unwrap();
    for (a, b, kind) in [
        (input, z, EdgeKind::Plain),
        (z, x, EdgeKind::Transport),
        (x, h, EdgeKind::Plain),
        (h, identity, EdgeKind::Plain),
        (identity, output, EdgeKind::Plain),
        (z, z, EdgeKind::Hadamard),
        (x, x, EdgeKind::Plain),
    ] {
        g.add_edge(a, b, kind).unwrap();
    }
    g.set_boundaries(vec![input], vec![output]).unwrap();
    g.set_layout(z, Some(LayoutPoint::new(1.5, -0.25).unwrap()))
        .unwrap();
    g.multiply_scalar(Cyclotomic8::new([i128::MAX, 1, 0, -7], 3))
        .unwrap();
    g.multiply_factor(GlobalFactor {
        sqrt2_power: -(1 << 100),
        phase: RationalPhase::new(2, 7).unwrap(),
    })
    .unwrap();
    g
}
#[test]
fn graphs_round_trip_with_scalar_geometry_layout_and_boundary_order() {
    let g = sample();
    let text = write_graph(&g).unwrap();
    let back = read_graph(&text, InterchangeLimits::default()).unwrap();
    assert_eq!(write_graph(&back).unwrap(), text);
    assert_eq!((back.scalar(), back.factor()), (g.scalar(), g.factor()));
    let nodes = |g: &Graph| {
        g.nodes()
            .map(|(_, n)| (n.kind, n.phase, n.layout))
            .collect::<Vec<_>>()
    };
    assert_eq!(nodes(&back), nodes(&g));
    let sites = |g: &Graph| {
        g.space()
            .sites()
            .map(|(_, p)| p.clone())
            .collect::<Vec<_>>()
    };
    assert_eq!(sites(&back), sites(&g));
    let kinds = |g: &Graph| g.edges().map(|(_, e)| e.kind).collect::<Vec<_>>();
    assert_eq!(kinds(&back), kinds(&g));
    // The empty graph in dimension zero keeps its standard site.
    let empty = write_graph(&Graph::default()).unwrap();
    let back = read_graph(&empty, InterchangeLimits::default()).unwrap();
    assert_eq!(back, Graph::default());
}
#[test]
fn a_handwritten_document_has_its_defined_matrix() {
    // diag(1, i) followed by H, written without the serializer.
    let text = r#" { "outputs" : [2], "inputs":[0], "version":1, "format":"geozx-graph",
      "dimension":0, "sites":[[]],
      "nodes":[{"kind":"boundary","site":0},{"site":0,"phase":"1/2","kind":"z"},
               {"kind":"boundary","site":0}],
      "edges":[[0,1,"plain"],[1,2,"hadamard"]],
      "scalar":{"coefficients":["1","0","0","0"],"exponent":0},
      "factor":{"sqrt2_power":"2","phase":"0/1"} } "#;
    let g = read_graph(text, InterchangeLimits::default()).unwrap();
    let matrix = evaluate(&g, EvaluationLimits::default()).unwrap();
    // sqrt(2)^2 / sqrt(2) [[1, i], [1, -i]].
    let root = Cyclotomic8::new([0, 1, 0, -1], 0);
    for (row, power) in [(0, 2), (1, 6)] {
        assert_eq!(matrix.get(row, 0), Some(root));
        let expected = root.checked_mul(Cyclotomic8::omega(power)).unwrap();
        assert_eq!(matrix.get(row, 1), Some(expected));
    }
}
#[test]
fn malformed_documents_and_budgets_are_rejected() {
    let limits = InterchangeLimits::default();
    let text = write_graph(&sample()).unwrap();
    let parse = |text: &str| read_graph(text, limits).map(|_| ());
    // No proper prefix is a document.
    for end in (0..text.len() - 1).filter(|&k| text.is_char_boundary(k)) {
        assert!(parse(&text[..end]).is_err(), "{end}");
    }
    let mut changed = 0;
    for (old, new) in [
        ("geozx-graph", "other"),
        ("\"version\":1", "\"version\":2"),
        ("\"version\":1", "\"version\":-1"),
        ("\"version\":1", "\"version\":1,\"version\":1"),
        ("\"version\":1", "\"version\":1,\"extra\":[]"),
        ("\"version\":1", "\"version\":\"1\""),
        ("\"dimension\":2", "\"dimension\":true"),
        ("\"dimension\":2", "\"dimension\":0"),
        ("\"dimension\":2", "\"dimension\":3"),
        ("[3.0, 4.0]", "[3.0, 1e999]"),
        ("[3.0, 4.0]", "{\"a\":1}"),
        ("[3.0, 4.0]", "[[[[[[1]]]]]]"),
        ("\"kind\":\"hadamard\"", "\"kind\":\"w\""),
        ("\"kind\":\"hadamard\"", "\"kind\":3"),
        (
            "\"kind\":\"hadamard\"",
            "\"kind\":\"hadamard\",\"phase\":\"1/2\"",
        ),
        (
            "\"kind\":\"hadamard\"",
            "\"kind\":\"hadamard\",\"note\":\"a\\\\b\"",
        ),
        ("\"site\":0", "\"site\":9"),
        ("\"1/3\"", "\"1\""),
        ("\"1/3\"", "\"1/0\""),
        ("\"1/3\"", "\"x/3\""),
        ("[1.5, -0.25]", "[1.5]"),
        ("[0,1,\"plain\"]", "[0,77,\"plain\"]"),
        ("[0,1,\"plain\"]", "[0,1,\"plain\",0]"),
        ("[0,1,\"plain\"]", "7"),
        ("\"inputs\":[0]", "\"inputs\":[]"),
        ("\"exponent\":3", "\"exponent\":4294967296"),
        ("\"exponent\":3", "\"exponent\":3,\"b\":1"),
        ("\"2/7\"", "\"2/7\",\"b\":1"),
        ("\"-7\"", "-7"),
        ("\"-7\"", "\"seven\""),
        ("\"factor\":{", "\"factor\":{,"),
    ] {
        let bad = text.replacen(old, new, 1);
        assert_ne!(bad, text, "{old}");
        assert!(parse(&bad).is_err(), "{old} -> {new}");
        changed += 1;
    }
    assert_eq!(changed, 31);
    assert!(parse(&(text.clone() + "x")).is_err());
    assert!(matches!(parse("[1]"), Err(Error::InterchangeSyntax { .. })));
    let small = InterchangeLimits {
        max_bytes: text.len() - 1,
        ..limits
    };
    assert_eq!(
        read_graph(&text, small),
        Err(Error::InterchangeLimit(Some("max_bytes")))
    );
    let few = InterchangeLimits {
        max_values: 20,
        ..limits
    };
    assert_eq!(
        read_graph(&text, few),
        Err(Error::InterchangeLimit(Some("max_values")))
    );
}
#[test]
fn drawings_contain_every_node_and_edge() {
    let g = sample();
    let dot = write_dot(&g).unwrap();
    assert_eq!(dot.matches(" -- ").count(), g.edge_count());
    assert_eq!(dot.matches("[label=").count(), g.node_count());
    for text in ["in 0", "out 0", "π/3", "\"π\"", "\"H\"", "style=bold"] {
        assert!(dot.contains(text), "{text}");
    }
    // A part without inputs gets its own columns.
    let mut g = g;
    let site = g.space().sites().next().unwrap().0;
    let apart = Some(RationalPhase::ZERO);
    g.add_node(NodeKind::XSpider, site, apart).unwrap();
    let svg = write_svg(&g).unwrap();
    assert!(svg.starts_with("<svg ") && svg.ends_with("</svg>\n"));
    // Five edges join distinct nodes; two self-loops and the nodes are shapes.
    assert_eq!(svg.matches("<path ").count(), 5);
    assert_eq!(svg.matches("<text ").count(), g.node_count());
    // The first node can lie outside the part with the inputs.
    let mut apart = Graph::default();
    let site = apart.space().standard_site().unwrap();
    let zero = Some(RationalPhase::ZERO);
    apart.add_node(NodeKind::ZSpider, site, zero).unwrap();
    let ends = [0; 2].map(|_| apart.add_node(NodeKind::Boundary, site, None).unwrap());
    apart.add_edge(ends[0], ends[1], EdgeKind::Plain).unwrap();
    apart.set_boundaries(vec![ends[0]], vec![ends[1]]).unwrap();
    assert_eq!(write_svg(&apart).unwrap().matches("<text ").count(), 3);
    // Stored layouts are used when they are complete: unit steps are 60 pixels.
    let mut g = Graph::default();
    let site = g.space().standard_site().unwrap();
    for (x, n) in [(0., 0), (2., 3)] {
        let phase = RationalPhase::new(n, 2).unwrap();
        let id = g.add_node(NodeKind::ZSpider, site, Some(phase)).unwrap();
        g.set_layout(id, Some(LayoutPoint::new(x, 1.).unwrap()))
            .unwrap();
    }
    let svg = write_svg(&g).unwrap();
    assert!(svg.contains("cx=\"150\" cy=\"30\"") && svg.contains("3π/2"));
    let zero = Some(RationalPhase::ZERO);
    let id = g.add_node(NodeKind::ZSpider, site, zero).unwrap();
    let far = LayoutPoint::new(-f64::MAX, f64::MAX).unwrap();
    g.set_layout(id, Some(far)).unwrap();
    assert_eq!(write_svg(&g), Err(Error::NonFiniteCoordinate));
    assert!(
        write_svg(&Graph::default())
            .unwrap()
            .contains("width=\"60\"")
    );
}
#[test]
fn every_required_member_is_checked() {
    let text = write_graph(&Graph::default()).unwrap();
    // Rename one member at a time: it is then missing, and the new name is unknown.
    for name in [
        "format",
        "version",
        "dimension",
        "sites",
        "nodes",
        "edges",
        "inputs",
    ] {
        let quoted = format!("\"{name}\"");
        assert!(text.contains(&quoted), "{name}");
        let broken = text.replacen(&quoted, "\"other\"", 1);
        let result = read_graph(&broken, InterchangeLimits::default());
        assert!(
            matches!(result, Err(Error::InterchangeSyntax { .. })),
            "{name}: {result:?}"
        );
    }
}
