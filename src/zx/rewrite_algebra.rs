// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: Copyright 2026 OpenQL Project

use super::*;
fn zero(node: &Node) -> bool {
    matches!(node.kind, NodeKind::ZSpider | NodeKind::XSpider)
        && node.phase == Some(RationalPhase::ZERO)
}
fn neighbors(graph: &Graph, id: NodeId) -> Result<BTreeSet<NodeId>> {
    let mut found = BTreeSet::new();
    for port in graph.ports(id)? {
        let edge = graph.edge(port.edge)?;
        let other = edge.endpoints[1 - port.end];
        if edge.kind == EdgeKind::Plain && other != id {
            found.insert(other);
        }
    }
    Ok(found)
}
pub(super) fn find(graph: &Graph, rule: RuleId, id: EdgeId) -> Result<Option<RewriteMatch>> {
    let edge = graph.edge(id)?;
    let [a, b] = edge.endpoints;
    let na = graph.node(a)?;
    let nb = graph.node(b)?;
    if edge.kind != EdgeKind::Plain
        || a == b
        || !zero(na)
        || !zero(nb)
        || na.kind == nb.kind
        || na.site != nb.site
    {
        return Ok(None);
    }
    if rule == RuleId::Hopf {
        let mut connecting = vec![];
        for (e, item) in incident(graph, &[a, b])? {
            if item.endpoints == [a, a] || item.endpoints == [b, b] {
                return Ok(None);
            }
            if item.endpoints == [a, b] || item.endpoints == [b, a] {
                if item.kind != EdgeKind::Plain {
                    return Ok(None);
                }
                connecting.push(e);
            }
        }
        if connecting.len() != 2 || connecting[0] != id {
            return Ok(None);
        }
        return Ok(Some(snapshot(graph, rule, Target::Edge(id), &[a, b])?));
    }
    // All four spiders of the pattern have three legs, which also bounds the search.
    let three = |v: NodeId| graph.ports(v).is_ok_and(|p| p.len() == 3);
    if !three(a) || !three(b) {
        return Ok(None);
    }
    let (z, x) = if na.kind == NodeKind::ZSpider {
        (a, b)
    } else {
        (b, a)
    };
    for other_x in neighbors(graph, z)? {
        if other_x == x {
            continue;
        }
        let nx = graph.node(other_x)?;
        if nx.kind != NodeKind::XSpider || !zero(nx) || nx.site != na.site || !three(other_x) {
            continue;
        }
        let common = neighbors(graph, x)?
            .intersection(&neighbors(graph, other_x)?)
            .copied()
            .collect::<Vec<_>>();
        for other_z in common {
            if other_z == z {
                continue;
            }
            let nz = graph.node(other_z)?;
            if nz.kind != NodeKind::ZSpider || !zero(nz) || nz.site != na.site {
                continue;
            }
            let mut zs = [z, other_z];
            zs.sort();
            let mut xs = [x, other_x];
            xs.sort();
            let nodes = [zs[0], zs[1], xs[0], xs[1]];
            if !three(other_z) {
                continue;
            }
            let internal: Vec<_> = incident(graph, &nodes)?
                .into_iter()
                .filter(|(_, e)| e.endpoints.iter().all(|v| nodes.contains(v)))
                .collect();
            if internal.len() != 4
                || internal.iter().any(|(_, e)| e.kind != EdgeKind::Plain)
                || internal[0].0 != id
            {
                continue;
            }
            // Common-neighbor discovery guarantees the four distinct cross pairs.
            return Ok(Some(snapshot(graph, rule, Target::Edge(id), &nodes)?));
        }
    }
    Ok(None)
}
pub(super) fn apply(graph: &mut Graph, candidate: &RewriteMatch) -> Result<()> {
    let nodes: Vec<_> = candidate.nodes().collect();
    let internal: Vec<_> = incident(graph, &nodes)?
        .into_iter()
        .filter(|(_, e)| e.endpoints.iter().all(|v| nodes.contains(v)))
        .map(|(id, _)| id)
        .collect();
    if candidate.rule == RuleId::Hopf {
        for edge in internal {
            graph.remove_edge(edge)?;
        }
        graph.multiply_scalar(Cyclotomic8::new([1, 0, 0, 0], 1))?;
        return Ok(());
    }
    let mut outer = vec![];
    for &node in &nodes {
        let port = graph
            .ports(node)?
            .into_iter()
            .find(|p| {
                graph
                    .edge(p.edge)
                    .is_ok_and(|e| !nodes.contains(&e.endpoints[1 - p.end]))
            })
            .ok_or(Error::RewriteInvariantViolation)?;
        outer.push((node, port));
    }
    for edge in internal {
        graph.remove_edge(edge)?;
    }
    graph.flip_spider(nodes[0])?;
    graph.flip_spider(nodes[2])?;
    for (node, port) in outer {
        graph.reconnect(
            port,
            if node == nodes[0] || node == nodes[1] {
                nodes[0]
            } else {
                nodes[2]
            },
        )?;
    }
    graph.remove_node(nodes[1])?;
    graph.remove_node(nodes[3])?;
    graph.add_edge(nodes[0], nodes[2], EdgeKind::Plain)?;
    graph.multiply_scalar(Cyclotomic8::inv_sqrt_two())?;
    Ok(())
}
