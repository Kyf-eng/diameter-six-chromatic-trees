"""Geometric codes and adjacency representations of the trees in the census.

A site consists of its number of direct leaves and the multiset of its terminal
star orders. The centre is the first site, followed by its unordered deep wings.
"""

from collections import Counter
from functools import lru_cache
from itertools import chain, combinations_with_replacement, product


@lru_cache(maxsize=None)
def partitions(total, minimum=1):
    if total == 0:
        return ((),)
    return tuple(
        (first,) + rest
        for first in range(minimum, total + 1)
        for rest in partitions(total - first, first)
    )


def diameter_six_codes(n):
    """Unlabelled trees encoded by the unordered branches at their unique centre."""
    for orders in partitions(n - 1):
        if sum(order >= 3 for order in orders) < 2:
            continue
        choices = [
            combinations_with_replacement(partitions(order - 1), copies)
            for order, copies in Counter(orders).items()
        ]
        for groups in product(*choices):
            code = tuple(chain.from_iterable(groups))
            if sum(bool(branch) and branch[-1] >= 2 for branch in code) >= 2:
                yield code


def tree_from_code(code):
    children = [[]]

    def add(parent):
        vertex = len(children)
        children.append([])
        children[parent].append(vertex)
        return vertex

    for parts in code:
        branch = add(0)
        for order in parts:
            child = add(branch)
            for _ in range(order - 1):
                add(child)
    return children


def tree_from_parameters(spec):
    (r, central_clusters), *wings = spec
    return tree_from_code(((),) * r
                          + tuple((1,) * (q - 1) for q in central_clusters)
                          + tuple((1,) * s + clusters for s, clusters in wings))


def join_halves(left_spec, right_spec):
    """Join the two roots by one edge, keeping a parent-to-children encoding."""
    left = tree_from_parameters(left_spec)
    right = tree_from_parameters(right_spec)
    offset = len(left)
    children = [row.copy() for row in left] + [[v + offset for v in row] for row in right]
    children[0].append(offset)
    return children


def adjacency(children):
    graph = [[] for _ in children]
    for parent, neighbors in enumerate(children):
        for child in neighbors:
            graph[parent].append(child)
            graph[child].append(parent)
    return graph


def centres(graph):
    degree = list(map(len, graph))
    remaining = len(graph)
    layer = [v for v, d in enumerate(degree) if d <= 1]
    while remaining > 2:
        remaining -= len(layer)
        following = []
        for v in layer:
            for w in graph[v]:
                degree[w] -= 1
                if degree[w] == 1:
                    following.append(w)
        layer = following
    return layer


def normalized(spec):
    return (spec[0], *sorted(spec[1:]))


def from_geometry(tree):
    graph = adjacency(tree)
    centre, = centres(graph)
    leaves = 0
    central = []
    wings = []
    for v in graph[centre]:
        if len(graph[v]) == 1:
            leaves += 1
            continue
        children = [u for u in graph[v] if u != centre]
        pool = tuple(sorted(len(graph[u]) for u in children if len(graph[u]) > 1))
        if pool:
            wings.append((len(children) - len(pool), pool))
        else:
            central.append(len(graph[v]))
    return ((leaves, tuple(sorted(central))), *sorted(wings))


def decode_site_parameters(code):
    r = sum(not branch for branch in code)
    central, wings = [], []
    for branch in code:
        if not branch:
            continue
        stars = tuple(q for q in branch if q >= 2)
        if stars:
            wings.append((branch.count(1), stars))
        else:
            central.append(1 + len(branch))
    return ((r, tuple(sorted(central))), *sorted(wings))
