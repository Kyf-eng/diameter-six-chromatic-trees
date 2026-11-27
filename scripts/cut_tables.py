"""Cut profiles, their moments, and the centred product for a prescribed tree.

A monomial records the component orders as a sorted tuple. In the rooted
product the component containing the root is implicit until complete_root.
"""

from collections import Counter
from functools import cache
from math import comb


def rooted_profile(children, max_cuts=None):
    """Return integer partition counts, optionally keeping only cuts up to a given size."""
    if max_cuts is not None and max_cuts < 0:
        raise ValueError('max_cuts must be nonnegative')

    def visit(vertex):
        # Keep the root component separate until the parent edge is decided.
        states = {(1, ()): 1}
        for child in children[vertex]:
            child_states = visit(child)
            combined = Counter()
            for (size, closed), count in states.items():
                for (other_size, other_closed), other_count in child_states.items():
                    used_cuts = len(closed) + len(other_closed)
                    if max_cuts is not None and used_cuts > max_cuts:
                        continue
                    rest = closed + other_closed
                    ways = count * other_count
                    combined[size + other_size, tuple(sorted(rest))] += ways
                    if max_cuts is None or used_cuts < max_cuts:
                        combined[size, tuple(sorted(rest + (other_size,)))] += ways
            states = combined
        return states

    profile = Counter()
    for (size, closed), count in visit(0).items():
        profile[tuple(sorted(closed + (size,)))] += count
    return profile


def masks_profile(children):
    """Literal retained-edge enumeration, independent of the rooted recurrence."""
    edges = [(v, w) for v, row in enumerate(children) for w in row]
    n = len(children)
    counts = Counter()
    for mask in range(1 << len(edges)):
        representative = list(range(n))

        def root(v):
            while v != representative[v]:
                v = representative[v]
            return v

        for i, (v, w) in enumerate(edges):
            if mask & (1 << i):
                representative[root(v)] = root(w)
        counts[tuple(sorted(Counter(root(v) for v in range(n)).values()))] += 1
    return counts


def steiner_layer(counts, j):
    """Count j-subsets by the number of edges in their minimal spanning subtree.

    A subset with hull size h is contained in one component for exactly
    C(n-1-h, e-h) of the retained-edge sets of size e.
    """
    n = max(max(parts) for parts in counts)
    values = []
    for e in range(n):
        containing = sum(c * sum(comb(q, j) for q in p)
                         for p, c in counts.items() if len(p) == n-e)
        values.append(containing - sum(m*comb(n-1-h, e-h) for h, m in enumerate(values)))
    return values


def distance_profile(profile, n):
    """Invert the same-component pair counts to obtain multiplicities by distance."""
    totals = Counter()
    for parts, c in profile.items():
        totals[len(parts) - 1] += c * sum(comb(q, 2) for q in parts)
    distances = {}
    for j in range(n - 2, -1, -1):
        value = totals[j] - sum(comb(i, j) * c for i, c in distances.items())
        if value:
            distances[j] = value
    return {n - 1 - j: c for j, c in distances.items()}


def multiply(left, right):
    product = Counter()
    for p, c in left.items():
        for q, d in right.items():
            product[tuple(sorted(p + q))] += c * d
    return product


def complete_root(size, outside):
    result = Counter()
    for p, count in outside.items():
        root_size = size - sum(p)
        assert root_size >= 1
        result[tuple(sorted((*p, root_size)))] += count
    return result


def direct_leaves(count):
    return Counter({(1,) * j: comb(count, j) for j in range(count + 1)})


@cache
def star_at_parent(size):
    keep = direct_leaves(size - 1)
    return keep + complete_root(size, keep)


def attached_stars(site):
    leaves, pool = site
    result = direct_leaves(leaves)
    for size in pool:
        result = multiply(result, star_at_parent(size))
    return result


def centre_product(spec):
    (r, central), *wings = spec
    result = attached_stars((r, central))
    for leaves, pool in wings:
        size = 1 + leaves + sum(pool)
        keep = attached_stars((leaves, pool))
        result = multiply(result, keep + complete_root(size, keep))
    return result
