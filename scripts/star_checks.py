"""Compare complete highest star layers from edge subsets and the symbolic wing formula."""

from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, prod

from cut_tables import masks_profile, steiner_layer
from tree_shapes import tree_from_parameters


def plus(left, right, scale=1):
    result = Counter(left)
    for key, value in right.items():
        result[key] += scale * value
        if not result[key]:
            del result[key]
    return result


def product(left, right):
    result = Counter()
    for p, a in left.items():
        for q, b in right.items():
            result[tuple(sorted(p + q))] += a * b
    return Counter({p: c for p, c in result.items() if c})


ONE = {(): 1}


@cache
def image(parts):
    """Power-sum cut monomial in unsigned star coordinates; components include ones."""
    if not parts:
        return ONE
    m = parts[-1]
    column = {tuple(sorted((1,) * j + (m - j,))): (-1)**j * comb(m - 1, j) for j in range(m)}
    return product(image(parts[:-1]), column)


def star_coordinates(cuts):
    result = Counter()
    for parts, count in cuts.items():
        for term, coefficient in image(parts).items():
            result[term] += count * coefficient
    return Counter({p: c for p, c in result.items() if c})


@cache
def star_ratio(m):
    # Z_m / Z_2 in coordinates z (index 0) and r_q (index q).
    result = ONE
    for q in range(2, m):
        result = product(result, {(0,): 1, (q,): 1})
    return result


def bare_block(k):
    """Coefficient of the grading variable for a centre joined to k bare roots."""
    result = {}
    for h in range(k):
        term = product({(0,) * h: 1}, star_ratio(k + 1 - h))
        result = plus(result, term, (-1) ** h * comb(k, h))
    return result


def top_from_cuts(cuts):
    """Keep the entire highest layer in the original star variables."""
    stars = star_coordinates(cuts)
    degrees = {parts: sum(q >= 2 for q in parts) for parts in stars}
    degree = max(degrees.values())
    return degree, {parts: c for parts, c in stars.items() if degrees[parts] == degree}


def substitute_slots(layer):
    """Index 0 denotes u, and index q >= 2 denotes rho_q."""
    result = {}
    for parts, coefficient in layer.items():
        term = ONE
        for q in parts:
            term = product(term, {(0,): 1} if q == 1 else star_ratio(q))
        result = plus(result, term, coefficient)
    return result


def top_from_pools(centre, wings):
    """Sum over actual indexed roots and keep repeated terminals in each wing."""
    wing_factors = [Counter((q,) for q in (0, *wing)) for wing in wings]
    classified = {}
    for k in range(1, len(wings) + 1):
        for joined in combinations(range(len(wings)), k):
            term = bare_block(k)
            for i, factor in enumerate(wing_factors):
                if i not in joined:
                    term = product(term, factor)
            classified = plus(classified, term)
    for pool in (centre, *wings):
        for q in pool:
            classified = product(classified, star_ratio(q))
    return classified


def main():
    # Reference values at u = 2 and rho_q = 2q - 1, and the extremal mark count.
    cases = [
        ((), ((2, 2), (3, 3)), (525, 8)),
        ((), ((2, 3), (2, 3)), (525, 9)),
        ((2,), ((2,), (2,), (2,)), (107, 1)),
    ]
    raw_layers = []
    for centre, wings, expected in cases:
        tree = tree_from_parameters([(0, centre), *((0, wing) for wing in wings)])
        cuts = masks_profile(tree)
        assert sum(cuts.values()) == 2 ** (len(tree) - 1)
        degree, raw = top_from_cuts(cuts)
        raw_layers.append(raw)
        top = substitute_slots(raw)
        assert degree == 1 + len(centre) + sum(map(len, wings))
        assert top == top_from_pools(centre, wings)
        value = sum(c * prod(2 if q == 0 else 2 * q - 1 for q in term)
                    for term, c in top.items())
        b = len(wings)
        marks = steiner_layer(cuts, b)[3 * b]
        assert (value, marks) == expected
        print(f"n={len(tree)} b={b} masks={sum(cuts.values())} "
              f"degree={degree} evaluated_coefficient={value} M({b},{3 * b})={marks}")
    assert raw_layers[0] == raw_layers[1]
    print("All three symbolic identities hold. The two 13-vertex trees have identical raw top layers.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    main()
