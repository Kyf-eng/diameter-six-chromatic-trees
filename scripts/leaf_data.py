"""Recover joint leaf-adjacency counts and enumerate available cluster submultisets."""

from collections import Counter
from functools import cache
from math import comb


def multiply(left, right, limit=None):
    """Convolve univariate coefficient lists, retaining degrees through limit."""
    size = len(left) + len(right) - 1
    size = min(size, limit + 1) if limit is not None else size
    result = [0] * size
    for i, a in enumerate(left[:size]):
        for j, b in enumerate(right[:size - i]):
            result[i + j] += a * b
    return result


@cache
def leaf_probe(parts, n, leaves):
    """Coefficient of t^leaves in the two-colour substitution, encoded at a large base."""
    y = 1 << (n + 2)
    u = y ** n
    if not parts:
        return (1,)
    i = parts[-1]
    rest = leaf_probe(parts[:-1], n, leaves)
    power = [comb(i - 1, j) * (y - 1) ** (i - 1 - j) * (1 - y * u) ** j
             for j in range(min(i - 1, leaves) + 1)]
    term = multiply(power, [(-1) ** i, -(-1) ** i], leaves)
    term[0] += y * (1 - y) ** (i - 1)
    return tuple(multiply(rest, term, leaves))


def leaf_adjacencies(profile):
    """Pairs (degree, original-leaf neighbours) for all nonleaves, solely from profile."""
    n = max(max(parts) for parts in profile)
    leaves = profile[1, n - 1]
    encoded = sum(count * leaf_probe(parts, n, leaves)[leaves] for parts, count in profile.items())
    base = 1 << (n + 2)
    assert encoded % base == 0
    encoded //= base
    coefficients = []
    while encoded:
        digit = encoded % base
        if digit > base // 2:
            digit -= base
        coefficients.append(digit)
        encoded = (encoded - digit) // base
    assert coefficients[0] == 1
    result = Counter()
    for power in range(1, len(coefficients)):
        count = -coefficients[power]
        if not count:
            continue
        assert count > 0
        ell, degree_minus_one = divmod(power, n)
        assert 1 <= degree_minus_one < n and 0 <= ell <= degree_minus_one + 1
        result[degree_minus_one + 1, ell] = count
        for _ in range(count):
            for j in range(power, len(coefficients)):
                coefficients[j] += coefficients[j - power]
    assert all(v == 0 for v in coefficients[1:])
    assert result.total() + leaves == n
    return result


def hub_data(counts):
    """Recover the simultaneous contraction of the star of all hub vertices."""
    n = max(max(p) for p in counts)
    rows = leaf_adjacencies(counts)
    clusters = Counter()
    hubs = Counter()
    for (degree, leaves), multiplicity in rows.items():
        core_degree = degree - leaves
        if core_degree == 1:
            clusters[1 + leaves] += multiplicity
        else:
            hubs[core_degree, leaves] += multiplicity
    direct = sum(leaves * count for (_, leaves), count in hubs.items())
    pool = tuple(sorted(clusters.elements()))
    num_hubs = hubs.total()
    assert num_hubs + direct + sum(pool) == n
    return num_hubs, direct, pool, hubs


def subpools(pool, max_mass):
    groups = sorted(Counter(pool).items())

    def generate(i, remaining, partial):
        if i == len(groups):
            yield partial
            return
        q, copies = groups[i]
        for c in range(min(copies, remaining // q) + 1):
            yield from generate(i + 1, remaining - q * c, partial + (q,) * c)

    return generate(0, max_mass, ())
