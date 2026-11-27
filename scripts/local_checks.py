"""Finite tests of the centre inversion, the matching criteria and the Steiner examples."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import prod

from cut_tables import masks_profile, rooted_profile, steiner_layer
from leaf_data import hub_data
from tree_shapes import diameter_six_codes, from_geometry, tree_from_code, tree_from_parameters


@dataclass(frozen=True)
class Taylor:
    """Coefficients in Q[t]/(t^3)."""

    a: F = F(0)
    b: F = F(0)
    c: F = F(0)

    @staticmethod
    def lift(x):
        return x if isinstance(x, Taylor) else Taylor(F(x))

    def __add__(self, other):
        y = self.lift(other)
        return Taylor(self.a + y.a, self.b + y.b, self.c + y.c)

    __radd__ = __add__

    def __neg__(self):
        return Taylor(-self.a, -self.b, -self.c)

    def __sub__(self, other):
        return self + (-self.lift(other))

    def __rsub__(self, other):
        return self.lift(other) + (-self)

    def __mul__(self, other):
        y = self.lift(other)
        return Taylor(self.a * y.a, self.a * y.b + self.b * y.a,
                      self.a * y.c + self.b * y.b + self.c * y.a)

    __rmul__ = __mul__

    def __pow__(self, n):
        if n == 0:
            return Taylor(F(1))
        if n == 1:
            return self
        if self.a == 0:
            if n < 0:
                raise ZeroDivisionError("nonunit in the truncated series ring")
            return Taylor(c=self.b**2) if n == 2 else Taylor()
        return Taylor(self.a**n, n * self.a**(n-1) * self.b,
                      n * self.a**(n-1) * self.c
                      + F(n * (n-1), 2) * self.a**(n-2) * self.b**2)

    def __truediv__(self, other):
        return self * self.lift(other)**(-1)

    def __rtruediv__(self, other):
        return self.lift(other) * self**(-1)


T = Taylor(b=F(1))


def cut_jet(counts, x, y):
    """Use only the ordinary component orders and their multiplicities."""
    n = max(max(parts) for parts in counts)
    core_size = n - counts[1, n-1]
    d = (1-x) / (1 + T*x - y)
    weight = 1 + (y-1)*d
    activities = (T*d*x, y*d, weight - T*d*x - y*d)
    images = {j: sum(a*(u-weight)**(j-1)
                     for a, u in zip(activities, (x, 1, 0)))
              for j in range(1, n+1)}
    total = sum(count * prod(images[j] for j in parts)
                for parts, count in counts.items())
    return total / (y*d**core_size)


def centre_from_two_coefficients(counts, bare_pools):
    """The bare-wing pools are inputs of this local lemma, supplied by the caller."""
    n = max(max(parts) for parts in counts)
    _, _, all_orders, hubs = hub_data(counts)
    y = 2*(n+1)
    d = max(map(len, bare_pools))
    x = F(y**(d+1)-1, y**d-1)
    observed = cut_jet(counts, x, y)
    gamma = (x + T*x*x - y)/(1-x)
    blue = Taylor(F(1))
    red = Taylor(F(1))
    remaining = Counter(all_orders)
    for pool in bare_pools:
        k = len(pool)
        p = prod(1+T*x**q for q in pool)
        phat = prod(1+T*x**q/y for q in pool)
        blue *= p + T*x*y**k + gamma*y**k*phat
        red *= p + gamma*y**(k-1)*phat
        remaining.subtract(pool)
    red *= prod(1+T*x**q for q in remaining.elements())
    assert blue.a == 0 and red.a > 0
    mass = (observed.b-blue.b)/red.a
    (degree, leaves), = [pair for pair in hubs if pair[1] > 0
                          and x**(1+pair[1])*y**(pair[0]-1) == mass]
    hubs[degree, leaves] -= 1
    first = sum(x**q for q in remaining.elements())
    first += sum(x**(1+a)*y**(k-1) for k, a in hubs.elements() if a > 0)
    value = (red.b - (observed.c-blue.c-blue.b*first)/mass)/red.a
    pool = []
    for q in sorted(remaining, reverse=True):
        m = int(value // x**q)
        assert 0 <= m <= remaining[q]
        pool.extend([q]*m)
        value -= m*x**q
    assert value == 0
    return leaves, tuple(sorted(pool))


def top_layer(c, wing_pools):
    """Exact multivariate monomials, with index 0 representing u."""
    total = Counter()
    for mask in range(1 << len(wing_pools)):
        factors = [(0, c+h) for h in range(mask.bit_count())]
        factors.extend(pool for i, pool in enumerate(wing_pools) if not mask & (1 << i))
        terms = Counter({(): 1})
        for factor in factors:
            following = Counter()
            for monomial, coeff in terms.items():
                for index in factor:
                    following[tuple(sorted(monomial + (index,)))] += coeff
            terms = following
        total.update(terms)
    return tuple(sorted(total.items()))


def search_leafy_top_collisions():
    pools = [p for k in (1, 2) for p in combinations_with_replacement((2, 3, 4), k)]
    totals = []
    for s in (2, 3):
        seen = {}
        for c in (2, 3, 4):
            for wings in combinations_with_replacement(pools, s):
                key = top_layer(c, wings)
                assert key not in seen, (seen.get(key), c, wings)
                seen[key] = (c, wings)
        totals.append(len(seen))
    return totals


def main():
    candidates = search_leafy_top_collisions()
    assert candidates == [135, 495]
    print("Normalized top-layer candidates, two and three bare wings:", candidates)
    for chosen, expected in [(1, F(0)), (2, F(1, 2))]:
        y = 2
        x = F(y**(chosen+1)-1, y**chosen-1)
        gamma = (x-y)/(1-x)
        assert 1 + gamma*y**(2-1) == expected
    sizes = []
    structural_checks = 0
    for n in range(7, 14):
        tested = 0
        for code in diameter_six_codes(n):
            tree = tree_from_code(code)
            centre, *wings = from_geometry(tree)
            bare = [pool for a, pool in wings if a == 0]
            cuts = rooted_profile(tree)
            leaves = cuts[1, n-1]
            covered = any(len(shape) == n-leaves and 1 not in shape for shape in cuts)
            assert covered == (centre[0] > 0 and not bare)
            matching = max(shape.count(2) for shape in cuts if max(shape) <= 2)
            positive_vertices = sum(len(pool) + int(a > 0) for a, pool in [centre, *wings])
            bare_edge = centre[0] == 0 and bool(bare)
            assert matching == positive_vertices + int(bare_edge)
            structural_checks += 1
            if centre[0] and bare:
                assert centre_from_two_coefficients(cuts, bare) == centre
                tested += 1
        sizes.append(tested)
    assert sizes == [0, 1, 3, 10, 26, 63, 139]
    assert structural_checks == 652
    print("Two-coefficient centre inversion, orders 7..13:", sizes, "total", sum(sizes))
    print("Ordinary edge-cover and matching readouts:", structural_checks, "trees")

    spec = ((1, (2,)), (0, (2,)), (0, (2, 3)), (1, (2,)))
    tree = tree_from_parameters(spec)
    counts = masks_profile(tree)
    assert len(tree) == 17 and sum(counts.values()) == 65536
    assert counts == rooted_profile(tree)
    assert centre_from_two_coefficients(counts, [(2,), (2, 3)]) == spec[0]
    print("Mixed centre example:", len(tree), "vertices,", sum(counts.values()), "edge masks")

    diameter_pairs = []
    for left, right in [((2, 2), (3, 3)), ((2, 3), (2, 3))]:
        tree = tree_from_parameters(((0, ()), (0, left), (0, right)))
        counts = masks_profile(tree)
        assert len(tree) == 13 and sum(counts.values()) == 4096
        assert counts == rooted_profile(tree)
        diameter_pairs.append(steiner_layer(counts, 2)[6])
    assert diameter_pairs == [8, 9]
    print("13-vertex extreme layer, 4096 edge masks per tree:", diameter_pairs)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    main()
