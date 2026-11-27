"""Reconstruct diameter-six trees from a full cut table or from signed power sums.

The input is a JSON array of [partition, coefficient] rows, optionally wrapped
in an object with fields 'n' and 'counts'. Omitted partitions have count zero.
Use --check to compare the full census and controls with the published data.
"""

import argparse
import json
import sys
from collections import Counter
from math import comb
from pathlib import Path

from cut_tables import centre_product, complete_root, distance_profile, rooted_profile
from leaf_data import hub_data, subpools
from tree_shapes import (
    decode_site_parameters, diameter_six_codes, from_geometry, join_halves,
    normalized, tree_from_code, tree_from_parameters,
)


def folded(n, size):
    return min(n - size, size)


def lookup(n, table, size):
    return table.get(tuple(sorted((n - size, size))), 0)


def remaining_wing_orders(n, counts, pool):
    sizes = Counter({p[0]: c for p, c in counts.items() if len(p) == 2})
    sizes[1] -= lookup(n, counts, 1)
    sizes.subtract(folded(n, q) for q in pool)
    if any(c < 0 for c in sizes.values()):
        raise ValueError('Pooled star orders conflict with one-cut coefficients')
    return +sizes


def possibilities(n, counts):
    h, _, pool, hub_labels = hub_data(counts)
    b = h - 1
    target = remaining_wing_orders(n, counts, pool)
    if b < 2 or target.total() != b:
        return
    candidates = set()
    for centre, count in sorted(hub_labels.items()):
        if not count or centre[0] < b:
            continue
        for_wings = hub_labels.copy()
        for_wings[centre] -= 1
        rows = sorted(for_wings.elements(), key=lambda pair: (-pair[0], pair[1]))

        def assign(i, left, orders, wings):
            if i == b:
                if len(left) == centre[0] - b:
                    candidates.add(normalized(((centre[1], left), *wings)))
                return
            degree, s = rows[i]
            min_allowed = wings[-1][1] if i and rows[i] == rows[i - 1] else ()
            available = Counter(left)
            for a in list(orders):
                if not orders[a]:
                    continue
                for m in sorted({a, n - a}):
                    mass = m - 1 - s
                    if mass < 2 * (degree - 1) or mass > sum(left):
                        continue
                    for chosen in subpools(left, mass):
                        if len(chosen) != degree - 1 or sum(chosen) != mass or chosen < min_allowed:
                            continue
                        rest = tuple(sorted((available - Counter(chosen)).elements()))
                        orders[a] -= 1
                        assign(i + 1, rest, orders, wings + ((s, chosen),))
                        orders[a] += 1

        assign(0, pool, target.copy(), ())
    yield from sorted(candidates)


def recognize(counts):
    n, = [p[0] for p, c in counts.items() if len(p) == 1 and c == 1]
    if n < 7 or max(d for d, c in distance_profile(counts, n).items() if c) != 6:
        return [], 0
    legal = list(possibilities(n, counts))
    survivors = []
    for spec in legal:
        if complete_root(n, centre_product(spec)) == counts:
            survivors.append(spec)
    return survivors, len(legal)


def read_counts(payload, signed=False):
    rows = payload['counts'] if isinstance(payload, dict) else payload
    result = Counter()
    orders = set()
    for parts, value in rows:
        if type(value) is not int or not parts or any(type(k) is not int or k <= 0 for k in parts):
            raise ValueError('Expected a partition into positive integers and an integer coefficient')
        key = tuple(sorted(parts))
        if signed and (sum(key) - len(key)) % 2:
            value = -value
        if value < 0:
            raise ValueError('The coefficient sign is inconsistent with the selected tree basis')
        if key in result:
            raise ValueError('Duplicate partition in the input')
        result[key] = value
        orders.add(sum(key))
    if len(orders) != 1:
        raise ValueError('Partitions must have one common order')
    n, = orders
    if isinstance(payload, dict) and payload.get('n', n) != n:
        raise ValueError('Degree mismatch')
    totals = Counter()
    for p, c in result.items():
        totals[len(p) - 1] += c
    if any(totals[k] != comb(n - 1, k) for k in range(n)):
        raise ValueError('At least one cut layer has an incorrect total')
    return +result


def coefficient_rows(counts, signed):
    return [[p, -c if signed and (sum(p) - len(p)) % 2 else c] for p, c in sorted(counts.items())]


def witness_pair():
    short = (0, (2,))
    return [normalized(((0, ()), short, short, left, right)) for left, right in (
        ((0, (2, 4, 5)), (0, (3, 3, 6))), ((0, (3, 3, 5)), (0, (2, 4, 6))))]


def evidence():
    census = []
    for n in range(7, 16):
        total = 0
        histogram = Counter()
        for code in diameter_six_codes(n):
            tree = tree_from_code(code)
            actual = from_geometry(tree)
            assert actual == decode_site_parameters(code)
            cut_table = rooted_profile(tree)
            decoded = read_counts(coefficient_rows(cut_table, signed=True), signed=True)
            assert decoded == cut_table
            answers, candidates = recognize(decoded)
            assert answers == [actual]
            histogram[candidates] += 1
            total += 1
        census.append({'n': n, 'diameter_six': total, 'before_full_check': dict(sorted(histogram.items())),
                       'singletons_after_full_check': total})
    pair = []
    for spec in witness_pair():
        counts = rooted_profile(tree_from_parameters(spec))
        n = sum(1 + s + sum(pool) for s, pool in spec)
        legal = list(possibilities(n, counts))
        survivors, k = recognize(counts)
        assert survivors == [spec] and all(w in legal for w in witness_pair())
        pair.append({'n': n, 'parameters': spec, 'folded_wing_orders': sorted(remaining_wing_orders(n, counts, hub_data(counts)[2]).elements()),
                     'nonzero_partitions': len(counts), 'candidates': k, 'all_candidates': legal, 'survivors': survivors})
    short = (0, (2,))
    halves = (((4, (2, 3)), short, short), ((2, (2, 2, 3, 3)), short))
    external = rooted_profile(join_halves(*halves))
    other = read_counts(coefficient_rows(external, signed=True), signed=True)
    distances = distance_profile(other, 32)
    assert max(distances) == 7 and recognize(other) == ([], 0)
    return {'census': census, 'input_basis_in_census': 'signed power sums, converted before reconstruction',
            'two_mixed_trees': pair, 'diameter_seven_control': {'n': 32, 'nonzero_partitions': len(other),
            'distance_distribution': [distances[j] for j in range(1, 8)], 'diameter_six_matches': 0}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group()
    action.add_argument('--counts', help='Read full unsigned cut multiplicities from a file or -')
    action.add_argument('--power-sums', help='Read ordinary signed power-sum coefficients from a file or -')
    action.add_argument('--example', choices=['left', 'right'])
    action.add_argument('--example-power-sums', choices=['left', 'right'])
    action.add_argument('--write', type=Path)
    action.add_argument('--check', type=Path)
    args = parser.parse_args()
    if args.counts or args.power_sums:
        path = args.counts or args.power_sums
        payload = json.load(sys.stdin) if path == '-' else json.loads(Path(path).read_text(encoding='utf-8-sig'))
        matches, candidates = recognize(read_counts(payload, signed=bool(args.power_sums)))
        print(json.dumps({'candidates': candidates, 'matches': matches}, ensure_ascii=False))
    elif args.example or args.example_power_sums:
        spec = witness_pair()[(args.example or args.example_power_sums) == 'right']
        counts = rooted_profile(tree_from_parameters(spec))
        print(json.dumps(coefficient_rows(counts, signed=bool(args.example_power_sums))))
    else:
        result = evidence()
        encoded = json.dumps(result, indent=2) + '\n'
        if args.check:
            if json.loads(args.check.read_text(encoding='utf-8-sig')) != json.loads(encoded):
                raise SystemExit('Candidate certificate differs')
            counts = [row['diameter_six'] for row in result['census']]
            print(f"Orders 7 through 15: {counts}; {sum(counts):,} geometric reconstructions.")
            print("Verified both mixed 32-vertex examples and the diameter-seven control.")
        elif args.write:
            args.write.write_text(encoded, encoding='utf-8')
        else:
            print(encoded, end='')


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    main()
