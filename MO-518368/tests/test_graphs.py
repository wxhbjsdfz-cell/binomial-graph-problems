"""End-to-end and small exhaustive checks. Run with python3 tests/test_graphs.py."""

import json
import math
from itertools import product
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "code"))
from binomial_graphs import colour, square_primes, system, witness
from verify import verify


def naive_primes(n):
    return [x for x in range(2, math.isqrt(n) + 1)
            if n % (x*x) == 0 and all(x % y != 0 for y in range(2, x))]


def power_functions(n):
    """Stop at the first repeated map x -> x^e on Z/nZ."""
    current = (1 % n,) * n
    seen = set()
    while current not in seen:
        seen.add(current)
        yield current
        current = tuple(x * v % n for x, v in enumerate(current))


def direct_graphs(n):
    """Every symmetric loopless graph defined without witnesses, for small n.

    Symmetrize each equation by intersecting it with its transpose. This does
    not change a symmetric final intersection. Represent subsets by bitsets.
    """
    pairs = list(product(range(n), repeat=2))
    powers = list(power_functions(n))
    terms = {tuple(c*f[u]*g[v] % n for u, v in pairs)
             for f, g, c in product(powers, powers, range(n))}
    masks = set()
    for f in terms:
        for g in terms:
            if f < g:
                masks.add(sum(1 << (u*n+v) for u, v in pairs
                              if f[u*n+v] == g[u*n+v] and f[v*n+u] == g[v*n+u]))
    systems = {(1 << (n*n)) - 1}
    for mask in masks:
        systems |= {s & mask for s in systems}
    loops = sum(1 << (x*n+x) for x in range(n))
    for s in systems:
        if not s & loops:
            yield [(u, v) for u, v in pairs if u < v and s & (1 << (u*n+v))]


class Tests(unittest.TestCase):
    def test_examples(self):
        for n in (4, 12):
            data = json.loads((ROOT / "examples" / f"N{n}.json").read_text())
            edges = verify(data)
            if n == 4:
                self.assertEqual(edges, {(u, v) for u, v in product((1, 2, 3), repeat=2) if u != v})
            data["triangle_uvw"][0][2] = 0
            with self.assertRaises(ValueError):
                verify(data)

    def test_all_constructions(self):
        total = assignments = 0
        for n in range(1, 101):
            self.assertEqual(square_primes(n), naive_primes(n))
            for p in naive_primes(n):
                data = system(n, p)
                edges = verify(data)
                for u, v in product(range(n), repeat=2):
                    w = witness(n, p, u, v)
                    self.assertEqual(w is not None, (u, v) in edges, (n, p, u, v))
                    if w is not None:
                        self.assertEqual((u*v*w - p) % n, 0)
                        self.assertNotEqual(colour(u, p), colour(v, p))
                total += 1
                assignments += n**3
        print(f"Checked {total} (N,p) pairs and {assignments:,} assignments.", flush=True)

    def test_squarefree_combination(self):
        for n in (1, 2, 3, 5, 6, 10, 15, 21, 30):
            m = math.factorial(n)
            for x in range(n):
                self.assertEqual(x**3 * pow(x*x, m-1, n) % n, x)
            # The common multiplier in the odd-walk compression, with zeros allowed.
            for a, b, c, d in product(range(min(n, 8)), repeat=4):
                t = (a + 2*b + c*d) % n
                left = a*b*(c*t)*pow(a*b, m-1, n) % n
                right = b*c*(d*t)*pow(b*a, m-1, n) % n
                scale = b*c*t*pow(a*b, m-1, n)
                self.assertEqual((left, right), (a*scale % n, d*scale % n))

    def test_direct(self):
        for n in range(1, 7):
            graphs = list(direct_graphs(n))
            print(f"N={n}: {len(graphs)} direct loopless symmetric relations.", flush=True)
            for edges in graphs:
                self.assertTrue(any(all(c[u] != c[v] for u, v in edges)
                                    for c in product(range(2), repeat=n)), edges)

    def test_reject_invalid_parameters(self):
        for n, p in ((0, 2), (9, 2), (16, 4), (30, 5), (1, 1)):
            with self.assertRaises(ValueError):
                system(n, p)


if __name__ == "__main__":
    unittest.main(verbosity=2)
