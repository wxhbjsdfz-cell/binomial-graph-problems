"""Verify one certificate by evaluating both binomials on all N^3 assignments."""

import argparse
import json
from itertools import product
from math import isqrt


def require(value, message):
    if not value:
        raise ValueError(message)


def term(t, u, v, w, n):
    c, i, j, k = t
    return (c * pow(u, i, n) * pow(v, j, n) * pow(w, k, n)) % n


def verify(data):
    n, p, eq = data["N"], data["p"], data["equations"]
    require(type(n) is int and type(p) is int and n > 0 and p >= 2, "invalid parameters")
    require(all(p % d for d in range(2, isqrt(p) + 1)), "p is composite")
    require(n % (p * p) == 0, "p^2 does not divide N")
    b = n // (p * p)
    require(eq == [[[1, 1, 1, 1], [p, 0, 0, 0]], [[b, 3, 2, 0], [-b, 2, 3, 0]]],
            "unexpected coefficients or exponents")

    def holds(u, v, w):
        return all(term(l, u, v, w, n) == term(r, u, v, w, n) for l, r in eq)

    edges = {(u, v) for u, v, w in product(range(n), repeat=3) if holds(u, v, w)}
    require(all(u != v for u, v in edges), "found a loop")
    require(all((v, u) in edges for u, v in edges), "relation is not symmetric")
    tri = data["triangle_uvw"]
    require([(u, v) for u, v, _ in tri] == [(1, n - 1), (n - 1, p), (p, 1)],
            "wrong triangle")
    require(all(0 <= w < n and holds(u, v, w) for u, v, w in tri), "wrong triangle witness")
    if "edges_uvw" in data:
        listed = data["edges_uvw"]
        require([(u, v) for u, v, _ in listed] == sorted((u, v) for u, v in edges if u < v),
                "edge list differs from the projection")
        require(all(0 <= w < n and holds(u, v, w) for u, v, w in listed), "bad witness")
    if "colours" in data:
        c = data["colours"]
        require(len(c) == n and set(c) == {0, 1, 2}, "bad palette")
        require(all(c[u] != c[v] for u, v in edges), "monochromatic edge")
    return edges


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=argparse.FileType("r", encoding="utf-8"))
    data = json.load(parser.parse_args().certificate)
    edges = verify(data)
    print(f"OK   N={data['N']}   p={data['p']}   assignments={data['N']**3}"
          f"   undirected edges={len(edges)//2}   loopless, symmetric, triangle verified")
