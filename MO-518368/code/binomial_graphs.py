"""Construct the two binomials and solve their projection. Standard library only."""

import argparse
import json
from math import gcd


def square_primes(n):
    """Return every prime p such that p**2 divides n, by trial division."""
    if n < 1:
        raise ValueError("the modulus must be positive")
    d, rest = 2, n
    primes = []
    while d * d <= rest:
        if rest % (d * d) == 0:
            primes.append(d)
        while rest % d == 0:
            rest //= d
        d += 1 if d == 2 else 2
    return primes


def system(n, p):
    """Return a JSON-serializable binomial system for a valid prime p.

    Each term is [coefficient, exponent of u, exponent of v, exponent of w].
    The left and right terms of each equation must be equal modulo n.
    """
    if p not in square_primes(n):
        raise ValueError("p must be prime and p**2 must divide n")
    b = n // (p * p)
    return {
        "N": n,
        "p": p,
        "equations": [
            [[1, 1, 1, 1], [p, 0, 0, 0]],
            [[b, 3, 2, 0], [-b, 2, 3, 0]],
        ],
        "triangle_uvw": [[1, n - 1, n - p], [n - 1, p, n - 1], [p, 1, 1]],
    }


def witness(n, p, u, v):
    """For the validated system return one w, or None when u and v are nonadjacent."""
    a = u * v
    if a * a * (u + v) % (p * p):
        return None
    d = gcd(a, n)
    if p % d:
        return None
    # d divides p < n. The reduced congruence has an invertible coefficient.
    m = n // d
    return (p // d) * pow(a // d, -1, m) % m


def colour(x, p):
    """Three-colouring for the construction, including isolated vertices."""
    r = x % (p * p)
    if r % p == 0:
        return 2
    return int(2 * r > p * p)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("N", type=int)
    parser.add_argument("--p", type=int, help="choose a specific prime with p^2 dividing N")
    parser.add_argument("--edges", action="store_true", help="include one witness per edge (quadratic)")
    args = parser.parse_args()
    n = args.N
    if n < 1:
        parser.error("N must be positive")
    primes = square_primes(n)
    if args.p is not None and args.p not in primes:
        parser.error("p must be prime and p**2 must divide N")
    if not primes:
        result = {"N": n, "squarefree": True, "non_bipartite_possible": False}
    else:
        p = primes[0] if args.p is None else args.p
        result = system(n, p)
        if args.edges:
            result["edges_uvw"] = [
                [u, v, w] for u in range(n) for v in range(u + 1, n)
                if (w := witness(n, p, u, v)) is not None
            ]
            result["colours"] = [colour(x, p) for x in range(n)]
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
