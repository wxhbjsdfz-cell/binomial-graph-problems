"""Construct a loop or a two-colouring for MathOverflow 518349, without listing edges."""

import argparse
import json
from math import gcd


def factors(n):
    """Pairwise coprime maximal prime powers, by trial division."""
    d = 2
    while d * d <= n:
        q = 1
        while n % d == 0:
            n //= d
            q *= d
        if q > 1:
            yield q
        d += 1 if d == 2 else 2
    if n > 1:
        yield n


def colour(x, k, q, c):
    """Precondition: q is a prime power and no x satisfies x^(2k) = c mod q."""
    y = pow(x, k, q)
    g = gcd(y, q)
    if c % g:
        return 0  # g does not divide c, so no neighbour exists
    h = gcd(c, q) // g
    own = (g, y % (q // h))
    partner = (h, (c // g) * pow(y // g, -1, q // g) % (q // g))
    if own == partner:
        raise ValueError("the selected factor contains a loop")
    return int(own > partner)


def solve(n, d, d2, a):
    if min(n, d, d2, a) < 1:
        raise ValueError("N, D, D2 and A must be positive integers")
    k = d*d2
    args = {"N": n, "D": d, "D2": d2, "A": a}
    # Join local loops by CRT until a loopless factor supplies a colouring.
    root, modulus = 0, 1
    for q in factors(n):
        c = -a % q
        r = next((x for x in range(q) if pow(x, 2*k, q) == c), None)
        if r is None:
            return {**args, "factor": q, "colours": [colour(x, k, q, c) for x in range(q)]}
        correction = (r-root) * pow(modulus, -1, q) % q
        root += modulus * correction
        modulus *= q
    return {**args, "loop": root, "w": pow(root*root, d, n)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("N", "D", "D2", "A"):
        parser.add_argument(key, type=int)
    params = parser.parse_args()
    print(json.dumps(solve(params.N, params.D, params.D2, params.A), indent=2))
