"""Check a returned colouring or loop directly in the original equations."""

import argparse
import json


def check(data):
    n, d, e, a = (data[key] for key in ("N", "D", "D2", "A"))
    if min(n, d, e, a) < 1:
        raise ValueError("invalid parameters")
    if "loop" in data:
        x, w = data["loop"], data["w"]
        if not (0 <= x < n and 0 <= w < n and pow(x*x, d, n) == w and (pow(w, e, n)+a) % n == 0):
            raise ValueError("invalid loop")
        return "loop"
    q, colours = data["factor"], data["colours"]
    if q <= 1 or n % q or len(colours) != q or not set(colours) <= {0, 1}:
        raise ValueError("invalid colouring format")
    for u in range(n):
        for v in range(u, n):
            w = pow(u*v, d, n)
            if (pow(w, e, n)+a) % n == 0 and colours[u % q] == colours[v % q]:
                raise ValueError(f"monochromatic edge or loop at {(u, v)}")
    return "colouring"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=argparse.FileType("r", encoding="utf-8"))
    print("Verified", check(json.load(parser.parse_args().certificate)))
