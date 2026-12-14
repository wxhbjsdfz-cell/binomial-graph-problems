import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "code"))
from product_powers import solve
from verify import check


class Tests(unittest.TestCase):
    def test_grid(self):
        counts = {"loop": 0, "colouring": 0}
        for n in range(1, 61):
            for d in range(1, 4):
                for e in range(1, 4):
                    for a in range(1, n+1):
                        result = solve(n, d, e, a)
                        kind = check(result)
                        loop = any((pow(pow(x*x, d, n), e, n) + a) % n == 0 for x in range(n))
                        self.assertEqual(kind == "loop", loop, (n, d, e, a))
                        counts[kind] += 1
        print(counts, flush=True)

    def test_certificates(self):
        for kind in ("loop", "colouring"):
            data = json.loads((ROOT / "examples" / f"{kind}.json").read_text())
            self.assertEqual(check(data), kind)
            if kind == "loop":
                data["w"] += 1
            else:
                data["colours"] = [0] * data["factor"]
            with self.assertRaises(ValueError):
                check(data)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            solve(0, 1, 1, 1)


if __name__ == "__main__":
    unittest.main(verbosity=2)
