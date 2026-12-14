# MO 518368 · Binomial projections

[Original question](https://mathoverflow.net/q/518368) · [Earlier answer by siddsg7](https://gist.github.com/siddsg7/5326ad229bf0998fd53022db99105dbc) · [中文论文](output/pdf/binomial-graphs-zh.pdf) · [English paper](output/pdf/binomial-graphs.pdf)

For $N=bp^2$ with $p$ prime, impose $uvw=p$ and $bu^3v^2=-bu^2v^3$ modulo $N$. These define a symmetric loopless relation with the triangle $1,-1,p$. All residues are vertices, including zero. At $N=4$ the edge set is exactly the three pairs among $1,2,3$.

From this directory, generate a certificate and verify it by direct substitution.

```sh
python3 code/binomial_graphs.py 36 --p 3 --edges > certificate.json
python3 code/verify.py certificate.json
python3 tests/test_graphs.py
```

The generator uses trial division. A squarefree input returns the obstruction instead of a witness. A term in JSON is a coefficient followed by the powers of u, v and w. Each equation is a pair of terms. For a nonsquarefree input, the optional edge list uses quadratic time. The independent verifier checks all $N^3$ triples, so use small inputs.

The tests exhaust 42 prime choices over moduli through 100, with 12,556,865 assignments in the construction grid. They also enumerate all direct systems without auxiliary variables for moduli 1 through 6 by closing the finite collection of symmetric term equalities under intersection. Power functions are retained until a map repeats. These finite tests supplement the proofs.

[Lean source](formal/BinomialGraphs.lean) proves the equivalence for all positive moduli and all finite systems. The argument ruling out zero auxiliary variables is Proposition 4 of the paper. See the [build guide](../README.md).
