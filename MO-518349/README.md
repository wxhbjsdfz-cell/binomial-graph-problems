# MO 518349 · Product powers

[Original question](https://mathoverflow.net/q/518349) · [Earlier answer by siddsg7](https://gist.github.com/siddsg7/a71920d7ae9b024edef0acd4f9273635) · [中文论文](output/pdf/product-powers-zh.pdf) · [English paper](output/pdf/product-powers.pdf)

Eliminating the unique witness gives $(uv)^{DD_2}=-A$ modulo $N$. Every loopless instance has a Boolean colouring. The program returns either a loop with a witness or a table indexed by residues modulo a loopless prime-power factor.

```sh
python3 code/product_powers.py 72 1 1 54 > certificate.json
python3 code/verify.py certificate.json
python3 code/verify.py examples/loop.json
python3 tests/test_product.py
```

Arguments are N, D, D2 and A. The verifier uses the original equations. In the colouring case it examines all unordered pairs with repetition. The grid of 16,470 instances gives 4,836 loops and 11,634 colourings.

[Lean source](formal/ProductPowers.lean) proves that looplessness implies two-colourability. The explicit lookup algorithm is proved separately in Section 3. See the [build guide](../README.md).
