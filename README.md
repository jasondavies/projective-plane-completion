# Completing rectangle-free arrays to projective planes

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean theorem index](LEAN.md)

Let N = q² + q + 1. For q ≥ 2 and 1 ≤ m ≤ N, we prove

$$z(m,N) \le qm+\max\{m,q^2+1\}.$$

This answers [Question 3.13 of Damásdi, Héger and Szőnyi](https://real.mtak.hu/13977/1/DHSzFIN.pdf#page=15).
Above qm + q² + 1 marks the array completes uniquely to a plane of order q.
For 2 ≤ m < q² we characterise equality at that threshold by replacing
the lines of a subplane with a single row. The first example gives
[z(15,21) = 77](figures/subplane.pdf).

The second half treats simultaneous deletions of points and lines, with
additional missing incidences. Theorem 5 proves unique completion under
9(max{b,c}² + t) ≤ q. Corollary 6 describes the exact extremal problem
through the incidences of the omitted points and lines.

## Reproducing the results

This repository is self-contained apart from the standard tools and
packages below. All paths are relative to its root.

| Command | Result |
| --- | --- |
| `make paper` | Typeset the supplied LaTeX sources twice with pdfLaTeX. The output is in `build/`. |
| `make figures` | Regenerate the vector figures from incidence data using Python and pdfLaTeX with TikZ. |
| `make audit kernel` | Build the Lean library, check the axiom lists and replay its modules through the kernel. |
| `make examples` | Run the finite checks with Python 3.10 or later and its standard library. |
| `make algebra` | Check the algebra independently with SymPy. |
| `make verify` | Run the typesetting, Lean, example and algebra checks with the supplied figures. |

See [the Lean guide](LEAN.md#building-and-checking) for the initial cache
download. The [toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json)
pin the compiler and libraries. To run the algebra checks in a virtual
environment, use

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
make algebra PYTHON=.venv/bin/python
```

For the combined check use `make verify PYTHON=.venv/bin/python`.
