# A superpolynomial range for the Erdős–Sauer decomposition problem

**Javi Lopez · 17 December 2026** · [Article (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Lean checks](https://github.com/Javilop/erdos-719-superpolynomial/actions/workflows/lean.yml)

A partial result on [Erdős #719](https://www.erdosproblems.com/719). For any fixed $0<c<1$ and all sufficiently large $r$, every simple $r$-graph on

$$n \le \exp\!\left(c\,\frac{(\log r)^2}{\log\log r}\right)$$

vertices has an edge decomposition into single edges and complete $r$-graphs on $r+1$ vertices with at most the simplex Turán number of parts. The statement restricts the order as a function of the rank.

## Precise bound

For an integer $t\ge2$ and $k\ge(1024t)^{t+1}$, let $m$ be the maximum size of a face-disjoint packing in a family of $k$-sets. If the family has at most $(k/16)^{t+1}m$ members, it has a cover by at most $(k-3)m$ faces of size $k-1$. There is no condition on the ground set in this assertion. Colouring by the sum of the vertex labels modulo $n$ gives the decomposition result for $r=k-1$ and $n\le(k/16)^{t+1}$.

[Martini's degree theorem](https://github.com/rolottr/erdos-719/blob/e619948e52320f5c86888e3cd0e44efe31829317/Erdos719/SuperPoly.lean) already covers every fixed polynomial degree. Its explicit threshold gives leading coefficient $1/2$ in the exponent. The threshold here gives $1$. The numerical thresholds are very large. Earlier bounds can be better at smaller ranks.

The argument builds on [Martini's sampling and face choices](https://github.com/rolottr/erdos-719/blob/e6dda6c2b6960567b26aa18ad6a0250e4d92fa12/Erdos719/SharperCubic.lean). The second sampling probability now varies with the number of contacts, making all contact counts contribute to one weighted sum. A bound on common neighbours handles multiple overlaps, and varying the sampling scale makes the costs of external faces summable. See §5 of the article for the comparison, references and deduction of the asymptotic range.

## Scope of verification

The mathematical proof of Theorem 1 and Corollary 2 is in [the paper](paper.pdf). **The Lean verification in this revision is partial.** Neither theorem is certified end to end by these files.

- [Selection.lean](formal/Selection.lean) proves the finite isolation argument in Lemma 3, conditional on the mass balance and bounds on joint selection.
- [Arithmetic.lean](formal/Arithmetic.lean) proves the normalization identity, the sum of the four conditional costs and the final rounding inequality under their stated hypotheses.
- [Audit.lean](formal/Audit.lean) reports the axioms of those four lemmas. The workflow compiles the project, checks the axiom lists and replays the proofs. [Negative controls](ci/negative.py) weaken three hypotheses and check that the corresponding proofs fail.
- [Independent spot checks](ci/check.py) use exact rational arithmetic for sample parameters and exhaust the two local counts on the ground set of size $k+4$ for $3\le k\le7$. They do not establish the general bounds.

## Reproduction

Run in a fresh checkout with Python 3.10 or later, Git, Bash and Elan. The toolchain is Lean 4.33.1 with the Mathlib revision in the lockfile. The fetch script is for a checkout with no packages installed.

```bash
sha256sum --check SHA256SUMS
python3 -B ci/check.py
export MATHLIB_NO_CACHE_ON_UPDATE=1
python3 -B ci/fetch.py
cd formal
lake exe cache get $(cat MathlibModules.txt)
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean > ../axioms.txt
python3 -B ../ci/check.py --axioms ../axioms.txt
lake env leanchecker --fresh -v Audit
cd ..
python3 -B ci/negative.py
```

On macOS use `shasum -a 256 -c SHA256SUMS`. To typeset the article run `tectonic paper.tex`. The paper uses TeX Gyre Pagella.

## Attribution and licensing

OpenAI Codex was used extensively to develop the argument, search for related work, test estimates, write code and prepare the manuscript under Javi Lopez's direction. See [sources](THIRD-PARTY-NOTICES.md), [MIT for code](LICENSE) and [CC BY 4.0 for the article](LICENSE-DATA).
