# A superpolynomial range for the Erdős–Sauer decomposition problem

**Javi Lopez · 17 December 2026** · [Article (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Lean checks](https://github.com/Javilop/erdos-719-superpolynomial/actions/workflows/lean.yml)

A partial result on [Erdős #719](https://www.erdosproblems.com/719). For any fixed $0<c<1$ and all sufficiently large $r$, every simple $r$-graph on

$$n \le \exp\!\left(c\,\frac{(\log r)^2}{\log\log r}\right)$$

vertices has an edge decomposition into single edges and complete $r$-graphs on $r+1$ vertices with at most the simplex Turán number of parts. The statement restricts the order as a function of the rank.

## Precise bound

For an integer $t\ge2$ and $k\ge(1024t)^{t+1}$, let $m$ be the maximum size of a face-disjoint packing in a family of $k$-sets. If the family has at most $(k/16)^{t+1}m$ members, it has a cover by at most $(k-3)m$ faces of size $k-1$. There is no condition on the ground set in this assertion. Colouring by the sum of the vertex labels modulo $n$ gives the decomposition result for $r=k-1$ and $n\le(k/16)^{t+1}$.

[Martini's degree theorem](https://github.com/rolottr/erdos-719/blob/e619948e52320f5c86888e3cd0e44efe31829317/Erdos719/SuperPoly.lean) already covers every fixed polynomial degree. Its explicit threshold gives leading coefficient $1/2$ in the exponent. The threshold here gives $1$. The numerical thresholds are very large. Earlier bounds can be better at smaller ranks.

The argument builds on [Martini's sampling and face choices](https://github.com/rolottr/erdos-719/blob/e6dda6c2b6960567b26aa18ad6a0250e4d92fa12/Erdos719/SharperCubic.lean). The second sampling probability now varies with the number of contacts, making all contact counts contribute to one weighted sum. A bound on common neighbours handles multiple overlaps, and varying the sampling scale makes the costs of external faces summable. See §5 of the article for the comparison, references and deduction of the asymptotic range.

## Formal verification

Lean 4.33.1 with Mathlib proves the two main results and the asymptotic range. All quantifiers are explicit in the files. The starting definitions and the restricted conclusions are compared against the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/7f9b65c76dcfa68df420cf2418345bcdad40c19d/FormalConjectures/ErdosProblems/719.lean). Neither the general conjecture nor optimality of the constant is claimed.

| Claim | Lean declaration in namespace SuperSauer |
| --- | --- |
| Theorem 1 for arbitrary finite families | [face_cover](formal/Superpolynomial.lean) |
| Corollary 2 with all denominators cleared | [erdos_719_explicit](formal/Superpolynomial.lean) |
| Logarithmic range, even at $c=1$ for sufficiently large $r$ | [erdos_719_log](formal/Asymptotic.lean) |
| All coefficients $0<c<1$ in the abstract | [erdos_719_coefficients](formal/Asymptotic.lean) |
| Every fixed polynomial degree | [erdos_719_powers](formal/Asymptotic.lean) |

The formal argument for the asymptotic range uses a direct floor choice, $t=\lfloor\log r/(\log\log r-1)\rfloor$, once $\log\log r$ is sufficiently large. This yields the endpoint coefficient as well. The article uses the shorter asymptotic argument for each $c<1$.

### Proof map

- [Packing](formal/Packing.lean), [faces](formal/Faces.lean) and [local counts](formal/LocalCounts.lean) encode the packing exchange, face ownership and common-neighbour bounds.
- [Coins](formal/Coins.lean), [experiment](formal/Experiment.lean) and [sampling](formal/Sampling.lean) construct the finite probability space and prove the joint probabilities. [Costs](formal/Costs.lean) and [heavy faces](formal/Heavy.lean) give Lemma 3.
- [Peeling](formal/Peel.lean), [levels](formal/Levels.lean) and [dyadic bounds](formal/Dyadic.lean) give Lemma 4.
- [Private repairs](formal/Repairs.lean), [restoration](formal/Restore.lean), [deletion](formal/Delete.lean) and [assembly](formal/Assembly.lean) implement rounding. [Residues](formal/Residues.lean) and [decomposition](formal/Decomposition.lean) connect the cover to #719.
- [Audit](formal/Audit.lean) imports the proofs, prints the theorem types and reports the axioms of 20 declarations. It instantiates both inequalities of the explicit theorem at equality. All proofs use only standard Lean axioms. The workflow replays the imports and declarations from an empty environment.
- [Five negative controls](ci/negative.py) weaken three intermediate conditions, raise the order by one and lower the rank by one at the boundary. Rejection means these proof terms fail after the edits. It implies no impossibility beyond the proved bounds.
- [Independent spot checks](ci/check.py) use exact rational arithmetic and exhaust the two local counts on a ground set of size $k+4$ for $3\le k\le7$. The proof is independent of these checks.

## Reproduction

Run in a fresh checkout with Python 3.10 or later, Git, Bash and Elan. The toolchain is Lean 4.33.1 with the Mathlib revision in the lockfile. The fetch script is for a checkout with no packages installed.

```bash
sha256sum --check SHA256SUMS
python3 -B ci/check.py
python3 -B ci/upstream.py --upstream
export MATHLIB_NO_CACHE_ON_UPDATE=1
python3 -B ci/fetch.py
cd formal
lake exe cache get $(cat MathlibModules.txt)
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean > ../axioms.txt
python3 -B ../ci/upstream.py --axioms ../axioms.txt
lake env leanchecker --fresh -v Audit
cd ..
python3 -B ci/negative.py
```

On macOS use `shasum -a 256 -c SHA256SUMS`. To typeset the article run `tectonic paper.tex`. The paper uses TeX Gyre Pagella.

## Attribution and licensing

OpenAI Codex was used extensively to develop the argument, search for related work, test estimates, write code and prepare the manuscript under Javi Lopez's direction. See [sources](THIRD-PARTY-NOTICES.md), [MIT for original code](LICENSE) and [CC BY 4.0 for the article](LICENSE-DATA).
