# Verification and reproducibility

The 27 December manuscript credits the bounded-rank converse of [Vaseghi](https://doi.org/10.5281/zenodo.24074483). Its limiting comparison and the entropy and construction arguments are written proofs.

The [separate 27 December supplement](https://github.com/alirezmota-zo/exact-catalyst-cost/tree/0dc3cc7b58e89ffc2bc2f30021fb300d75bccba2/formal/2026-12-27) proves finite-source necessary bounds for represented measurement trees with branch Schmidt data and product endpoint spectra supplied. Its asymptotic rank statements depend on `KernelInputs`. That supplement is outside the original five-module archive.

The archive contains two groups of Lean checks. The ten checks added on 26 December are conditional statements over a linearly ordered commutative ring. They leave the probabilistic, analytic and physical inputs explicit.

## Checked for the 26 December revision

The module `CatalystScope` uses Lean 4.34.1 and its standard library. The strict compiler and Lean's kernel replay utility both passed. Each printed axiom inventory lists only `propext`, `Classical.choice` and `Quot.sound`. The replay checks the module against its imports. It uses the Lean kernel, without an independent implementation.

| Declarations | Checked implication | Input left to the written proof |
| --- | --- | --- |
| coefficientSigns | Improvement and all three sign cases | Strictly increasing CDF, quantile equation, midpoint value, positive catalytic coefficient and strict tail bound |
| leadingSquare, criticalShift | Square completion and cancellation of the third-order term | Identities for the source constants |
| remainderNumerator, fromRemainder, relativeGap | Uniform numerator estimate, relative gap bounds and positivity | Taylor remainder estimate and the two smallness bounds for the chosen tolerance |
| exponentialSeparation | Divergence of the gap times the exponential factor | Divergence of the scaled leading term, eventual lower comparison and dominance of the exponential over the block size |
| sqrtBound, logRankSandwich, separatedRank | Two-sided order $n^{3/4}$ for logarithmic rank | Eventual two-sided bounds on $\Delta_n$ by positive constants and on the normalized logarithmic rank from the analytic rank asymptotic |

The numerical script independently minimizes the scalar comparator for two Bernoulli information laws with opposite signs of the third central moment. It checks three error levels and four block sizes for separated integer targets, plus four targets with a bounded positive deficit below the necessary threshold. It tests the sign boundary and finite residuals. It does not compute the true minimum catalyst rank.

## Earlier modules

The source and original receipts in this group are byte-identical to the archived [25 December package](https://github.com/alirezmota-zo/exact-catalyst-cost/blob/491c95a4fa75dcb2e2f11bcf29706c1b7e1d3eea/CatalystCost-source-and-checks.zip). Their archived logs cover twenty declarations. This revision did not replay those four modules against the pinned Mathlib build.

| Module | Declarations | Scope |
| --- | ---: | --- |
| CatalystMomentCosine | 6 | Quotient moment identities and cosine sign tests |
| CatalystFiniteTail | 5 | Finite tail, cosine and soft-threshold inequalities |
| CatalystLaplaceDerivative | 4 | Derivatives of explicit scalar Laplace expressions |
| CatalystHockeyStick | 5 | Finite deficit identities and scaled-threshold monotonicity |

The archived compiler receipts list the same standard axioms. Original dependency pins are Lean 4.34.1 at [5045d005](https://github.com/leanprover/lean4/commit/5045d0056413266e57c625dcd7c365b10e377c52) and Mathlib at [d13f23b7](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612). Compiled objects and external dependencies are omitted.

## Reproduction

Verify the root SHA256SUMS with `shasum -a 256 -c SHA256SUMS`. Extract the archive into an empty directory, verify its own SHA256SUMS there, and follow its README. The revision checks use the standard Lean distribution and Python 3.11 or later. Only the four earlier modules require Mathlib.

The full normal-limit arguments, smoothed-kernel comparison, analytic saddle estimates, clipped-sine construction, integer realization, all-order criterion, variational passage, profile rigidity and physical LOCC interpretation remain written mathematics. Neither set of checks establishes all those results in Lean.
