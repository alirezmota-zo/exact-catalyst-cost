# Finite-source bounds and conditional rank limits

Supplement to the preprint by Ali Reza Motavalli, Independent researcher  
*For Zohre*  
27 December 2026

For a finite positive nonuniform Schmidt law, a fixed 0 < c = 1 − η < 1 and any sequence of nonnegative integer target exponents mₙ, the proof gives two necessary inequalities for all sufficiently large n with a finite exact-return witness. The exact comparator gap Γₙ is nonnegative and Dₙ ≥ Dcrit − C/√n for some fixed C ≥ 0. These implications require no limiting assumption on the yields.

## What the certificates prove

* `FiniteSource` derives a uniform fourth-order error bound for the logarithmic moment of a centered finite law using its second, third and fourth moments. It factors the word sum, proves attainment on the compact comparator interval and supplies the value expansion needed by `CatalystBridge`. The proof uses a quadratic sandwich, so the derivative expansions in the paper are unnecessary here.
* `Info` specializes to centered binary information. It verifies positive variance, the formula for B, the product information identity and the critical shift used in the gap limit. If Dₙ/√n tends to zero and (Dₙ − Dcrit)√n tends to positive infinity, `info_saddle` gives Γₙ√n/(Dₙ − Dcrit) → B/V, nΓₙ → +∞ and exponential separation for every fixed positive exponent.
* `PowerTests` starts with a doubly stochastic matrix mapping s ⊗ r to q ⊗ r for the same normalized finite catalyst r, where q is the independently sampled source padded with zeros. There are M = 2^m distinct aligned slots with squared overlap at least c. Concavity, catalyst cancellation and Jensen's inequality give the power test for every order strictly between 1/2 and 1. Zeros are permitted in the padded vectors and catalyst.
* `PowerGap` matches the logarithmic power-sum difference to the exact scalar comparator. It applies the test at the minimizer and the expansion at B/V.
* The theorem `CatalystBridge.exact_return_necessary` in `ExactReturn.lean` combines these steps. The padded alphabet and catalyst dimensions may vary with n.

## Finite local protocols and exact catalyst return

Fix a strictly positive, nonuniform finite Schmidt law $p$, an error $0<\varepsilon<1$, and a sequence of nonnegative integer yields $m_n$. Write $c=1-\varepsilon^2$. The theorem `CatalystBridge.operational_necessary` supplies a constant $C\ge 0$ such that, for all sufficiently large $n$, every protocol represented by `OperationalReturn p ε (m n) n` satisfies

$$
\Gamma_n\ge 0,\qquad D_n\ge D_{\rm crit}-C/\sqrt n.
$$

The sequence is fixed before choosing $C$. No convergence assumption on the yields is needed. The bound is uniform over the permitted finite trees, padded dimensions, catalysts and output bases at each block length.

### Model and proof

1. **Local instruments.** `LocalMeasurements.lean` represents a finite adaptive tree in Schmidt coordinates on a common padded alphabet. At a node the acting party applies a complete family of complex Kraus matrices $K_b$. For incoming Schmidt probabilities $x$, each child supplies a nonnegative weight $p_b$, a normalized Schmidt vector $z_b$ of probabilities, and complex basis changes $L_b,R_b$ satisfying the branch amplitude identity

   $$
   K_b\operatorname{diag}(\sqrt{x})
   =\sqrt{p_b}\,L_b\operatorname{diag}(\sqrt{z_b})R_b^{\mathsf T}.
   $$

   The acting party is written first at each node. A basis change has orthonormal columns and unit row norms. Parseval and completeness give $x_i=\sum_b p_b\sum_j |(R_b)_{ij}|^2z_{b,j}$ and $\sum_b p_b=1$. Every leaf has one prescribed spectrum $y$ up to permutation. Zero-weight branches may be assigned that spectrum. Composition and averaging along the tree give `LocalMeasurements.Protocol.mix`, which yields a doubly stochastic $D$ with $x=Dy$.

2. **Output overlap.** `SchmidtOverlap.lean` takes an output amplitude matrix $U\operatorname{diag}(\sqrt{s})V^{\mathsf T}$ in target bases. Its overlap $a$ with a maximally entangled vector on $M=2^m$ distinct diagonal slots is the sum of those diagonal entries divided by $\sqrt M$. Applying the triangle inequality and averaging the squared column weights of $U,V$ on those slots gives weights between zero and one with sum $M$. The lemma `top_slots` bounds the resulting weighted sum by the sum of the $M$ largest Schmidt amplitudes. Thus `LocalMeasurements.aligned_slots` supplies distinct indices $e(j)$ with

   $$
   |a|^2\le \left(\frac{\sum_{j=1}^{M}\sqrt{s_{e(j)}}}{\sqrt M}\right)^2 .
   $$

3. **Finite witness.** In `OperationalReturn.lean` the incoming spectrum is $q\otimes r$, where $q$ is the padded iid law and $r$ is a finite probability vector. The prescribed leaf spectrum is $s\otimes r$ with the same catalyst. Intermediate nodes may act jointly on the system and catalyst within a laboratory. The pure-state error hypothesis is $\sqrt{1-|a|^2}\le\varepsilon$. The theorem `CatalystBridge.OperationalReturn.returns` derives the doubly stochastic witness and the aligned overlap required by `Returns`. The finite power test follows in `OperationalReturn.test`. Applying `exact_return_necessary` gives the two bounds above.

## From the trace norm to the necessary bounds

The error in [the catalyst model](https://github.com/alirezmota-zo/exact-catalyst-cost/blob/0dc3cc7b58e89ffc2bc2f30021fb300d75bccba2/CatalystCost.tex#L45-L52) is the half trace norm of the difference between the system output and the target. For unit vectors x and y put A = xx† − yy† and t² = 1 − |⟨x,y⟩|², with t ≥ 0. Then

$$
\tfrac12\operatorname{Tr}|A|=t .
$$

This is [John Watrous, *The Theory of Quantum Information*, equation (1.186)](https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf#page=42) with the factor of one half for distance. The Lean proof adapts the real-vector calculation in the author's [ShellMeasurement.lean](https://github.com/alirezmota-zo/non-gaussian-negativity-recovery/blob/f28620cab2316b23b8ca2b3b5bec44c7e545537f/formal/2026-12-27/ShellMeasurement.lean#L1-L102) to arbitrary finite complex vectors.

* In `PureDistance.lean`, the identities A³ = t²A and Tr(A²) = 2t² give |A| = A²/t for t > 0 by uniqueness of the positive square root. At t = 0 the two projectors coincide. The theorem `CatalystTrace.distance_eq` covers both cases.
* In `SchmidtVectors.lean`, the target has amplitude 1/√M at the M chosen diagonal slots. The output has amplitude matrix U diag(√s) Vᵀ. The proof normalizes both vectors and identifies their complex inner product with the overlap used above.
* In `TraceReturn.lean`, the theorem `CatalystTrace.trace_iff` proves that testing the actual half trace norm in this finite protocol model is equivalent to the overlap test. The theorem `CatalystTrace.trace_necessary` derives the two eventual bounds from this distance test under the same source and error assumptions.

## Scope

The tree takes the branch Schmidt decompositions and exact endpoint spectra as data. The prescribed product is encoded at the level of Schmidt probabilities. The proof leaves the identification of an arbitrary physical protocol with such a tree and the realization of final local basis corrections outside the formalization. It covers finite trees of arbitrary finite depth. It proves necessity only. It does not establish the converse conversion theorem, derive a doubly stochastic witness from scalar threshold inequalities, or cover infinite-round, mixed-catalyst or correlated-return models.

The minimum-rank conclusions still assume `KernelInputs`, including tilted tests, the spike approximation and the integer lifting budget for an abstract feasibility predicate. The bounded-deficit rank estimate requires strict lower limit above $D_{\rm crit}$. The kernel estimates, operational construction and limiting profile remain separate.

## Reproduction

Use Lean 4.34.1 with Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Run the following commands from this directory with the pinned Mathlib build including `Mathlib.Analysis.Convex.SpecificFunctions.Pow`, `Mathlib.Analysis.Convex.Jensen`, `Mathlib.Analysis.Complex.Basic`, `Mathlib.Data.Fin.Tuple.Sort` and `Mathlib.Analysis.Matrix.Order` and its dependencies on `LEAN_PATH`. Each command must succeed. The added modules contain 101 axiom queries. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`.

```sh
set -eu
export LEAN_PATH=".:$LEAN_PATH"
for m in CatalystBridge FiniteSource Info PowerGap PowerTests ExactReturn LocalMeasurements SchmidtOverlap OperationalReturn PureDistance SchmidtVectors TraceReturn
do
  lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
leanchecker --fresh -v TraceReturn
```

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

**AI assistance.** Astra (OpenAI Codex) assisted with mathematical development, Lean formalization, computation and drafting of this supplement. The manuscript records the assistance used for the original work.
