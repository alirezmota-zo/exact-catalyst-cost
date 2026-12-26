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

## Scope

The majorization witness and aligned fidelity are explicit inputs. The proof does not derive them from a physical protocol. The minimum-rank conclusions still assume `KernelInputs`, including tilted tests, the spike approximation and the integer lifting budget for an abstract feasibility predicate. The bounded-deficit rank estimate requires strict lower limit above Dcrit. The kernel estimates, operational construction and limiting profile remain separate.

## Reproduction

Use Lean 4.34.1 with Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Run the following commands from this directory with the pinned Mathlib build including `Mathlib.Analysis.Convex.SpecificFunctions.Pow` and `Mathlib.Analysis.Convex.Jensen` and its dependencies on `LEAN_PATH`. Each command must succeed. The added modules contain 66 axiom queries. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`.

```sh
set -eu
export LEAN_PATH=".:$LEAN_PATH"
for m in CatalystBridge FiniteSource Info PowerGap PowerTests ExactReturn
do
  lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
leanchecker --fresh -v ExactReturn
```

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

**AI assistance.** Astra (OpenAI Codex) assisted with mathematical development, Lean formalization, computation and drafting of this supplement. The manuscript records the assistance used for the original work.
