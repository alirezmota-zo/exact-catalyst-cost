# Conditional minimum-rank limits

Supplement to the preprint by Ali Reza Motavalli, Independent researcher  
*For Zohre*  
27 December 2026

The proof minimizes the scalar expansion, obtains the positive saddle gap and exponential separation in the specified deficit regime, and derives the sharp constants for the minimum logarithmic rank. For bounded deficits it requires a strict lower limit above the critical value.

## Scope

Comparator supplies a uniform remainder and a minimizing point. KernelInputs supplies tilted tests, the spike approximation and the integer lifting budget for an abstract feasibility predicate. Exact-return feasibility, the kernel estimates and profile uniqueness still require the arguments in the manuscript.

## Reproduction

Use Lean 4.34.1 with Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Run the following commands from this directory with the pinned Mathlib build and its dependencies on `LEAN_PATH`. Each command must succeed. The added modules contain 29 axiom queries. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`.

```sh
set -eu
export LEAN_PATH=".:$LEAN_PATH"
for m in CatalystBridge
do
  lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
leanchecker --fresh -v CatalystBridge
```

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

**AI assistance.** Astra (OpenAI Codex) assisted with mathematical development, Lean formalization, computation and drafting of this supplement. The manuscript records the assistance used for the original work.
