# Verification and reproducibility

The manuscript contains written analytic proofs. Four finite real-variable Lean modules accompany it; the source archive also contains the strict compiler and native kernel-checker receipts:

| Module | Checked declarations | Scope |
| --- | ---: | --- |
| CatalystMomentCosine | 6 | Quotient moment identities and cosine sign tests |
| CatalystFiniteTail | 5 | Finite tail, cosine and soft-threshold inequalities |
| CatalystLaplaceDerivative | 4 | First and second derivative identities for explicit scalar Laplace expressions |
| CatalystHockeyStick | 5 | Finite deficit identities and scaled-threshold monotonicity |

The twenty declarations passed the strict compiler and native kernel checker with only standard axioms: propext, Classical.choice and Quot.sound. The full probabilistic limits, smoothed finite-block saddle comparison, analytic convolution arguments, integer catalyst realization, variational/profile arguments and physical LOCC interpretation are established by written proofs in the manuscript; these are not claimed as complete Lean formalizations.

The source archive includes replay instructions and member checksums. The compiler is Lean 4.34.1 (commit 5045d0056413266e57c625dcd7c365b10e377c52), with Mathlib commit d13f23b723b8a846827a245b89c10fc7d3f11612. Lean and Mathlib are obtained separately; compiled objects are not included.

Use SHA256SUMS to check the repository artifacts and the archive's internal SHA256SUMS to verify its members.
