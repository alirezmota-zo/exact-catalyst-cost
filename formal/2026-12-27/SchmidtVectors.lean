import SchmidtOverlap

/-!
# Bipartite Schmidt vectors and their overlap

For the exact-return supplement to Ali Reza Motavalli's catalyst paper.
The target uses the same M labels on the two padded local alphabets.
The output coefficients use the transpose on the right since the second
basis vector occurs in the ket itself. The inner product conjugates the target.
Astra (OpenAI Codex) assisted with mathematical development and formalization.
-/

set_option autoImplicit false
noncomputable section
namespace CatalystTrace
open Finset LocalMeasurements
open scoped ComplexConjugate

variable {d M : ℕ}

/-- The M nonzero coordinates of the entangled target. -/
def diagonalSlots (t : Fin M ↪ Fin d) : Fin M ↪ (Fin d × Fin d) :=
  ⟨fun i => (t i, t i), fun _ _ h => t.injective (congrArg Prod.fst h)⟩

/-- The diagonal maximally entangled vector on the chosen slots. -/
def schmidtTarget (t : Fin M ↪ Fin d) (p : Fin d × Fin d) : ℂ :=
  if p ∈ Set.range (diagonalSlots t) then (Real.sqrt (M : ℝ) : ℂ)⁻¹ else 0

/-- The vector with amplitude matrix U diag(√s) Vᵀ. -/
def schmidtOutput (s : Fin d → ℝ) (U V : Fin d → Fin d → ℂ)
    (p : Fin d × Fin d) : ℂ :=
  ∑ i, U p.1 i * ((Real.sqrt (s i) : ℂ) * V p.2 i)

theorem schmidtTarget_norm (t : Fin M ↪ Fin d) (hm : 0 < M) :
    ∑ p, ‖schmidtTarget t p‖ ^ 2 = 1 := by
  calc
    _ = ∑ _ : Fin M, (Real.sqrt (M : ℝ))⁻¹ ^ 2 := by
      symm
      apply Fintype.sum_of_injective (diagonalSlots t) (diagonalSlots t).injective
      · intro p hp
        simp [schmidtTarget, hp]
      · intro j
        rw [schmidtTarget, ite_eq_left (Set.mem_range_self j), norm_inv,
          Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    _ = 1 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg M), mul_inv_cancel₀ (by exact_mod_cast hm.ne')]

theorem schmidtOutput_norm (s : Fin d → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hsum : ∑ i, s i = 1) {U V : Fin d → Fin d → ℂ}
    (hu : BasisChange U) (hv : BasisChange V) :
    ∑ p, ‖schmidtOutput s U V p‖ ^ 2 = 1 := by
  rw [Fintype.sum_prod_type_right]
  calc
    _ = ∑ j, ∑ i, ‖(Real.sqrt (s i) : ℂ) * V j i‖ ^ 2 := by
      exact sum_congr rfl fun j _ => hu.parseval (fun i => (Real.sqrt (s i) : ℂ) * V j i)
    _ = ∑ i, s i := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      simp only [norm_mul, mul_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (hs i), ← mul_sum, hv.col_norm, mul_one]
    _ = 1 := hsum

/-- Coordinate identification is independent of either normalization proof. -/
theorem schmidt_overlap (s : Fin d → ℝ) (t : Fin M ↪ Fin d) (U V : Fin d → Fin d → ℂ) :
    (∑ p, conj (schmidtTarget t p) * schmidtOutput s U V p) = LocalMeasurements.overlap s t U V := by
  rw [overlap, div_eq_mul_inv, sum_mul]
  symm
  apply Fintype.sum_of_injective (diagonalSlots t) (diagonalSlots t).injective
  · intro p hp
    simp [schmidtTarget, hp]
  · intro j
    rw [schmidtTarget, ite_eq_left (Set.mem_range_self j), map_inv₀, Complex.conj_ofReal,
      schmidtOutput, mul_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [show diagonalSlots t j = (t j, t j) from rfl]
    ring

#print axioms schmidtTarget_norm
#print axioms schmidtOutput_norm
#print axioms schmidt_overlap
end CatalystTrace
