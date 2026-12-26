import LocalMeasurements
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Overlap with a rank M maximally entangled vector

The output has Schmidt probabilities s and two arbitrary complex changes
of basis U,V. In target bases the maximally entangled vector is diagonal
on M known slots. The trace over those slots has the aligned upper bound.
Astra (OpenAI Codex) assisted with mathematical development and formalization.
-/
set_option autoImplicit false
noncomputable section
open Finset
namespace LocalMeasurements
variable {d M : ℕ}

/-- The M-slot linear optimization with fractional occupation weights.
No distinctness assumption on entries of a is necessary. -/
theorem top_slots (a w : Fin d → ℝ) (hm : 0 < M) (hd : M ≤ d)
    (h0 : ∀ i, 0 ≤ w i) (h1 : ∀ i, w i ≤ 1) (hmass : ∑ i, w i = (M : ℝ)) :
    ∃ e : Fin M ↪ Fin d, (∑ i, a i * w i) ≤ ∑ j, a (e j) := by
  let σ := Tuple.sort (fun i => -a i)
  have hs : Antitone (a ∘ σ) := by
    intro i j h
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -a i) h)
  let e := (Fin.castLEEmb hd).trans σ.toEmbedding
  let k : Fin d := ⟨M - 1, by omega⟩
  let c := a (σ k)
  have htop (j : Fin M) : c ≤ a (e j) := by
    change (a ∘ σ) k ≤ (a ∘ σ) (Fin.castLE hd j)
    exact hs (by change j.val ≤ M - 1; omega)
  have hrest (i : Fin d) (hi : i ∉ Set.range e) : a i ≤ c := by
    have hpos : M ≤ (σ.symm i).val := by
      by_contra! hn
      apply hi
      refine ⟨⟨(σ.symm i).val, hn⟩,?_⟩
      exact σ.apply_symm_apply i
    have hb := hs (show k ≤ σ.symm i by change M - 1 ≤ (σ.symm i).val; omega)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hb
  have hl : (∑ i, (a i - c) * w i) ≤ ∑ j, (a (e j) - c) := by
    calc
      _ ≤ ∑ i, max (a i - c) 0 := by
        apply sum_le_sum
        intro i _
        rcases le_total c (a i) with h|h
        · exact (mul_le_of_le_one_right (sub_nonneg.mpr h) (h1 i)).trans (le_max_left _ _)
        · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (h0 i)).trans (le_max_right _ _)
      _ = _ := by
        symm
        apply Fintype.sum_of_injective e e.injective
        · exact fun i hi => max_eq_right (sub_nonpos.mpr (hrest i hi))
        · exact fun j => (max_eq_left (sub_nonneg.mpr (htop j))).symm
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, hmass, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hl
  exact ⟨e, by linarith⟩


/-- The probability weight of a Schmidt column in the selected target subspace. -/
def selected (t : Fin M ↪ Fin d) (U : Fin d → Fin d → ℂ) (i : Fin d) : ℝ :=
  ∑ j, ‖U (t j) i‖ ^ 2

theorem selected_bounds (t : Fin M ↪ Fin d) {U : Fin d → Fin d → ℂ}
    (hu : BasisChange U) (i : Fin d) :
    0 ≤ selected t U i ∧ selected t U i ≤ 1 := by
  refine ⟨sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
  unfold selected
  rw [← hu.col_norm i, ← sum_map univ t (fun j => ‖U j i‖ ^ 2)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

theorem selected_total (t : Fin M ↪ Fin d) {U : Fin d → Fin d → ℂ}
    (hu : BasisChange U) : ∑ i, selected t U i = (M : ℝ) := by
  unfold selected
  rw [sum_comm]
  simp [hu.rows]

/-- The overlap of the output amplitude matrix U diag(√s) Vᵀ with
the normalized diagonal maximally entangled amplitude on t. -/
def overlap (s : Fin d → ℝ) (t : Fin M ↪ Fin d) (U V : Fin d → Fin d → ℂ) : ℂ :=
  (∑ j, ∑ i, (Real.sqrt (s i) : ℂ) * (U (t j) i * V (t j) i)) / Real.sqrt (M : ℝ)

/-- The selected amplitude is bounded by a weighted sum of Schmidt amplitudes. -/
theorem trace_bound (s : Fin d → ℝ) (t : Fin M ↪ Fin d) (U V : Fin d → Fin d → ℂ) :
    ‖∑ j, ∑ i, (Real.sqrt (s i) : ℂ) * (U (t j) i * V (t j) i)‖ ≤
    ∑ i, Real.sqrt (s i) * ((selected t U i + selected t V i) * (1/2)) := by
  rw [sum_comm]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans ?_
  simp only [selected, ← sum_add_distrib, sum_mul, mul_sum, norm_mul,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  linarith [sq_nonneg (‖U (t j) i‖ - ‖V (t j) i‖)]

/-- Alignment is derived from the arbitrary complex amplitudes of the output. -/
theorem aligned_slots (s : Fin d → ℝ) (t : Fin M ↪ Fin d) (hm : 0 < M)
    {U V : Fin d → Fin d → ℂ} (hu : BasisChange U) (hv : BasisChange V) :
    ∃ e : Fin M ↪ Fin d,
      ‖overlap s t U V‖ ^ 2 ≤ ((∑ j, Real.sqrt (s (e j))) / Real.sqrt M) ^ 2 := by
  let w := fun i => (selected t U i + selected t V i) * (1/2)
  have hw0 : ∀ i, 0 ≤ w i := fun i =>
    mul_nonneg (add_nonneg (selected_bounds t hu i).1 (selected_bounds t hv i).1) (by norm_num)
  have hw1 : ∀ i, w i ≤ 1 := by
    intro i
    dsimp only [w]
    linarith [(selected_bounds t hu i).2, (selected_bounds t hv i).2]
  have hmass : ∑ i, w i = (M : ℝ) := by
    simp only [w, ← sum_mul, sum_add_distrib, selected_total t hu, selected_total t hv]
    ring
  have hd : M ≤ d := by simpa using Fintype.card_le_of_injective t t.injective
  obtain ⟨e,he⟩ := top_slots (fun i => Real.sqrt (s i)) w hm hd hw0 hw1 hmass
  refine ⟨e,pow_le_pow_left₀ (norm_nonneg _) ?_ 2⟩
  unfold overlap
  rw [norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right ((trace_bound s t U V).trans he) (Real.sqrt_nonneg _)

#print axioms top_slots
#print axioms selected_bounds
#print axioms selected_total
#print axioms trace_bound
#print axioms aligned_slots
end LocalMeasurements
end
