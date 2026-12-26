import PowerTests
import Mathlib.Analysis.Complex.Basic

/-!
# Finite local instruments in branchwise Schmidt coordinates

Ali Reza Motavalli, Independent researcher
For Zohre

A node applies a complete Kraus instrument to either party. The coefficient
identity is written with the acting party first. Local basis changes on
both sides can depend on the observed outcome. All dimensions are padded.
Astra (OpenAI Codex) assisted with mathematical development and formalization.
-/

set_option autoImplicit false
noncomputable section
open Finset PowerTests
open scoped ComplexConjugate

namespace LocalMeasurements
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Column orthogonality and unit row norms for a square change of basis. -/
structure BasisChange (U : I → I → ℂ) : Prop where
  cols : ∀ j k, ∑ i, U i j * conj (U i k) = if j = k then 1 else 0
  rows : ∀ i, ∑ j, ‖U i j‖ ^ 2 = 1

theorem BasisChange.col_norm {U : I → I → ℂ} (h : BasisChange U) (j : I) :
    ∑ i, ‖U i j‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_one, Complex.sq_norm, Complex.mul_conj,
    eq_self, ite_true] using h.cols j j

/-- Parseval in the finite branch basis, by direct expansion of the Gram sum. -/
theorem BasisChange.parseval {U : I → I → ℂ} (h : BasisChange U) (a : I → ℂ) :
    ∑ i, ‖∑ j, U i j * a j‖ ^ 2 = ∑ j, ‖a j‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, map_sum, map_mul,
    sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  calc
    _ = ∑ k, (∑ i, U i j * conj (U i k)) * (a j * conj (a k)) := by
      apply sum_congr rfl
      intro k _
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by simp [h.cols]

/-- A Kraus measurement with finitely many outcomes, all vectors given by
their squared Schmidt coefficients. K b a i is an amplitude on the active
side. The untouched party is expressed in the previous Schmidt basis. -/
structure Instrument (x : I → ℝ) (B : ℕ) where
  K : Fin B → I → I → ℂ
  L : Fin B → I → I → ℂ
  R : Fin B → I → I → ℂ
  p : Fin B → ℝ
  z : Fin B → I → ℝ
  source : ∀ i, 0 ≤ x i
  trace : ∑ i, x i = 1
  prob : ∀ b, 0 ≤ p b
  child : ∀ b j, 0 ≤ z b j
  unit : ∀ b, ∑ j, z b j = 1
  active : ∀ b, BasisChange (L b)
  passive : ∀ b, BasisChange (R b)
  complete : ∀ i k, ∑ b, ∑ a, K b a i * conj (K b a k) = if i = k then 1 else 0
  amplitude : ∀ b a i, K b a i * Real.sqrt (x i) =
    ∑ j, L b a j * ((Real.sqrt (p b) : ℂ) * Real.sqrt (z b j) * R b i j)

variable {x y : I → ℝ} {B : ℕ}

theorem Instrument.column (m : Instrument x B) (i : I) :
    ∑ b, ∑ a, ‖m.K b a i‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_one, Complex.sq_norm, Complex.mul_conj,
    eq_self, ite_true] using m.complete i i

/-- Sum over the acting side while keeping a single passive coordinate fixed. -/
theorem Instrument.branch (m : Instrument x B) (b : Fin B) (i : I) :
    (∑ a, ‖m.K b a i‖ ^ 2) * x i =
      m.p b * ∑ j, ‖m.R b i j‖ ^ 2 * m.z b j := by
  calc
    _ = ∑ a, ‖m.K b a i * Real.sqrt (x i)‖ ^ 2 := by
      simp only [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (m.source _), sum_mul]
    _ = ∑ j, ‖(Real.sqrt (m.p b) : ℂ) * Real.sqrt (m.z b j) * m.R b i j‖ ^ 2 := by
      simp only [m.amplitude]
      exact (m.active b).parseval _
    _ = _ := by
      simp only [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (m.prob _), Real.sq_sqrt (m.child _ _), mul_sum]
      exact sum_congr rfl fun j _ => by ring

theorem Instrument.diagonal (m : Instrument x B) (i : I) :
    x i = ∑ b, m.p b * ∑ j, ‖m.R b i j‖ ^ 2 * m.z b j := by
  simp only [← m.branch, ← sum_mul, m.column, one_mul]

/-- Outcome normalization follows from the amplitude equations. -/
theorem Instrument.total (m : Instrument x B) : ∑ b, m.p b = 1 := by
  have e := m.trace
  simp only [m.diagonal] at e
  rw [sum_comm] at e
  refine Eq.trans (sum_congr rfl fun b _ => ?_) e
  rw [← mul_sum, sum_comm]
  simp only [← sum_mul, (m.passive b).col_norm, one_mul, m.unit, mul_one]


/-- Squared entries implement the diagonal action in any branch. -/
theorem BasisChange.mix {U : I → I → ℂ} (h : BasisChange U) (y : I → ℝ) :
    Mix (fun i => ∑ j, ‖U i j‖ ^ 2 * y j) y :=
  ⟨fun i j => ‖U i j‖ ^ 2, fun _ _ => sq_nonneg _, h.rows, h.col_norm, fun _ => rfl⟩

omit [DecidableEq I] in
theorem mix_trans {z : I → ℝ} (hx : Mix x z) (hy : Mix z y) : Mix x y := by
  obtain ⟨D,hD,hDr,hDc,hx⟩ := hx
  obtain ⟨E,hE,hEr,hEc,hy⟩ := hy
  refine ⟨fun i j => ∑ k, D i k * E k j,
    fun i j => sum_nonneg fun k _ => mul_nonneg (hD i k) (hE k j), ?_, ?_, ?_⟩
  · intro i
    rw [sum_comm]
    simp only [← mul_sum, hEr, mul_one, hDr]
  · intro j
    rw [sum_comm]
    simp only [← sum_mul, hDc, one_mul, hEc]
  · intro i
    rw [hx i]
    simp only [hy, mul_sum, sum_mul, mul_assoc]
    exact sum_comm

omit [DecidableEq I] in
theorem mix_average (p : Fin B → ℝ) (z : Fin B → I → ℝ)
    (hp : ∀ b, 0 ≤ p b) (h1 : ∑ b, p b = 1) (h : ∀ b, Mix (z b) y) :
    Mix (fun i => ∑ b, p b * z b i) y := by
  unfold Mix at h
  choose D hD hDr hDc hz using h
  refine ⟨fun i j => ∑ b, p b * D b i j,
    fun i j => sum_nonneg fun b _ => mul_nonneg (hp b) (hD b i j), ?_, ?_, ?_⟩
  · intro i
    rw [sum_comm]
    simp only [← mul_sum, hDr, mul_one, h1]
  · intro j
    rw [sum_comm]
    simp only [← mul_sum, hDc, mul_one, h1]
  · intro i
    simp only [hz, mul_sum, sum_mul, mul_assoc]
    exact sum_comm

theorem mix_relabel (e : Equiv.Perm I) (y : I → ℝ) : Mix (y ∘ e) y := by
  refine ⟨fun i j => if e i = j then 1 else 0,
    fun _ _ => by dsimp only; split <;> norm_num, ?_, ?_, ?_⟩
  · intro i
    simp
  · intro j
    simp [← Equiv.eq_symm_apply]
  · intro i
    simp

/-- Finite trees. The next local action may depend on the entire classical
record. At a leaf the output has the prescribed spectrum, up to relabeling.
Null outcomes can be assigned the target vector and an immediate leaf. -/
inductive Protocol (y : I → ℝ) : (I → ℝ) → Prop where
  | done (e : Equiv.Perm I) : Protocol y (y ∘ e)
  | step {x : I → ℝ} {B : ℕ} (m : Instrument x B)
      (next : ∀ b, Protocol y (m.z b)) : Protocol y x

/-- The entire finite protocol yields a single doubly stochastic witness.
In particular there is no assumed majorization inequality at the nodes. -/
theorem Protocol.mix (h : Protocol y x) : Mix x y := by
  induction h with
  | done e => exact mix_relabel e y
  | step m _ ih =>
    have hm := mix_average m.p (fun b i => ∑ j, ‖m.R b i j‖ ^ 2 * m.z b j)
      m.prob m.total (fun b => mix_trans ((m.passive b).mix _) (ih b))
    exact (funext m.diagonal).symm ▸ hm

#print axioms BasisChange.col_norm
#print axioms BasisChange.parseval
#print axioms Instrument.column
#print axioms Instrument.branch
#print axioms Instrument.diagonal
#print axioms Instrument.total
#print axioms BasisChange.mix
#print axioms mix_trans
#print axioms mix_average
#print axioms mix_relabel
#print axioms Protocol.mix

end LocalMeasurements
end
