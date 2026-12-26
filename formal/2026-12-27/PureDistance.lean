import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Trace distance of two finite pure states

For the exact-return supplement to Ali Reza Motavalli's catalyst paper.
This proof adapts the cubic identity and positive square-root argument in
[ShellMeasurement.lean, lines 1–102](https://github.com/alirezmota-zo/non-gaussian-negativity-recovery/blob/f28620cab2316b23b8ca2b3b5bec44c7e545537f/formal/2026-12-27/ShellMeasurement.lean#L1-L102)
to arbitrary complex wave functions. Positivity of the squared difference
also supplies the nonnegativity required by the square root.
Astra (OpenAI Codex) assisted with mathematical development and formalization.
-/
set_option autoImplicit false
noncomputable section
namespace CatalystTrace
open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Rank-one projector for a unit vector. -/
def pure (x : ι → ℂ) : Matrix ι ι ℂ := Matrix.vecMulVec x (fun i => conj (x i))

/-- Half of the trace norm of the difference of the pure-state matrices. -/
def dist (x y : ι → ℂ) : ℝ := (CFC.abs (pure x - pure y)).trace.re / 2

def outer (x y : ι → ℂ) : Matrix ι ι ℂ := Matrix.vecMulVec x (fun i => conj (y i))

def pairing (x y : ι → ℂ) : ℂ := ∑ i, conj (x i) * y i

omit [DecidableEq ι] in
theorem pairing_self (x : ι → ℂ) : pairing x x = ((∑ i, ‖x i‖^2 : ℝ) : ℂ) := by
  simp only [pairing, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]

omit [DecidableEq ι] in
theorem pairing_swap (x y : ι → ℂ) : pairing y x = conj (pairing x y) := by
  simp [pairing, map_sum, mul_comm]

omit [DecidableEq ι] in
theorem outer_mul (x y u v : ι → ℂ) :
    outer x y * outer u v = pairing y u • outer x v := by
  simp [outer, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul, pairing, dotProduct]

omit [DecidableEq ι] in
theorem outer_trace (x y : ι → ℂ) : (outer x y).trace = pairing y x := by
  rw [outer, Matrix.trace_vecMulVec, dotProduct_comm]
  rfl

omit [DecidableEq ι] [Fintype ι] in
theorem pure_hermitian (x : ι → ℂ) : (pure x).IsHermitian := by
  ext i j
  simp [pure, Matrix.vecMulVec, mul_comm]

omit [DecidableEq ι] in
theorem square_trace (x y : ι → ℂ) (hx : ∑ i, ‖x i‖ ^ 2 = 1) (hy : ∑ i, ‖y i‖ ^ 2 = 1) :
    ((pure x - pure y) * (pure x - pure y)).trace =
      ((2 * (1 - ‖pairing x y‖ ^ 2) : ℝ) : ℂ) := by
  change ((outer x x - outer y y) * (outer x x - outer y y)).trace = _
  simp only [sub_mul, mul_sub, outer_mul, Matrix.trace_sub, Matrix.trace_smul, outer_trace,
    smul_eq_mul, pairing_self, hx, hy, pairing_swap x y, Complex.conj_mul', Complex.mul_conj']
  push_cast
  ring

omit [DecidableEq ι] in
theorem diff_cube (x y : ι → ℂ) (hx : ∑ i, ‖x i‖ ^ 2 = 1) (hy : ∑ i, ‖y i‖ ^ 2 = 1) :
    (pure x - pure y) * (pure x - pure y) * (pure x - pure y) =
      ((1 - ‖pairing x y‖ ^ 2 : ℝ) : ℂ) • (pure x - pure y) := by
  change (outer x x - outer y y) * (outer x x - outer y y) * (outer x x - outer y y) =
    _ • (outer x x - outer y y)
  simp only [sub_mul, mul_sub, outer_mul, smul_mul_assoc, smul_smul, pairing_self, hx, hy,
    pairing_swap x y, Complex.conj_mul', Complex.mul_conj', Complex.ofReal_one,
    Complex.ofReal_sub, Complex.ofReal_pow, one_smul, sub_smul, smul_sub]
  abel

/-- The trace distance identity includes the case of identical projectors. -/
theorem distance_eq (x y : ι → ℂ) (hx : ∑ i, ‖x i‖ ^ 2 = 1) (hy : ∑ i, ‖y i‖ ^ 2 = 1) :
    dist x y = Real.sqrt (1 - ‖∑ i, conj (x i) * y i‖ ^ 2) := by
  let A := pure x - pure y
  let t := Real.sqrt (1 - ‖pairing x y‖ ^ 2)
  have ha : Aᴴ = A := (pure_hermitian x).sub (pure_hermitian y)
  have hz : 0 ≤ A * A := by
    simpa only [ha] using (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  have h : 0 ≤ 1 - ‖pairing x y‖ ^ 2 := by
    have hp := hz.posSemidef.trace_nonneg
    rw [square_trace x y hx hy] at hp
    have hh := (Complex.nonneg_iff.mp hp).1
    rw [Complex.ofReal_re] at hh
    linarith
  have he : t ^ 2 = 1 - ‖pairing x y‖ ^ 2 := Real.sq_sqrt h
  have hs : (A * A).trace = ((2 * t ^ 2 : ℝ) : ℂ) := by
    rw [he, square_trace x y hx hy]
  change (CFC.abs A).trace.re / 2 = t
  by_cases ht : t = 0
  · have h0 : A = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
      (by rw [ha, hs, ht]; simp)
    simp [h0, ht]
  have h3 : A * A * A = (t : ℂ) ^ 2 • A := by
    rw [← Complex.ofReal_pow, he, diff_cube x y hx hy]
  have hp : 0 ≤ (t : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.nonneg_iff]
    exact ⟨inv_nonneg.mpr (Real.sqrt_nonneg _), rfl⟩
  have habs : CFC.abs A = (t : ℂ)⁻¹ • (A * A) := by
    rw [CFC.abs, Matrix.star_eq_conjTranspose, ha,
      CFC.sqrt_eq_iff _ _ hz (hz.posSemidef.smul hp).nonneg, smul_mul_assoc,
      mul_smul_comm, ← Matrix.mul_assoc, h3, smul_mul_assoc, smul_smul, smul_smul]
    have hn : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    rw [show (t : ℂ)⁻¹ * (t : ℂ)⁻¹ * (t : ℂ)^2 = 1 by field_simp, one_smul]
  rw [habs, Matrix.trace_smul, hs, smul_eq_mul, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  field_simp

#print axioms pairing_self
#print axioms pairing_swap
#print axioms outer_mul
#print axioms outer_trace
#print axioms pure_hermitian
#print axioms square_trace
#print axioms diff_cube
#print axioms distance_eq
end CatalystTrace
end
