import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A finite power test for exact catalyst return

Ali Reza Motavalli, Independent researcher
For Zohre

The finite inequality in §§9–10 of CatalystCost.tex. A doubly stochastic
matrix maps the output times the returned catalyst to the input times that
same catalyst. The overlap uses M distinct slots of a common padded alphabet.
Only the catalyst normalization is needed in the argument.
Formal development assisted by Astra (OpenAI Codex).
-/

noncomputable section
namespace PowerTests
open Finset

variable {I J : Type*} [Fintype I] [Fintype J] {M n : ℕ} {α c : ℝ}
  {q s : I → ℝ} {r : J → ℝ}

/-- An explicit finite majorization witness, with the more spread-out vector first. -/
def Mix (x y : I → ℝ) : Prop :=
  ∃ D : I → I → ℝ, (∀ i j, 0 ≤ D i j) ∧ (∀ i, ∑ j, D i j = 1) ∧
    (∀ j, ∑ i, D i j = 1) ∧ ∀ i, x i = ∑ j, D i j * y j

def joint (q : I → ℝ) (r : J → ℝ) (a : I × J) : ℝ := q a.1 * r a.2

/-- Necessary finite data for exact catalyst return to an output with
squared aligned overlap at least c. Zeros in the source, output, catalyst
and selected slots are allowed. No sorting convention is needed. -/
def Feasible (q : I → ℝ) (M : ℕ) (c : ℝ) : Prop :=
  0 < M ∧ 0 ≤ c ∧ (∀ i, 0 ≤ q i) ∧
  ∃ (s : I → ℝ) (K : ℕ) (r : Fin K → ℝ) (e : Fin M ↪ I),
    (∀ i, 0 ≤ s i) ∧ (∀ j, 0 ≤ r j) ∧ (∑ j, r j = 1) ∧
    Mix (joint q r) (joint s r) ∧
    c ≤ ((∑ j, Real.sqrt (s (e j))) / Real.sqrt M)^2

/-- Concavity applied separately to each row, then column normalization. -/
theorem mixed_power (h : Mix q s) (hs : ∀ i, 0 ≤ s i) (ha : 0 ≤ α) (hb : α ≤ 1) :
    (∑ i, (s i)^α) ≤ ∑ i, (q i)^α := by
  obtain ⟨D, hD, hrow, hcol, hm⟩ := h
  calc
    _ = ∑ i, ∑ j, D i j * (s j)^α := by
      rw [sum_comm]
      simp only [← sum_mul, hcol, one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      rw [hm i]
      simpa only [smul_eq_mul] using
        (Real.concaveOn_rpow ha hb).le_map_sum (p := s) (w := D i)
          (fun j _ => hD i j) (hrow i) (fun j _ => hs j)

/-- The catalyst multiplies the power sum by the same factor on both sides. -/
theorem joint_power (hq : ∀ i, 0 ≤ q i) (hr : ∀ j, 0 ≤ r j) (α : ℝ) :
    (∑ a, (joint q r a)^α) = (∑ i, (q i)^α) * ∑ j, (r j)^α := by
  rw [Fintype.sum_prod_type, sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => Real.mul_rpow (hq i) (hr j)

theorem catalyst_positive (hr : ∀ j, 0 ≤ r j) (h1 : ∑ j, r j = 1) (α : ℝ) :
    0 < ∑ j, (r j)^α := by
  have he : ∃ j, 0 < r j := by
    by_contra! hn
    have hsum := sum_nonpos (s := univ) (fun j _ => hn j)
    linarith
  obtain ⟨j,hj⟩ := he
  exact sum_pos' (fun i _ => Real.rpow_nonneg (hr i) α)
    ⟨j,mem_univ _, Real.rpow_pos_of_pos hj α⟩

theorem cancel_catalyst (h : Mix (joint q r) (joint s r))
    (hq : ∀ i, 0 ≤ q i) (hs : ∀ i, 0 ≤ s i) (hr : ∀ j, 0 ≤ r j)
    (h1 : ∑ j, r j = 1) (ha : 0 ≤ α) (hb : α ≤ 1) :
    (∑ i, (s i)^α) ≤ ∑ i, (q i)^α := by
  have hsum := mixed_power h (fun a => mul_nonneg (hs a.1) (hr a.2)) ha hb
  rw [joint_power hs hr, joint_power hq hr] at hsum
  exact le_of_mul_le_mul_right hsum (catalyst_positive hr h1 α)

omit [Fintype I] in
theorem overlap_sum (e : Fin M ↪ I) (hM : 0 < M)
    (hc : 0 ≤ c) (hf : c ≤ ((∑ j, Real.sqrt (s (e j))) / Real.sqrt M)^2) :
    Real.sqrt (c * M) ≤ ∑ j, Real.sqrt (s (e j)) := by
  have hx := Real.sqrt_le_sqrt hf
  rw [Real.sqrt_sq (by positivity)] at hx
  rw [Real.sqrt_mul hc]
  exact (le_div_iff₀ (by positivity)).mp hx

theorem sqrt_power {x : ℝ} (hx : 0 ≤ x) (α : ℝ) :
    (Real.sqrt x)^(2*α) = x^α := by
  rw [Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt hx]

/-- The full M-slot Jensen estimate. The selected probabilities may sum to less than one. -/
theorem slot_power (x : Fin M → ℝ) (hx : ∀ j, 0 ≤ x j) (hM : 0 < M)
    (hc : 0 ≤ c) (hs : Real.sqrt (c*M) ≤ ∑ j, Real.sqrt (x j))
    (ha : 1/2 ≤ α) : c^α * (M : ℝ)^(1-α) ≤ ∑ j, (x j)^α := by
  have hm : 0 < (M : ℝ) := by positivity
  have hm' : 0 < Real.sqrt (M : ℝ) := by positivity
  have hw : (∑ _ : Fin M, (M : ℝ)⁻¹) = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hm.ne']
  have hj := (convexOn_rpow (p := 2*α) (by linarith)).map_sum_le
    (p := fun j => Real.sqrt (x j)) (w := fun _ => (M : ℝ)⁻¹)
    (fun _ _ => by positivity) hw (fun _ _ => Real.sqrt_nonneg _)
  simp only [smul_eq_mul, ← mul_sum, sqrt_power (hx _)] at hj
  have hav : Real.sqrt (c/M) ≤ (M : ℝ)⁻¹ * ∑ j, Real.sqrt (x j) := by
    rw [le_inv_mul_iff₀ hm]
    refine le_trans (le_of_eq ?_) hs
    rw [Real.sqrt_div hc, Real.sqrt_mul hc, ← mul_div_assoc, div_eq_iff hm'.ne']
    rw [mul_assoc, ← sq, Real.sq_sqrt hm.le, mul_comm]
  have hb := (Real.rpow_le_rpow (Real.sqrt_nonneg _) hav
    (show 0 ≤ 2*α by linarith)).trans hj
  rw [sqrt_power (by positivity), le_inv_mul_iff₀ hm, Real.div_rpow hc hm.le] at hb
  rw [Real.rpow_sub hm, Real.rpow_one]
  exact le_trans (le_of_eq (by ring)) hb

theorem power_test (h : Feasible q M c) (ha : 1/2 < α) (hb : α < 1) :
    c^α * (M : ℝ)^(1-α) ≤ ∑ i, (q i)^α := by
  obtain ⟨hM,hc,hq,s,K,r,e,hs,hr,h1,hm,hf⟩ := h
  have hsel := slot_power (fun j => s (e j)) (fun j => hs (e j)) hM hc
    (overlap_sum e hM hc hf) ha.le
  refine hsel.trans (le_trans ?_ (cancel_catalyst hm hq hs hr h1 (by linarith) hb.le))
  rw [← sum_map univ e (fun i => (s i)^α)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun i _ _ => Real.rpow_nonneg (hs i) α)


variable {p : J → ℝ}

/-- The padded law may use any enumeration of the iid words. -/
def Padded (q : I → ℝ) (p : J → ℝ) (n : ℕ) : Prop :=
  ∃ e : (Fin n → J) ↪ I, (∀ w, q (e w) = ∏ j, p (w j)) ∧
    ∀ i, i ∉ Set.range e → q i = 0

omit [Fintype J] in
theorem word_power (hp : ∀ i, 0 ≤ p i) (w : Fin n → J) (α : ℝ)
    (S : Finset (Fin n)) :
    (∏ j ∈ S, p (w j))^α = ∏ j ∈ S, (p (w j))^α := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi,
      Real.mul_rpow (hp _) (prod_nonneg (fun j _ => hp (w j))), ih]

theorem padded_power (hpad : Padded q p n) (hp : ∀ i, 0 ≤ p i) (ha : 0 < α) :
    (∑ i, (q i)^α) = (∑ j, (p j)^α)^n := by
  obtain ⟨e, he, hz⟩ := hpad
  calc
    _ = ∑ w : Fin n → J, ∏ j, (p (w j))^α := by
      symm
      apply Fintype.sum_of_injective e e.injective
      · exact fun i hi => by rw [hz i hi, Real.zero_rpow ha.ne']
      · exact fun w => by rw [he, word_power hp]
    _ = ∏ _ : Fin n, ∑ j, (p j)^α := by
      exact (Fintype.prod_sum (ι := Fin n) (κ := fun _ => J)
        (fun _ i => (p i)^α)).symm
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

theorem iid_power_test (h : Feasible q M c) (hpad : Padded q p n)
    (hp : ∀ i, 0 ≤ p i) (ha : 1/2 < α) (hb : α < 1) :
    c^α * (M : ℝ)^(1-α) ≤ (∑ i, (p i)^α)^n :=
  (power_test h ha hb).trans_eq (padded_power hpad hp (by linarith))

#print axioms mixed_power
#print axioms joint_power
#print axioms catalyst_positive
#print axioms cancel_catalyst
#print axioms overlap_sum
#print axioms sqrt_power
#print axioms slot_power
#print axioms power_test
#print axioms word_power
#print axioms padded_power
#print axioms iid_power_test
end PowerTests
end
