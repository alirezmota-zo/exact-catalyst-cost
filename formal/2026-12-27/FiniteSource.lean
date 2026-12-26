import CatalystBridge

/-!
# Finite-source scalar expansion for Catalyst Cost

The moments are taken under a probability mass function on a finite alphabet.
Only values of the comparator are needed for the sandwich in CatalystBridge.
-/

set_option autoImplicit false
open Filter Topology
noncomputable section
namespace CatalystBridge

theorem exp3_bound {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x^2/2 + x^3/6)| ≤ x^4 := by
  have h := Real.exp_bound hx (show 0 < 4 by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial, ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ x^4)] at h
  exact h.trans (by nlinarith [sq_nonneg (x^2)])

theorem log_remainder {y : ℝ} (hy : 0 ≤ y) :
    |Real.log (1+y) - y| ≤ y^2 := by
  have hu := Real.log_le_sub_one_of_pos (show 0 < 1+y by positivity)
  have hl : y - y^2 ≤ 2*y/(y+2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_nonneg hy 3]
  exact abs_le.mpr ⟨by linarith [hl.trans (Real.le_log_one_add_of_nonneg hy)],
    by linarith [sq_nonneg y]⟩

variable {ι : Type*} [Fintype ι]

structure Source (p X : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  mass : ∑ i, p i = 1
  centered : ∑ i, p i * X i = 0

def mg (p X : ι → ℝ) (t : ℝ) := ∑ i, p i * Real.exp (t * X i)
def mom (p X : ι → ℝ) (k : ℕ) := ∑ i, p i * (X i)^k

variable {p X : ι → ℝ} (h : Source p X)
include h

theorem mg_ge (t : ℝ) : 1 ≤ mg p X t := by
  calc
    1 = ∑ i, (t * (p i * X i) + p i) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, h.centered, h.mass, mul_zero, zero_add]
    _ ≤ mg p X t := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t * X i)) (h.nonneg i)]

theorem mg_le_quadratic {t : ℝ} (ht : ∀ i, |t * X i| ≤ 1) :
    mg p X t - 1 ≤ mom p X 2 * t^2 := by
  calc
    _ = ∑ i, (p i * Real.exp (t * X i) - p i - t * (p i * X i)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h.centered, h.mass,
          mul_zero, sub_zero]
      rfl
    _ ≤ _ := by
      unfold mom
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      have hv := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (ht i))).2
      nlinarith [mul_le_mul_of_nonneg_left hv (h.nonneg i)]

theorem mg_cubic {t : ℝ} (ht : ∀ i, |t * X i| ≤ 1) :
    |(mg p X t - 1) - (mom p X 2 * t^2/2 + mom p X 3 * t^3/6)| ≤ mom p X 4 * t^4 := by
  let f (i : ι) := p i * (Real.exp (t*X i) - (1+t*X i+(t*X i)^2/2+(t*X i)^3/6))
  have hf : ∑ i, f i = (mg p X t - 1) - (mom p X 2 * t^2/2 + mom p X 3 * t^3/6) := by
    calc
      _ = ∑ i, (p i * Real.exp (t * X i) - p i - t * (p i * X i) -
            (p i * (X i)^2 * t^2 / 2 + p i * (X i)^3 * t^3 / 6)) := by
              apply Finset.sum_congr rfl
              intro i _
              unfold f
              ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
          ← Finset.sum_mul, h.mass, mg, mom]
        rw [← Finset.mul_sum, h.centered, mul_zero, sub_zero]
  rw [← hf]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold mom
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  unfold f
  rw [abs_mul, abs_of_nonneg (h.nonneg i)]
  exact (mul_le_mul_of_nonneg_left (exp3_bound (ht i)) (h.nonneg i)).trans_eq (by ring)

theorem log_mg_cubic {t : ℝ} (ht : ∀ i, |t * X i| ≤ 1) :
    |Real.log (mg p X t) - (mom p X 2 * t^2/2 + mom p X 3 * t^3/6)| ≤
      (mom p X 4 + (mom p X 2)^2) * t^4 := by
  have hy := sub_nonneg.mpr (mg_ge h t)
  have hz := log_remainder hy
  rw [show 1 + (mg p X t - 1) = mg p X t by ring] at hz
  refine (abs_sub_le _ (mg p X t - 1) _).trans ?_
  refine (add_le_add (hz.trans (pow_le_pow_left₀ hy (mg_le_quadratic h ht) 2))
      (mg_cubic h ht)).trans_eq ?_
  ring

omit h

/-- A word sampled independently from the same alphabet at each position. -/
def wordMG (p X : ι → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  ∑ w : Fin n → ι, (∏ i, p (w i)) * Real.exp (s * ((∑ i, X (w i)) / root n))

theorem word_product (p X : ι → ℝ) (n : ℕ) (s : ℝ) :
    wordMG p X n s = mg p X (s / root n) ^ n := by
  classical
  have e := Fintype.prod_sum (κ := fun _ : Fin n => ι)
    (fun (_ : Fin n) (i : ι) => p i * Real.exp (s / root n * X i))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  unfold mg wordMG
  rw [e]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
  congr 2
  ring

theorem small_for_all (X : ι → ℝ) {l : ℝ} (hl : 0 < l) :
    ∀ᶠ n in atTop, ∀ s ∈ Set.Icc (l/2) (3*l/2), ∀ i, |s / root n * X i| ≤ 1 := by
  filter_upwards [root_pos, root_top.eventually_ge_atTop (3*l/2 * ∑ i, |X i|)] with n hn hr
  intro s hs i
  have hs0 : 0 ≤ s := by linarith [hs.1]
  rw [abs_mul, abs_div, abs_of_nonneg hs0, abs_of_pos hn, div_mul_eq_mul_div,
    div_le_iff₀ hn, one_mul]
  exact (mul_le_mul hs.2 (Finset.single_le_sum (f := fun j => |X j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)) (abs_nonneg _) (by positivity)).trans hr

/-- Exact scalar comparator, with bₙ = Vl − Dₙ/√n. -/
def exactJ (p X : ι → ℝ) (V l c : ℝ) (D : ℕ → ℝ) (n : ℕ) (s : ℝ) :=
  Real.log (wordMG p X n s) - s * (V*l - D n / root n) -
    (1 - s/(root n * Real.log 2)) * Real.log c

def exactGap (p X : ι → ℝ) (V l c : ℝ) (D : ℕ → ℝ) (n : ℕ) :=
  sInf (exactJ p X V l c D n '' Set.Icc (l/2) (3*l/2))

include h

theorem exact_min {l : ℝ} (hl : 0 < l) (V c : ℝ) (D : ℕ → ℝ) (n : ℕ) :
    ∃ s ∈ Set.Icc (l/2) (3*l/2), exactGap p X V l c D n = exactJ p X V l c D n s ∧
        ∀ t ∈ Set.Icc (l/2) (3*l/2), exactJ p X V l c D n s ≤ exactJ p X V l c D n t := by
  have cont : Continuous (exactJ p X V l c D n) := by
    unfold exactJ
    simp only [word_product, Real.log_pow]
    have a : Continuous (fun s => mg p X (s / root n)) := by
      unfold mg
      fun_prop
    have b := a.log (fun s => ne_of_gt (lt_of_lt_of_le zero_lt_one (mg_ge h (s / root n))))
    exact ((continuous_const.mul b).sub (continuous_id'.mul continuous_const)).sub
      ((continuous_const.sub (continuous_id'.div_const _)).mul continuous_const)
  obtain ⟨s, hs, e⟩ := isCompact_Icc.exists_isMinOn
    (show (Set.Icc (l/2) (3*l/2)).Nonempty from ⟨l, by constructor <;> linarith⟩)
      cont.continuousOn
  refine ⟨s, hs, ?_, fun _ ht => e ht⟩
  apply IsLeast.csInf_eq
  refine ⟨⟨s, hs, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact e ht

theorem finite_comparator {l c : ℝ} (hl : 0 < l)
    (hc : mom p X 2 * l^2 / 2 = -Real.log c) (D : ℕ → ℝ) :
    Comparator (mom p X 2) l (mom p X 3) (Real.log c / Real.log 2) D
      (exactGap p X (mom p X 2) l c D) (exactJ p X (mom p X 2) l c D) := by
  let R := mom p X 4 + (mom p X 2)^2
  have hR : 0 ≤ R := add_nonneg
    (Finset.sum_nonneg fun i _ => mul_nonneg (h.nonneg i) (by positivity)) (sq_nonneg _)
  refine ⟨R * (3*l/2)^4, ?_⟩
  filter_upwards [root_pos, small_for_all X hl] with n hn small
  refine ⟨?_, exact_min h hl _ _ D n⟩
  intro s hs
  have hr : root n ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh : 0 ≤ s := by linarith [hs.1]
  have e : exactJ p X (mom p X 2) l c D n s * root n ^ 2 -
      model (mom p X 2) l (mom p X 3) (Real.log c / Real.log 2) (D n) (root n) s =
      (Real.log (mg p X (s / root n)) -
       (mom p X 2 * (s / root n)^2 / 2 + mom p X 3 * (s / root n)^3 / 6)) * root n ^ 4 := by
    unfold exactJ model
    rw [word_product, Real.log_pow, ← hr, show Real.log c = -(mom p X 2 * l^2 / 2) by linarith]
    field_simp
    ring
  rw [e, abs_mul, abs_of_nonneg (show 0 ≤ root n ^ 4 by positivity)]
  refine (mul_le_mul_of_nonneg_right (log_mg_cubic h (small s hs)) (by positivity : 0 ≤ root n ^ 4)).trans ?_
  rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ hn.ne']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hs.2 4) hR

/-- The finite-product gap and its separation are determined before
any operational feasibility estimates enter. -/
theorem finite_saddle {l c dc κ : ℝ} {D : ℕ → ℝ}
    (hv : 0 < mom p X 2) (hl : 0 < l) (hc : mom p X 2 * l^2 / 2 = -Real.log c)
    (hd : dc = -(Real.log c / Real.log 2) - mom p X 3 * l^2 / 6) (hk : 0 < κ)
    (hsmall : Tendsto (fun n => D n / root n) atTop (𝓝 0))
    (hlarge : Tendsto (fun n => (D n - dc) * root n) atTop atTop) :
    let g := exactGap p X (mom p X 2) l c D
    Tendsto (fun n => g n * root n / (D n - dc)) atTop (𝓝 l) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * g n) atTop atTop ∧ Separated κ g :=
  saddle_limit hv hl hd hk (finite_comparator h hl hc D) hsmall hlarge

/-- The operational estimates in KernelInputs are still required. -/
theorem finite_rank {B c dc κ : ℝ} {D : ℕ → ℝ} {feasible : ℕ → ℕ → Prop}
    (hv : 0 < mom p X 2) (hB : 0 < B)
    (hc : mom p X 2 * (B / mom p X 2)^2 / 2 = -Real.log c)
    (hd : dc = -(Real.log c / Real.log 2) - mom p X 3 * (B / mom p X 2)^2 / 6)
    (hk : 0 < κ)
    (hi : KernelInputs (mom p X 2) κ (exactGap p X (mom p X 2) (B / mom p X 2) c D) feasible)
    (hsmall : Tendsto (fun n => D n / root n) atTop (𝓝 0))
    (hlarge : Tendsto (fun n => (D n - dc) * root n) atTop atTop) :
    Separated κ (exactGap p X (mom p X 2) (B / mom p X 2) c D) ∧
    (∀ᶠ n in atTop, 0 < minimum feasible n ∧ feasible n (minimum feasible n)) ∧
    Tendsto (fun n => logRank (minimum feasible n) * Real.sqrt (D n - dc) / scale n)
      atTop (𝓝 (Real.pi * mom p X 2 / Real.sqrt (2 * B))) :=
  deficit_rank hv hB hd hk (finite_comparator h (div_pos hB hv) hc D) hi hsmall hlarge

#print axioms exp3_bound
#print axioms log_remainder
#print axioms mg_ge
#print axioms mg_le_quadratic
#print axioms mg_cubic
#print axioms log_mg_cubic
#print axioms word_product
#print axioms small_for_all
#print axioms exact_min
#print axioms finite_comparator
#print axioms finite_saddle
#print axioms finite_rank

end CatalystBridge
