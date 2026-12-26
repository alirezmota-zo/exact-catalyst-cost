import Info

/-! Information power sums, exact saddle nonnegativity and the third-order necessity bound. -/
set_option autoImplicit false
open Filter Topology
noncomputable section
namespace CatalystBridge
variable {ι : Type*} [Fintype ι]

def orderAt (n : ℕ) (s : ℝ) := 1 - s / (root n * Real.log 2)
def powerSum (p : ι → ℝ) (a : ℝ) := ∑ i, p i ^ a
def PowerCondition (p : ι → ℝ) (c : ℝ) (m n : ℕ) : Prop :=
  ∀ a : ℝ, 1 / 2 < a → a < 1 → c^a * ((2:ℝ)^m)^(1-a) ≤ (powerSum p a)^n

theorem order_range {l : ℝ} (hl : 0 < l) :
    ∀ᶠ n in atTop, ∀ s ∈ Set.Icc (l/2) (3*l/2), 1/2 < orderAt n s ∧ orderAt n s < 1 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [root_pos, root_top.eventually_gt_atTop (3*l/Real.log 2)] with n hn hb
  have he := (div_lt_iff₀ h2).mp hb
  intro s hs
  have hu : s / (root n * Real.log 2) < 1/2 :=
    (div_lt_iff₀ (by positivity)).mpr (by linarith [hs.2])
  have hd : 0 < s / (root n * Real.log 2) :=
    div_pos (by linarith [hs.1]) (by positivity)
  unfold orderAt
  constructor <;> linarith

variable {p : ι → ℝ} (h : Law p)
include h

theorem powerSum_pos (a : ℝ) : 0 < powerSum p a := by
  obtain ⟨i,j,_⟩ := h.nonuniform
  exact Finset.sum_pos' (fun k _ => (Real.rpow_pos_of_pos (h.pos k) a).le)
    ⟨i, Finset.mem_univ i, Real.rpow_pos_of_pos (h.pos i) a⟩

theorem mg_power (n : ℕ) (s : ℝ) :
    mg p (centeredInfo p) (s / root n) =
    powerSum p (orderAt n s) * Real.exp (-(s / root n) * ent p) := by
  unfold mg powerSum
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have he : Real.exp (Real.log (p i)) = p i := Real.exp_log (h.pos i)
  rw [Real.rpow_def_of_pos (h.pos i), ← Real.exp_add]
  conv_lhs => lhs; rw [← he]
  rw [← Real.exp_add]
  congr 1
  unfold centeredInfo info orderAt
  ring

theorem comparator_identity {c : ℝ} (hc : c ∈ Set.Ioo (0:ℝ) 1) (m : ℕ → ℕ)
    {n : ℕ} (hn : 0 < root n) (s : ℝ) :
    exactJ p (centeredInfo p) (varInfo p) (coeff p c / varInfo p) c (deficit p c m) n s =
    Real.log ((powerSum p (orderAt n s))^n) -
      Real.log (c^(orderAt n s) * ((2:ℝ)^(m n))^(1-orderAt n s)) := by
  have hv := var_pos h
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp := powerSum_pos h (orderAt n s)
  have hc' := hc.1
  unfold exactJ
  rw [word_product, mg_power h, Real.log_pow,
    Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow,
    Real.log_mul (Real.rpow_pos_of_pos hc' _).ne' (by positivity),
    Real.log_rpow hc', Real.log_rpow (by positivity), Real.log_pow]
  unfold deficit orderAt
  field_simp
  ring

/-- Uniformly for every feasible block once its power tests are known. -/
theorem power_gap {c : ℝ} (hc : c ∈ Set.Ioo (0:ℝ) 1) (m : ℕ → ℕ) :
    ∀ᶠ n in atTop, PowerCondition p c (m n) n → 0 ≤ gamma p c m n := by
  have hl := div_pos (coeff_spec h hc).1 (var_pos h)
  filter_upwards [root_pos, order_range hl] with n hn ho
  intro ht
  obtain ⟨s, hs, e, _⟩ := exact_min (info_source h) hl (varInfo p) c (deficit p c m) n
  have ha := ho s hs
  unfold gamma
  rw [e, comparator_identity h hc m hn]
  have hc' := hc.1
  exact sub_nonneg.mpr (Real.log_le_log (by positivity) (ht _ ha.1 ha.2))


/-- Necessity at the fixed saddle l, with no condition on the deficit sequence. -/
theorem third_order {c : ℝ} (hc : c ∈ Set.Ioo (0:ℝ) 1) (m : ℕ → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, PowerCondition p c (m n) n →
      crit p c - C / root n ≤ deficit p c m n := by
  let l := coeff p c / varInfo p
  have hl : 0 < l := div_pos (coeff_spec h hc).1 (var_pos h)
  have hs : l ∈ Set.Icc (l/2) (3*l/2) := ⟨by linarith, by linarith⟩
  obtain ⟨C, hC⟩ := finite_comparator (info_source h) hl (coeff_spec h hc).2 (deficit p c m)
  refine ⟨|C| / l, by positivity, ?_⟩
  filter_upwards [root_pos, power_gap h hc m, hC] with n hn hg he
  intro ht
  obtain ⟨hu, s, _, e, hm⟩ := he
  have hmin := hg ht
  change 0 ≤ exactGap p (centeredInfo p) (mom p (centeredInfo p) 2) l c (deficit p c m) n at hmin
  rw [e] at hmin
  have hz := mul_nonneg (hmin.trans (hm l hs)) (sq_nonneg (root n))
  have hb := (abs_le.mp (hu l hs)).2
  have hm' : model (mom p (centeredInfo p) 2) l (mom p (centeredInfo p) 3)
      (Real.log c / Real.log 2) (deficit p c m n) (root n) l =
      (deficit p c m n - crit p c) * (l * root n) := by
    unfold model crit l
    ring
  rw [hm'] at hb
  rw [sub_le_comm, le_div_iff₀ hn, le_div_iff₀ hl]
  linarith [le_abs_self C]

#print axioms order_range
#print axioms powerSum_pos
#print axioms mg_power
#print axioms comparator_identity
#print axioms power_gap
#print axioms third_order

end CatalystBridge
