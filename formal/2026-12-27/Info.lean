import FiniteSource
set_option autoImplicit false
open Filter Topology
noncomputable section
namespace CatalystBridge
variable {ι : Type*} [Fintype ι]

/-- Restrict the alphabet to the nonzero Schmidt support. -/
structure Law (p : ι → ℝ) : Prop where
  pos : ∀ i, 0 < p i
  mass : ∑ i, p i = 1
  nonuniform : ∃ i j, p i ≠ p j

def info (p : ι → ℝ) (i : ι) := -Real.log (p i) / Real.log 2
def ent (p : ι → ℝ) := ∑ i, p i * info p i
def centeredInfo (p : ι → ℝ) (i : ι) := info p i - ent p
def varInfo (p : ι → ℝ) := mom p (centeredInfo p) 2
def coeff (p : ι → ℝ) (c : ℝ) := Real.sqrt (2 * varInfo p * Real.log (1 / c))
def crit (p : ι → ℝ) (c : ℝ) := -(Real.log c / Real.log 2) -
  mom p (centeredInfo p) 3 * (coeff p c / varInfo p)^2 / 6
def deficit (p : ι → ℝ) (c : ℝ) (m : ℕ → ℕ) (n : ℕ) :=
  n * ent p + coeff p c * root n - m n
def gamma (p : ι → ℝ) (c : ℝ) (m : ℕ → ℕ) :=
  exactGap p (centeredInfo p) (varInfo p) (coeff p c / varInfo p) c (deficit p c m)

variable {p : ι → ℝ} (h : Law p)
include h

theorem info_source : Source p (centeredInfo p) := by
  refine ⟨fun i => (h.pos i).le, h.mass, ?_⟩
  unfold centeredInfo
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h.mass, one_mul, ent, sub_self]

theorem var_pos : 0 < varInfo p := by
  obtain ⟨i,j,hij⟩ := h.nonuniform
  have hx : ∃ k, centeredInfo p k ≠ 0 := by
    by_contra! he
    have heq := (sub_eq_zero.mp (he i)).trans (sub_eq_zero.mp (he j)).symm
    unfold info at heq
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have he' : Real.log (p i) = Real.log (p j) := by
      field_simp at heq
      linarith
    exact hij (Real.log_injOn_pos (h.pos i) (h.pos j) he')
  obtain ⟨k,hk⟩ := hx
  exact Finset.sum_pos' (fun a _ => mul_nonneg (h.pos a).le (sq_nonneg _))
    ⟨k, Finset.mem_univ k, mul_pos (h.pos k) (sq_pos_of_ne_zero hk)⟩

theorem coeff_spec {c : ℝ} (hc : c ∈ Set.Ioo (0:ℝ) 1) :
    0 < coeff p c ∧ varInfo p * (coeff p c / varInfo p)^2 / 2 = -Real.log c := by
  have hv := var_pos h
  have hl : 0 < Real.log (1/c) := Real.log_pos ((lt_div_iff₀ hc.1).mpr (by linarith [hc.2]))
  unfold coeff
  refine ⟨by positivity, ?_⟩
  rw [div_pow, Real.sq_sqrt (by positivity), one_div, Real.log_inv]
  field_simp

theorem word_information (n : ℕ) (w : Fin n → ι) :
    ∑ i, centeredInfo p (w i) =
      -Real.log (∏ i, p (w i)) / Real.log 2 - n * ent p := by
  rw [Real.log_prod (fun i _ => (h.pos (w i)).ne')]
  simp only [centeredInfo, info, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_neg_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem info_saddle {c κ : ℝ} (hc : c ∈ Set.Ioo (0:ℝ) 1) (hk : 0 < κ) (m : ℕ → ℕ)
    (hs : Tendsto (fun n => deficit p c m n / root n) atTop (𝓝 0))
    (hl : Tendsto (fun n => (deficit p c m n - crit p c) * root n) atTop atTop) :
    Tendsto (fun n => gamma p c m n * root n / (deficit p c m n - crit p c)) atTop
      (𝓝 (coeff p c / varInfo p)) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * gamma p c m n) atTop atTop ∧ Separated κ (gamma p c m) :=
  finite_saddle (info_source h) (var_pos h) (div_pos (coeff_spec h hc).1 (var_pos h))
    (coeff_spec h hc).2 rfl hk hs hl


theorem info_bounded_rank {c κ : ℝ} {feasible : ℕ → ℕ → Prop} (hc : c ∈ Set.Ioo (0:ℝ) 1)
    (hk : 0 < κ) (m : ℕ → ℕ)
    (hi : KernelInputs (varInfo p) κ (gamma p c m) feasible)
    (hb : ∃ U : ℝ, ∀ᶠ n in atTop, |deficit p c m n| ≤ U)
    (hs : crit p c < liminf (deficit p c m) atTop) :
    Separated κ (gamma p c m) ∧
    (∀ᶠ n in atTop, 0 < minimum feasible n ∧ feasible n (minimum feasible n)) ∧
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      a * (n : ℝ) ^ (3 / 4 : ℝ) ≤ logRank (minimum feasible n) ∧
      logRank (minimum feasible n) ≤ b * (n : ℝ) ^ (3 / 4 : ℝ) :=
  bounded_rank (var_pos h) (coeff_spec h hc).1 (dc := crit p c) rfl hk
    (finite_comparator (info_source h) (div_pos (coeff_spec h hc).1 (var_pos h))
      (coeff_spec h hc).2 _) hi hb hs

#print axioms info_source
#print axioms var_pos
#print axioms coeff_spec
#print axioms word_information
#print axioms info_saddle
#print axioms info_bounded_rank

end CatalystBridge
