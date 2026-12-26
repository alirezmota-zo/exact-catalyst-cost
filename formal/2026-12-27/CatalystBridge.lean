import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem thm:coupled, finite-block saddle and sharp rank

Real asymptotic implications of the estimates in §§9.2–9.4 of CatalystCost.tex.
The scalar comparator expansion is an input.
-/

set_option autoImplicit false
open Filter Topology

namespace CatalystBridge

noncomputable section
def root (n : ℕ) : ℝ := Real.sqrt (n : ℝ)
def scale (n : ℕ) : ℝ := root n * Real.sqrt (root n)

theorem root_top : Tendsto root atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem root_pos : ∀ᶠ n in atTop, 0 < root n :=
  root_top.eventually (eventually_gt_atTop 0)

/-- The first two terms of the expansion of n Jₙ(s), with r = √n. -/
def model (V l k L D r s : ℝ) : ℝ :=
  V / 2 * ((s - l) * r) ^ 2 + (s * (D + L) + k * s ^ 3 / 6) * r

/-- The linear perturbation after removing the deficit Δ = D − dc. -/
def shift (l k L dc s : ℝ) : ℝ :=
  dc + L + k / 6 * (s ^ 2 + s * l + l ^ 2)

def bound (l k L dc : ℝ) : ℝ := |dc + L| + |k| * l ^ 2

theorem shift_bound {l k L dc s : ℝ}
    (hl : 0 < l) (hs : s ∈ Set.Icc (l / 2) (3 * l / 2)) :
    |shift l k L dc s| ≤ bound l k L dc := by
  obtain ⟨hlo, hhi⟩ := hs
  have hs0 : 0 ≤ s := by linarith
  have hx : 0 ≤ s ^ 2 + s * l + l ^ 2 := by positivity
  have hy : s ^ 2 + s * l + l ^ 2 ≤ 6 * l ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hhi hs0, mul_le_mul_of_nonneg_right hhi hl.le]
  unfold shift bound
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_nonneg hx]
  nlinarith [mul_le_mul_of_nonneg_left hy (abs_nonneg k)]

theorem model_identity {V l k L D dc r s : ℝ} (hc : dc = -L - k * l ^ 2 / 6) :
    model V l k L D r s - l * (D - dc) * r =
      V / 2 * ((s - l) * r) ^ 2 +
        ((s - l) * r) * ((D - dc) + shift l k L dc s) := by
  rw [hc]
  unfold model shift
  ring

theorem quadratic_lower {V x d w W : ℝ} (hV : 0 < V) (hw : |w| ≤ W) :
    -(d ^ 2 + W ^ 2) / V ≤ V / 2 * x ^ 2 + x * (d + w) := by
  have hw2 : w ^ 2 ≤ W ^ 2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg w) hw 2
  apply (div_le_iff₀ hV).mpr
  nlinarith [sq_nonneg (V * x + (d + w)), sq_nonneg (d - w)]

/-- Evaluate the comparator at the trial point λ and at an actual minimizer.
No derivative estimate or convergence rate of the minimizer is required. -/
theorem minimum_error {V l k L D dc r s C : ℝ} {J : ℝ → ℝ}
    (hV : 0 < V) (hl : 0 < l) (hc : dc = -L - k * l ^ 2 / 6)
    (hs : s ∈ Set.Icc (l / 2) (3 * l / 2)) (hmin : J s ≤ J l)
    (hJ : ∀ t ∈ Set.Icc (l / 2) (3 * l / 2),
      |J t * r ^ 2 - model V l k L D r t| ≤ C) :
    |J s * r ^ 2 - l * (D - dc) * r| ≤
      C + ((D - dc) ^ 2 + (bound l k L dc) ^ 2) / V := by
  have hlmem : l ∈ Set.Icc (l / 2) (3 * l / 2) := ⟨by linarith, by linarith⟩
  have hs' := (abs_le.mp (hJ s hs)).1
  have hl' := (abs_le.mp (hJ l hlmem)).2
  have he := model_identity (V := V) (D := D) (r := r) (s := s) hc
  have ht := model_identity (V := V) (D := D) (r := r) (s := l) hc
  simp only [sub_self, zero_mul, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at ht
  have hq := quadratic_lower (x := (s - l) * r) (d := D - dc) hV
    (shift_bound (k := k) (L := L) (dc := dc) hl hs)
  rw [neg_div, ← he] at hq
  have h0 : 0 ≤ ((D - dc) ^ 2 + (bound l k L dc) ^ 2) / V := by positivity
  rw [abs_le]
  constructor
  · linarith only [hs', hq]
  · linarith only [hl', ht, h0, mul_le_mul_of_nonneg_right hmin (sq_nonneg r)]

/-- Extract the relative limit even for oscillating deficits. The denominator
Δ√n must escape to +∞, and Δ/√n must tend to zero. -/
theorem relative_limit {V l C W : ℝ} {d g : ℕ → ℝ}
    (hV : 0 < V) (hsmall : Tendsto (fun n => d n / root n) atTop (𝓝 0))
    (hlarge : Tendsto (fun n => d n * root n) atTop atTop)
    (herr : ∀ᶠ n in atTop,
      |g n * root n ^ 2 - l * d n * root n| ≤ C + (d n ^ 2 + W ^ 2) / V) :
    Tendsto (fun n => g n * root n / d n) atTop (𝓝 l) := by
  let e (n : ℕ) := C / (d n * root n) + (d n / root n + W ^ 2 / (d n * root n)) / V
  have hC : Tendsto (fun n => C / (d n * root n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlarge
  have hW : Tendsto (fun n => W ^ 2 / (d n * root n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlarge
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using hC.add ((hsmall.add hW).div_const V)
  have hpair : ∀ᶠ n in atTop,
      l - e n ≤ g n * root n / d n ∧ g n * root n / d n ≤ l + e n := by
    filter_upwards [root_pos, hlarge.eventually (eventually_gt_atTop 0), herr]
      with n hr hd hg
    have hd' : 0 < d n := pos_of_mul_pos_left hd hr.le
    have h1 : g n * root n / d n - l =
        (g n * root n ^ 2 - l * d n * root n) / (d n * root n) := by
      field_simp
    have h2 : e n * (d n * root n) = C + (d n ^ 2 + W ^ 2) / V := by
      unfold e
      field_simp
    have h3 : |g n * root n / d n - l| ≤ e n := by
      rw [h1, abs_div, abs_of_pos hd, div_le_iff₀ hd, h2]
      exact hg
    rw [abs_le] at h3
    constructor <;> linarith
  have hlo : Tendsto (fun n => l - e n) atTop (𝓝 l) := by
    simpa using (tendsto_const_nhds (x := l)).sub he
  have hhi : Tendsto (fun n => l + e n) atTop (𝓝 l) := by
    simpa using (tendsto_const_nhds (x := l)).add he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (hpair.mono fun _ h => h.1) (hpair.mono fun _ h => h.2)

#print axioms root_top
#print axioms root_pos
#print axioms shift_bound
#print axioms model_identity
#print axioms quadratic_lower
#print axioms minimum_error
#print axioms relative_limit


/-- Uniform expansion on the comparator interval and actual attainment there.
J is the full scalar comparator, L = log₂ c, l = B/V and k = κ₃. -/
def Comparator (V l k L : ℝ) (D g : ℕ → ℝ) (J : ℕ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop,
    (∀ t ∈ Set.Icc (l / 2) (3 * l / 2),
      |J n t * root n ^ 2 - model V l k L (D n) (root n) t| ≤ C) ∧
    ∃ s ∈ Set.Icc (l / 2) (3 * l / 2), g n = J n s ∧
      ∀ t ∈ Set.Icc (l / 2) (3 * l / 2), J n s ≤ J n t

def Separated (κ : ℝ) (g : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < g n) ∧ Tendsto g atTop (𝓝 0) ∧
    Tendsto (fun n => g n * Real.exp (κ * root n)) atTop atTop

theorem exponential_dominates {κ : ℝ} (hκ : 0 < κ) {g : ℕ → ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ) * g n) atTop atTop)
    (hp : ∀ᶠ n in atTop, 0 < g n) :
    Tendsto (fun n => g n * Real.exp (κ * root n)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (h.const_mul_atTop (show 0 < (κ / 2) ^ 2 by positivity))
  filter_upwards [root_pos, hp] with n hr hg
  have hx : 0 ≤ κ * root n / 2 := by positivity
  have hu : κ * root n / 2 ≤ Real.exp (κ * root n / 2) := by
    linarith [Real.add_one_le_exp (κ * root n / 2)]
  have he := pow_le_pow_left₀ hx hu 2
  rw [sq (Real.exp _), ← Real.exp_add, add_halves] at he
  have hroot : root n ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  calc
    (κ / 2) ^ 2 * (n * g n) = g n * (κ * root n / 2) ^ 2 := by
      rw [div_pow (κ * root n), mul_pow, hroot]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he hg.le

/-- §9.4 up to and including the proof of exponential separation.
Δ√n → +∞ already entails eventual Δ > 0. -/
theorem saddle_limit {V l k L dc κ : ℝ} {D g : ℕ → ℝ} {J : ℕ → ℝ → ℝ}
    (hV : 0 < V) (hl : 0 < l) (hc : dc = -L - k * l ^ 2 / 6)
    (hκ : 0 < κ) (hJ : Comparator V l k L D g J)
    (hsmall : Tendsto (fun n => D n / root n) atTop (𝓝 0))
    (hlarge : Tendsto (fun n => (D n - dc) * root n) atTop atTop) :
    Tendsto (fun n => g n * root n / (D n - dc)) atTop (𝓝 l) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * g n) atTop atTop ∧ Separated κ g := by
  let d n := D n - dc
  have hd : ∀ᶠ n in atTop, 0 < d n := by
    filter_upwards [root_pos, hlarge.eventually_gt_atTop 0] with n hr h
    exact pos_of_mul_pos_left h hr.le
  have hc0 : Tendsto (fun n => dc / root n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop root_top
  have hd0 : Tendsto (fun n => d n / root n) atTop (𝓝 0) := by
    simpa [d, sub_div] using hsmall.sub hc0
  obtain ⟨C, hC⟩ := hJ
  have ht : Tendsto (fun n => g n * root n / d n) atTop (𝓝 l) := by
    apply relative_limit (C := C) (W := bound l k L dc) hV hd0 hlarge
    filter_upwards [hC] with n hn
    obtain ⟨hex, s, hs, he, hm⟩ := hn
    rw [he]
    exact minimum_error hV hl hc hs (hm l ⟨by linarith, by linarith⟩) hex
  have hp : ∀ᶠ n in atTop, 0 < g n := by
    filter_upwards [root_pos, hd, ht.eventually (lt_mem_nhds hl)] with n hr hd' hn
    exact pos_of_mul_pos_left ((div_pos_iff_of_pos_right hd').mp hn) hr.le
  have hz : Tendsto g atTop (𝓝 0) := by
    have h := ht.mul hd0
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [root_pos, hd] with n hr hd'
    field_simp
  have hng : Tendsto (fun n : ℕ => (n : ℝ) * g n) atTop atTop := by
    refine (ht.pos_mul_atTop hl hlarge).congr' ?_
    filter_upwards [hd] with n hd'
    have hroot : root n ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
    change g n * root n / d n * (d n * root n) = (n : ℝ) * g n
    field_simp
    nlinarith only [congrArg (fun x => x * g n) hroot]
  exact ⟨ht, hng, hp, hz, exponential_dominates hκ hng hp⟩

/-- Exact conversion between the logarithmic and ordinary gap as the gap
closes. Follows by squeezing between exp(−g) and 1. -/
theorem exp_ratio {g : ℕ → ℝ} (hp : ∀ᶠ n in atTop, 0 < g n)
    (hz : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun n => (1 - Real.exp (-g n)) / g n) atTop (𝓝 1) := by
  have ht : Tendsto (fun n => Real.exp (-g n)) atTop (𝓝 1) := by
    simpa using hz.neg.rexp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [hp] with n hn
    rw [le_div_iff₀ hn]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (g n)) (Real.exp_pos (-g n)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith
  · filter_upwards [hp] with n hn
    rw [div_le_iff₀ hn]
    linarith [Real.add_one_le_exp (-g n)]

theorem scale_eq (n : ℕ) : scale n = (n : ℝ) ^ (3 / 4 : ℝ) := by
  unfold scale root
  simp only [Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ)),
    ← Real.rpow_add' (by positivity : 0 ≤ (n : ℝ)) (by norm_num)]
  norm_num

#print axioms exponential_dominates
#print axioms saddle_limit
#print axioms exp_ratio
#print axioms scale_eq


open scoped ContDiff

def testOp (φ : ℝ → ℝ) : ℝ → ℝ := fun x => φ x + deriv (deriv φ) x

theorem cosine_identity (s m x : ℝ) :
    testOp (fun y => Real.cos (s * (y - m))) x = (1 - s ^ 2) * Real.cos (s * (x - m)) := by
  have ha (y : ℝ) : HasDerivAt (fun z => s * (z - m)) s y := by
    simpa using ((hasDerivAt_id' y).sub_const m).const_mul s
  have hd : deriv (fun y => Real.cos (s * (y - m))) =
      fun y => -Real.sin (s * (y - m)) * s := funext fun y => (ha y).cos.deriv
  unfold testOp
  erw [hd, ((ha x).sin.neg.mul_const s).deriv]
  ring

/-- The compact smooth nonnegative cosine test for any interval shorter than π.
The constants c and U bound φ+φ'' on and off that interval respectively. -/
theorem cosine_test {b : ℝ} (hb : 0 < b) (hbπ : b < Real.pi) :
    ∃ (φ : ℝ → ℝ) (c U : ℝ), ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x, 0 ≤ φ x) ∧ 0 < c ∧ 0 < U ∧
      (∀ x ∈ Set.Icc 0 b, testOp φ x ≤ -c) ∧ (∀ x, testOp φ x ≤ U) := by
  obtain ⟨s, hs, hsb⟩ := exists_between ((lt_div_iff₀ hb).mpr (by simpa : 1 * b < Real.pi))
  have hs0 : 0 < s := by linarith
  have hsb' : b / 2 < Real.pi / 2 / s := by
    rw [lt_div_iff₀ hs0]
    linarith [(lt_div_iff₀ hb).mp hsb]
  obtain ⟨r, hr, hr'⟩ := exists_between hsb'
  let f : ContDiffBump (b / 2) := ⟨r, Real.pi / 2 / s, by linarith, hr'⟩
  let ψ := fun x : ℝ => Real.cos (s * (x - b / 2))
  let φ : ℝ → ℝ := f * ψ
  have hψ {x : ℝ} (h : dist x (b / 2) < f.rOut) : 0 < ψ x := by
    apply Real.cos_pos_of_mem_Ioo
    change dist x (b / 2) < Real.pi / 2 / s at h
    rw [Real.dist_eq, lt_div_iff₀ hs0, mul_comm, ← abs_of_pos hs0, ← abs_mul] at h
    exact abs_lt.mp h
  have hp (x : ℝ) : 0 ≤ φ x := by
    change 0 ≤ f x * ψ x
    rcases lt_or_ge (dist x (b / 2)) f.rOut with h | h
    · exact mul_nonneg f.nonneg (hψ h).le
    · rw [f.zero_of_le_dist h, zero_mul]
  have hsm : ContDiff ℝ ∞ φ :=
    f.contDiff.mul (contDiff_const.mul (contDiff_id.sub contDiff_const)).cos
  have hcp : HasCompactSupport φ := f.hasCompactSupport.mul_right
  have hct : Continuous (testOp φ) := hsm.continuous.add
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hsm).2).2.continuous
  have hneg : ∀ x ∈ Set.Icc 0 b, testOp φ x < 0 := by
    intro x hx
    have hx' : dist x (b / 2) < f.rIn := by
      change dist x (b / 2) < r
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    have he : φ =ᶠ[𝓝 x] ψ := by
      filter_upwards [f.eventuallyEq_one_of_mem_ball (Metric.mem_ball.mpr hx')] with y hy
      change f y * ψ y = ψ y
      rw [show f y = 1 from hy, one_mul]
    have hφ : testOp φ x = testOp ψ x := by
      unfold testOp
      rw [he.eq_of_nhds, he.deriv.deriv_eq]
    rw [hφ, cosine_identity]
    exact mul_neg_of_neg_of_pos (by nlinarith) (hψ (hx'.trans f.rIn_lt_rOut))
  obtain ⟨a, ha, ham⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hb.le) hct.continuousOn
  have hcs : HasCompactSupport (testOp φ) := hcp.add hcp.deriv.deriv
  obtain ⟨U, hU⟩ := (hcs.isCompact_range hct).bddAbove
  refine ⟨φ, -testOp φ a, |U| + 1, hsm, hcp, hp, neg_pos.mpr (hneg a ha),
    by positivity, ?_, ?_⟩
  · intro x hx
    rw [neg_neg]
    exact ham hx
  · intro x
    have hx : testOp φ x ≤ U := hU (Set.mem_range_self x)
    linarith [le_abs_self U]

#print axioms cosine_identity
#print axioms cosine_test


/-- A finite tilted law obeying the Taylor test cannot fit in a short
normalized information interval once a = √n ln 2 is sufficiently large.
The input z is Iᵣ/√n, and the unnormalized tilted weights are wᵢ. -/
theorem finite_obstruction {r : ℕ} {z : Fin r → ℝ} {F : ℝ → ℝ}
    {a l freq ℓ b c U M : ℝ} (hr : 0 < (r : ℝ)) (ha : l < a) (hl : 0 ≤ l)
    (hfreq : 0 < freq) (hfreq1 : freq ≤ 1) (hc : 0 < c) (hU : 0 < U)
    (hM : Real.exp (-M) * (U + c) < c / 2)
    (hwide : l * b + |M| ≤ (b - ℓ) * a)
    (hz : ∀ i, 0 ≤ z i) (hn : ∑ i, Real.exp (-(a * z i)) = 1)
    (hin : ∀ x ∈ Set.Icc 0 b, F x ≤ -c) (hout : ∀ x, F x ≤ U)
    (htest : 0 ≤ ∑ i, Real.exp (-(a - l) * z i) * (F (freq * z i) + c / 2)) :
    ℓ < freq * Real.log r / a := by
  by_contra! hs
  rw [div_le_iff₀ (hl.trans_lt ha)] at hs
  let w i := Real.exp (-(a - l) * z i)
  have hw : 1 ≤ ∑ i, w i := by
    rw [← hn]
    refine Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr ?_
    nlinarith [mul_nonneg hl (hz i)]
  have hbound (i : Fin r) :
      w i * (F (freq * z i) + c) ≤ Real.exp (-M) / r * (U + c) := by
    rcases le_or_gt (freq * z i) b with hi | hi
    · have h := hin _ ⟨mul_nonneg hfreq.le (hz i), hi⟩
      exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (show F (freq * z i) + c ≤ 0 by linarith)).trans (by positivity)
    · have hm : freq * M ≤ |M| := by
        exact (mul_le_mul_of_nonneg_left (le_abs_self M) hfreq.le).trans
          (mul_le_of_le_one_left (abs_nonneg M) hfreq1)
      have hex : -(a - l) * z i ≤ -M - Real.log r := by
        apply le_of_mul_le_mul_left _ hfreq
        nlinarith only [hm, hs, hwide, mul_le_mul_of_nonneg_left hi.le (sub_nonneg.mpr ha.le)]
      have hwi : w i ≤ Real.exp (-M) / r := by
        simpa only [Real.exp_sub, Real.exp_log hr] using Real.exp_le_exp.mpr hex
      exact (mul_le_mul_of_nonneg_left (add_le_add_left (hout _) c)
        (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_right hwi (by positivity))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hbound i)
  have hrhs : (∑ _ : Fin r, Real.exp (-M) / r * (U + c)) = Real.exp (-M) * (U + c) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [hrhs] at hsum
  have hsplit : (∑ i, w i * (F (freq * z i) + c)) =
      (∑ i, w i * (F (freq * z i) + c / 2)) + (∑ i, w i) * (c / 2) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hsplit] at hsum
  change 0 ≤ ∑ i, w i * (F (freq * z i) + c / 2) at htest
  linarith only [htest, hsum, hM, mul_le_mul_of_nonneg_right hw hc.le]

def rate (n : ℕ) : ℝ := root n * Real.log 2
def logRank (r : ℕ) : ℝ := Real.log r / Real.log 2
def width (freq : ℕ → ℝ) (n r : ℕ) : ℝ := freq n * Real.log r / rate n

theorem rate_top : Tendsto rate atTop atTop :=
  root_top.atTop_mul_const (Real.log_pos (by norm_num : (1 : ℝ) < 2))

/-- Analytic input from §9.2, at the Taylor inequality before tail truncation.
Positive feasible ranks index the exact witnesses. The same Λ works for all
tests. No bound on the rank is assumed. -/
def TiltTests (feasible : ℕ → ℕ → Prop) (freq : ℕ → ℝ) : Prop :=
  ∃ Λ : ℝ, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∀ x, 0 ≤ φ x) → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ r : ℕ, 0 < r → feasible n r →
    ∃ (l : ℝ) (z : Fin r → ℝ), 0 ≤ l ∧ l ≤ Λ ∧ (∀ i, 0 ≤ z i) ∧
      (∑ i, Real.exp (-(rate n * z i))) = 1 ∧
      0 ≤ ∑ i, Real.exp (-(rate n - l) * z i) * (testOp φ (freq n * z i) + ε)

/-- The sharp lower bound from finite Taylor tests, without weak extraction. -/
theorem lower_rank {feasible : ℕ → ℕ → Prop} {freq : ℕ → ℝ}
    (ht : TiltTests feasible freq) (hp : ∀ᶠ n in atTop, 0 < freq n)
    (hz : Tendsto freq atTop (𝓝 0)) {ℓ : ℝ} (hℓ : ℓ < Real.pi) :
    ∀ᶠ n in atTop, ∀ r : ℕ, 0 < r → feasible n r → ℓ < width freq n r := by
  obtain ⟨Λ, ht⟩ := ht
  obtain ⟨b, hb, hbπ⟩ := exists_between (max_lt hℓ Real.pi_pos)
  have hb0 := (max_lt_iff.mp hb).2
  obtain ⟨φ, c, U, hsm, hcp, hpos, hc, hU, hin, hout⟩ := cosine_test hb0 hbπ
  let M := -Real.log (c / 4 / (U + c))
  have hM : Real.exp (-M) * (U + c) < c / 2 := by
    unfold M
    rw [neg_neg, Real.exp_log (by positivity), div_mul_cancel₀ _ (by positivity)]
    linarith
  have hbig := rate_top.const_mul_atTop (sub_pos.mpr (max_lt_iff.mp hb).1)
  filter_upwards [ht φ hsm hcp hpos (c / 2) (half_pos hc), hp,
    hz.eventually (gt_mem_nhds zero_lt_one), rate_top.eventually_gt_atTop Λ,
    hbig.eventually_ge_atTop (Λ * b + |M|)] with n htest hfreq hfreq1 ha hw
  intro r hr hf
  obtain ⟨l, z, hl, hl', hz', hn, htest'⟩ := htest r hr hf
  have hwide : l * b + |M| ≤ (b - ℓ) * rate n :=
    (add_le_add_left (mul_le_mul_of_nonneg_right hl' hb0.le) _).trans hw
  exact finite_obstruction (by exact_mod_cast hr) (hl'.trans_lt ha) hl hfreq
    hfreq1.le hc hU hM hwide hz' hn hin hout htest'

#print axioms finite_obstruction
#print axioms rate_top
#print axioms lower_rank


def gap (g : ℕ → ℝ) (n : ℕ) : ℝ := 1 - Real.exp (-g n)
def frequency (V : ℝ) (g : ℕ → ℝ) (n : ℕ) : ℝ := Real.sqrt (2 * gap g n / V)

theorem gap_pos {g : ℕ → ℝ} (hp : ∀ᶠ n in atTop, 0 < g n) :
    ∀ᶠ n in atTop, 0 < gap g n ∧ gap g n < 1 := by
  filter_upwards [hp] with n hn
  unfold gap
  exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hn)),
    sub_lt_self _ (Real.exp_pos _)⟩

theorem frequency_limits {V : ℝ} {g : ℕ → ℝ} (hV : 0 < V)
    (hp : ∀ᶠ n in atTop, 0 < g n) (hz : Tendsto g atTop (𝓝 0)) :
    (∀ᶠ n in atTop, 0 < frequency V g n) ∧ Tendsto (frequency V g) atTop (𝓝 0) := by
  constructor
  · filter_upwards [gap_pos hp] with n hn
    unfold frequency
    have h := hn.1
    positivity
  · have hgap : Tendsto (gap g) atTop (𝓝 0) := by
      unfold gap; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hz.neg.rexp
    unfold frequency; simpa using (((tendsto_const_nhds (x := (2 : ℝ))).mul hgap).div_const V).sqrt

/-- The exponentially small uniform comparator error suffices to transfer
the relative gap to the spike saddle. -/
theorem spike_transfer {κ : ℝ} {g G : ℕ → ℝ} (hs : Separated κ g)
    (he : ∃ C : ℝ, ∀ᶠ n in atTop, |G n - g n| ≤ C * Real.exp (-(κ * root n))) :
    Separated κ G ∧ Tendsto (fun n => gap G n / gap g n) atTop (𝓝 1) ∧
      Tendsto (fun n => gap G n * Real.exp (κ * root n)) atTop atTop := by
  obtain ⟨C, hC⟩ := he
  obtain ⟨hp, hz, ht⟩ := hs
  have hc : Tendsto (fun n => C / (g n * Real.exp (κ * root n))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hrel : Tendsto (fun n => G n / g n) atTop (𝓝 1) := by
    have hpair : ∀ᶠ n in atTop, |G n / g n - 1| ≤ C / (g n * Real.exp (κ * root n)) := by
      filter_upwards [hp, hC] with n hn he'
      rw [Real.exp_neg, ← div_eq_mul_inv] at he'
      rw [div_sub_one hn.ne', abs_div, abs_of_pos hn, div_le_iff₀ hn]
      exact he'.trans_eq (by field_simp)
    have hlo := (tendsto_const_nhds (x := (1 : ℝ))).sub hc
    have hhi := (tendsto_const_nhds (x := (1 : ℝ))).add hc
    rw [sub_zero] at hlo
    rw [add_zero] at hhi
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    · filter_upwards [hpair] with n hn
      linarith [(abs_le.mp hn).1]
    · filter_upwards [hpair] with n hn
      linarith [(abs_le.mp hn).2]
  have hG : ∀ᶠ n in atTop, 0 < G n := by
    filter_upwards [hp, hrel.eventually (lt_mem_nhds zero_lt_one)] with n hn h
    exact (div_pos_iff_of_pos_right hn).mp h
  have hG0 : Tendsto G atTop (𝓝 0) := by
    have h := hrel.mul hz
    rw [mul_zero] at h
    exact h.congr' (hp.mono fun n hn => div_mul_cancel₀ _ hn.ne')
  have hGt : Tendsto (fun n => G n * Real.exp (κ * root n)) atTop atTop := by
    refine (hrel.pos_mul_atTop zero_lt_one ht).congr' ?_
    filter_upwards [hp] with n hn
    field_simp
  have hGR : Tendsto (fun n => gap G n / G n) atTop (𝓝 1) := exp_ratio hG hG0
  have hgR : Tendsto (fun n => gap g n / g n) atTop (𝓝 1) := exp_ratio hp hz
  refine ⟨⟨hG, hG0, hGt⟩, ?_, ?_⟩
  · have h := (hGR.mul hrel).div hgR one_ne_zero
    rw [mul_one, div_one] at h
    refine h.congr' ?_
    filter_upwards [hp, hG, gap_pos hp] with n hn hN hgap
    simp only [Pi.div_apply]
    have hg := hgap.1
    field_simp
  · refine (hGR.pos_mul_atTop zero_lt_one hGt).congr' ?_
    filter_upwards [hG] with n hn
    field_simp

/-- Logarithmic overhead from the exact integer budget at the end of §9.3.
Here N is n, d is the spike gap, A is π/√(2α/V), and t = aₙ L. -/
theorem lift_log {N d A t r : ℝ}
    (hN : 1 ≤ N) (hd : 0 < d) (hd1 : d ≤ 1) (hA : 0 < A) (hAN : A ≤ N)
    (ht : 0 ≤ t) (hr : 0 < r)
    (hb : r ≤ (N ^ 10 / d ^ 8) * Real.exp t +
      (⌈(A / Real.sqrt d) / (d ^ 2 / N ^ 3)⌉₊ : ℝ)) :
    Real.log r ≤ Real.log 3 + 10 * Real.log N - 8 * Real.log d + t := by
  have hN0 : 0 < N := by linarith
  have hL : A / Real.sqrt d ≤ N / d := by
    have hds : d ≤ Real.sqrt d := Real.le_sqrt_of_sq_le (by nlinarith)
    exact div_le_div₀ hN0.le hAN hd hds
  have hscale : (A / Real.sqrt d) / (d ^ 2 / N ^ 3) ≤ N ^ 10 / d ^ 8 := by
    calc
      _ ≤ (N / d) / (d ^ 2 / N ^ 3) := div_le_div_of_nonneg_right hL (by positivity)
      _ = N ^ 4 / d ^ 3 := by field_simp
      _ ≤ N ^ 10 / d ^ 8 := div_le_div₀
        (by positivity) (pow_le_pow_right₀ hN (by decide)) (by positivity)
        (pow_le_pow_of_le_one hd.le hd1 (by decide))
  have hP : 1 ≤ N ^ 10 / d ^ 8 := by
    apply one_le_div (by positivity) |>.mpr
    exact (pow_le_one₀ hd.le hd1).trans (one_le_pow₀ hN)
  have he := le_mul_of_one_le_right (by positivity : 0 ≤ N ^ 10 / d ^ 8)
    (Real.one_le_exp_iff.mpr ht)
  have hc := Nat.ceil_lt_add_one (show 0 ≤ (A / Real.sqrt d) / (d ^ 2 / N ^ 3) by positivity)
  have hh : r ≤ 3 * (N ^ 10 / d ^ 8) * Real.exp t := by linarith
  have hg := Real.log_le_log hr hh
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at hg
  norm_num at hg
  linarith

#print axioms gap_pos
#print axioms frequency_limits
#print axioms spike_transfer
#print axioms lift_log


/-- §9.3 input before taking limits. Parameter t is 1/√α > 1, so
L = A/√d with A = π t / √(2/V). The two terms are the multiplicity
budget P exp(a L) and the number of bins. -/
def Lift (V : ℝ) (G : ℕ → ℝ) (feasible : ℕ → ℕ → Prop) : Prop :=
  ∀ t : ℝ, 1 < t → ∀ᶠ n in atTop, ∃ r : ℕ, 0 < r ∧ feasible n r ∧
    let A := Real.pi * t / Real.sqrt (2 / V)
    let L := A / Real.sqrt (gap G n)
    (r : ℝ) ≤ ((n : ℝ) ^ 10 / gap G n ^ 8) * Real.exp (rate n * L) +
      (⌈L / (gap G n ^ 2 / (n : ℝ) ^ 3)⌉₊ : ℝ)

theorem lift_overhead {n r : ℕ} {A d κ : ℝ}
    (hN : 1 ≤ (n : ℝ)) (hd : 0 < d) (hd1 : d ≤ 1) (hA : 0 < A) (hAN : A ≤ n)
    (hr : 0 < r) (he : 1 ≤ d * Real.exp (κ * root n))
    (hb : (r : ℝ) ≤ ((n : ℝ) ^ 10 / d ^ 8) * Real.exp (rate n * (A / Real.sqrt d)) +
      (⌈(A / Real.sqrt d) / (d ^ 2 / (n : ℝ) ^ 3)⌉₊ : ℝ)) :
    Real.log r ≤ (22 + 8 * κ) * root n + rate n * (A / Real.sqrt d) := by
  have hR : 1 ≤ root n := Real.one_le_sqrt.mpr hN
  have hR0 : 0 < root n := by linarith
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < rate n := mul_pos hR0 h2
  have hl := lift_log hN hd hd1 hA hAN (by positivity) (by exact_mod_cast hr) hb
  have hnlog : Real.log n ≤ 2 * root n := by
    have hroot : root n ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
    rw [← hroot, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos hR0]
  have hdl := Real.log_nonneg he
  rw [Real.log_mul hd.ne' (Real.exp_pos _).ne', Real.log_exp] at hdl
  linarith only [hl, hnlog, hdl, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3), hR]

theorem frequency_eq {V : ℝ} (hV : 0 < V) (g : ℕ → ℝ) (n : ℕ) :
    frequency V g n = Real.sqrt (2 / V) * Real.sqrt (gap g n) := by
  unfold frequency
  rw [mul_div_right_comm, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / V)]

theorem upper_rank {V κ : ℝ} {g G : ℕ → ℝ} {feasible : ℕ → ℕ → Prop}
    (hV : 0 < V) (hs : Separated κ g)
    (he : ∃ C : ℝ, ∀ᶠ n in atTop, |G n - g n| ≤ C * Real.exp (-(κ * root n)))
    (hlift : Lift V G feasible) {ℓ : ℝ} (hℓ : Real.pi < ℓ) :
    ∀ᶠ n in atTop, ∃ r : ℕ, 0 < r ∧ feasible n r ∧ width (frequency V g) n r < ℓ := by
  have hπ := Real.pi_pos
  obtain ⟨t, ht, ht'⟩ := exists_between ((lt_div_iff₀ hπ).mpr (by simpa : 1 * Real.pi < ℓ))
  let A := Real.pi * t / Real.sqrt (2 / V)
  have ht0 : 0 < t := by linarith
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨hG, hratio, hlarge⟩ := spike_transfer hs he
  obtain ⟨hp, hz⟩ := frequency_limits hV hs.1 hs.2.1
  have hlim : Tendsto (fun n => (22 + 8 * κ) / Real.log 2 * frequency V g n +
      Real.pi * t / Real.sqrt (gap G n / gap g n)) atTop (𝓝 (Real.pi * t)) := by
    have hh := ((tendsto_const_nhds (x := (22 + 8 * κ) / Real.log 2)).mul hz).add
      ((tendsto_const_nhds (x := Real.pi * t)).div hratio.sqrt (by norm_num))
    simpa only [Pi.div_apply, mul_zero, zero_add, Real.sqrt_one, div_one] using hh
  have hlt : Real.pi * t < ℓ := by linarith [(lt_div_iff₀ hπ).mp ht']
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hlift t ht, gap_pos hG.1, hlarge.eventually_ge_atTop 1,
    hn.eventually_ge_atTop 1, hn.eventually_ge_atTop A, root_pos, hp, gap_pos hs.1,
    hlim.eventually (gt_mem_nhds hlt)] with n h hf hd h1 hN hr hfreq hg hlim'
  obtain ⟨r, hr', hfeas, hb⟩ := h
  refine ⟨r, hr', hfeas, lt_of_le_of_lt ?_ hlim'⟩
  have hlog := lift_overhead h1 hf.1 hf.2.le hA hN hr' hd hb
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < rate n := mul_pos hr h2
  unfold width
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hfreq.le) ha.le).trans_eq ?_
  rw [frequency_eq hV, Real.sqrt_div hf.1.le]
  have hf' := hf.1
  have hg' := hg.1
  unfold A rate
  field_simp

open Classical in
/-- The true minimum is taken over positive integral feasible ranks.
The fallback 0 is unused on the eventual feasibility set. -/
def minimum (feasible : ℕ → ℕ → Prop) (n : ℕ) : ℕ :=
  if h : ∃ r : ℕ, 0 < r ∧ feasible n r then Nat.find h else 0

theorem minimum_spec {feasible : ℕ → ℕ → Prop} {n r : ℕ} (hr : 0 < r) (hf : feasible n r) :
    0 < minimum feasible n ∧ feasible n (minimum feasible n) ∧ minimum feasible n ≤ r := by
  classical
  have h : ∃ r : ℕ, 0 < r ∧ feasible n r := ⟨r, hr, hf⟩
  rw [minimum, dite_eq_left h]
  exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, Nat.find_min' h ⟨hr, hf⟩⟩

/-- Inputs to the analytic-to-rank step. A proof of these facts from the
physical approximation problem is external to this module. -/
def KernelInputs (V κ : ℝ) (g : ℕ → ℝ) (feasible : ℕ → ℕ → Prop) : Prop :=
  Separated κ g → TiltTests feasible (frequency V g) ∧
    ∃ G : ℕ → ℝ, (∃ C : ℝ, ∀ᶠ n in atTop, |G n - g n| ≤ C * Real.exp (-(κ * root n))) ∧
      Lift V G feasible

theorem sharp_width {V κ : ℝ} {g : ℕ → ℝ} {feasible : ℕ → ℕ → Prop}
    (hV : 0 < V) (hs : Separated κ g) (hk : KernelInputs V κ g feasible) :
    (∀ᶠ n in atTop, 0 < minimum feasible n ∧ feasible n (minimum feasible n)) ∧
    Tendsto (fun n => width (frequency V g) n (minimum feasible n)) atTop (𝓝 Real.pi) := by
  obtain ⟨ht, G, he, hlift⟩ := hk hs
  obtain ⟨hp, hz⟩ := frequency_limits hV hs.1 hs.2.1
  have hu {ℓ : ℝ} (hℓ : Real.pi < ℓ) := upper_rank hV hs he hlift hℓ
  have hmin : ∀ᶠ n in atTop, 0 < minimum feasible n ∧ feasible n (minimum feasible n) := by
    filter_upwards [hu (show Real.pi < Real.pi + 1 by linarith)] with n hn
    obtain ⟨r, hr, hf, _⟩ := hn
    exact ⟨(minimum_spec hr hf).1, (minimum_spec hr hf).2.1⟩
  refine ⟨hmin, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro ℓ hℓ
    filter_upwards [hmin, lower_rank ht hp hz hℓ] with n hm hl
    exact hl _ hm.1 hm.2
  · intro ℓ hℓ
    filter_upwards [hu hℓ, hp, rate_top.eventually_gt_atTop 0] with n hn hω ha
    obtain ⟨r, hr, hf, hh⟩ := hn
    have hm := minimum_spec hr hf
    have hlog := Real.log_le_log (show 0 < (minimum feasible n : ℝ) by exact_mod_cast hm.1)
      (show (minimum feasible n : ℝ) ≤ r by exact_mod_cast hm.2.2)
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog hω.le) ha.le) hh

#print axioms lift_overhead
#print axioms frequency_eq
#print axioms upper_rank
#print axioms minimum_spec
#print axioms sharp_width


/-- Theorem thm:coupled, first rank formula, normalized by multiplying
log₂ R* by √Γ/√n. -/
theorem sharp_rank {V κ : ℝ} {g : ℕ → ℝ} {feasible : ℕ → ℕ → Prop}
    (hV : 0 < V) (hs : Separated κ g) (hk : KernelInputs V κ g feasible) :
    (∀ᶠ n in atTop, 0 < minimum feasible n ∧ feasible n (minimum feasible n)) ∧
    Tendsto (fun n => logRank (minimum feasible n) * Real.sqrt (g n) / root n)
      atTop (𝓝 (Real.pi * Real.sqrt (V / 2))) := by
  obtain ⟨hm, ht⟩ := sharp_width hV hs hk
  have hr : Tendsto (fun n => gap g n / g n) atTop (𝓝 1) := exp_ratio hs.1 hs.2.1
  have hi := ht.div ((hr.sqrt).const_mul (Real.sqrt (2 / V))) (by positivity)
  have hconst : Real.pi / (Real.sqrt (2 / V) * Real.sqrt 1) =
      Real.pi * Real.sqrt (V / 2) := by
    rw [Real.sqrt_one, mul_one, div_eq_mul_inv, ← Real.sqrt_inv, inv_div]
  rw [hconst] at hi
  refine ⟨hm, hi.congr' ?_⟩
  filter_upwards [root_pos, hs.1, gap_pos hs.1] with n hn hg hd
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd' := hd.1
  simp only [Pi.div_apply, width, frequency_eq hV, Real.sqrt_div hd'.le, rate, logRank]
  field_simp

/-- Theorem thm:coupled, second rank formula, including eventual strict
positivity, exponential separation and feasibility for prescribed targets. -/
theorem deficit_rank {V B k L dc κ : ℝ} {D g : ℕ → ℝ} {J : ℕ → ℝ → ℝ}
    {feasible : ℕ → ℕ → Prop}
    (hV : 0 < V) (hB : 0 < B) (hc : dc = -L - k * (B / V) ^ 2 / 6)
    (hκ : 0 < κ) (hJ : Comparator V (B / V) k L D g J)
    (hk : KernelInputs V κ g feasible)
    (hsmall : Tendsto (fun n => D n / root n) atTop (𝓝 0))
    (hlarge : Tendsto (fun n => (D n - dc) * root n) atTop atTop) :
    Separated κ g ∧
    (∀ᶠ n in atTop, 0 < minimum feasible n ∧ feasible n (minimum feasible n)) ∧
    Tendsto (fun n => logRank (minimum feasible n) * Real.sqrt (D n - dc) / scale n)
      atTop (𝓝 (Real.pi * V / Real.sqrt (2 * B))) := by
  obtain ⟨hrel, _, hs⟩ := saddle_limit hV (div_pos hB hV) hc hκ hJ hsmall hlarge
  obtain ⟨hm, ht⟩ := sharp_rank hV hs hk
  have hi := ht.div hrel.sqrt (by positivity)
  have heq : Real.pi * Real.sqrt (V / 2) / Real.sqrt (B / V) =
      Real.pi * V / Real.sqrt (2 * B) := by
    rw [Real.sqrt_div hV.le, Real.sqrt_div hB.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
    rw [Real.sq_sqrt hV.le]
  rw [heq] at hi
  refine ⟨hs, hm, hi.congr' ?_⟩
  filter_upwards [root_pos, hs.1, hlarge.eventually_gt_atTop 0] with n hn hg hd
  have hd' : 0 < D n - dc := pos_of_mul_pos_left hd hn.le
  simp only [Pi.div_apply, Real.sqrt_div (mul_pos hg hn).le, Real.sqrt_mul hg.le, scale]
  field_simp

/-- Strict liminf separation supplies an actual uniform positive margin.
The bound on D supplies both the liminf side condition and D = o(√n). -/
theorem bounded_limits {D : ℕ → ℝ} {dc : ℝ}
    (hb : ∃ U : ℝ, ∀ᶠ n in atTop, |D n| ≤ U)
    (hs : dc < liminf D atTop) :
    Tendsto (fun n => D n / root n) atTop (𝓝 0) ∧
    Tendsto (fun n => (D n - dc) * root n) atTop atTop ∧
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ n in atTop, a ≤ D n - dc ∧ D n - dc ≤ b := by
  obtain ⟨U, hU⟩ := hb
  have hlo : IsBoundedUnder (· ≥ ·) atTop D :=
    ⟨-U, hU.mono fun _ hu => (abs_le.mp hu).1⟩
  obtain ⟨c, hc, hc'⟩ := exists_between hs
  have ht := eventually_lt_of_lt_liminf hc' hlo
  have h1 : Tendsto (fun n => -U / root n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop root_top
  have h2 : Tendsto (fun n => U / root n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop root_top
  refine ⟨?_, ?_, c - dc, |U - dc| + 1, sub_pos.mpr hc, by positivity, ?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
    · filter_upwards [root_pos, hU] with n hn hu
      exact div_le_div_of_nonneg_right (abs_le.mp hu).1 hn.le
    · filter_upwards [root_pos, hU] with n hn hu
      exact div_le_div_of_nonneg_right (abs_le.mp hu).2 hn.le
  · apply tendsto_atTop_mono' _ _ (root_top.const_mul_atTop (sub_pos.mpr hc))
    filter_upwards [root_pos, ht] with n hn h
    exact mul_le_mul_of_nonneg_right (show c - dc ≤ D n - dc by linarith) hn.le
  · filter_upwards [hU, ht] with n hn ht'
    constructor <;> linarith [(abs_le.mp hn).2, le_abs_self (U - dc)]

#print axioms sharp_rank
#print axioms deficit_rank
#print axioms bounded_limits


/-- Bounded-deficit consequence of thm:coupled. The two-sided constants
bound the binary logarithm of the least feasible rank, not the rank. -/
theorem bounded_rank {V B k L dc κ : ℝ} {D g : ℕ → ℝ} {J : ℕ → ℝ → ℝ}
    {feasible : ℕ → ℕ → Prop}
    (hV : 0 < V) (hB : 0 < B) (hc : dc = -L - k * (B / V) ^ 2 / 6)
    (hκ : 0 < κ) (hJ : Comparator V (B / V) k L D g J)
    (hk : KernelInputs V κ g feasible)
    (hb : ∃ U : ℝ, ∀ᶠ n in atTop, |D n| ≤ U)
    (hs : dc < liminf D atTop) :
    Separated κ g ∧
    (∀ᶠ n in atTop, 0 < minimum feasible n ∧ feasible n (minimum feasible n)) ∧
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      a * (n : ℝ) ^ (3 / 4 : ℝ) ≤ logRank (minimum feasible n) ∧
      logRank (minimum feasible n) ≤ b * (n : ℝ) ^ (3 / 4 : ℝ) := by
  obtain ⟨h0, hlarge, u, v, hu, hv, huv⟩ := bounded_limits hb hs
  obtain ⟨hsep, hmin, ht⟩ := deficit_rank hV hB hc hκ hJ hk h0 hlarge
  let A := Real.pi * V / Real.sqrt (2 * B)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨hsep, hmin, A / 2 / Real.sqrt v, (2 * A) / Real.sqrt u,
    by positivity, by positivity, ?_⟩
  filter_upwards [root_pos, huv, ht.eventually (lt_mem_nhds (half_lt_self hA)),
    ht.eventually (gt_mem_nhds (show A < 2 * A by linarith))] with n hr hd hlo hhi
  have hscale : 0 < scale n := by unfold scale; positivity
  rw [lt_div_iff₀ hscale] at hlo
  rw [div_lt_iff₀ hscale] at hhi
  have hlog : 0 < logRank (minimum feasible n) :=
    pos_of_mul_pos_left ((mul_pos (half_pos hA) hscale).trans hlo) (Real.sqrt_nonneg _)
  rw [← scale_eq]
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact hlo.le.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd.2) hlog.le)
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd.1) hlog.le).trans hhi.le

#print axioms bounded_rank

end
end CatalystBridge
