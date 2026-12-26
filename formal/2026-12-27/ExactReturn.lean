import PowerTests
import PowerGap

/-! A uniform finite-block necessary condition in the exact-return majorization model. -/
set_option autoImplicit false
open Filter Topology PowerTests
noncomputable section
namespace CatalystBridge
variable {ι : Type*} [Fintype ι] {p : ι → ℝ}

/-- Finite exact-return data with an arbitrary common padded dimension.
The target is uniform on 2^m slots. -/
def Returns (p : ι → ℝ) (c : ℝ) (m n : ℕ) : Prop :=
  ∃ (d : ℕ) (q : Fin d → ℝ), Padded q p n ∧ Feasible q (2^m) c

theorem Returns.test {m n : ℕ} {c : ℝ} (w : Returns p c m n) (h : Law p) :
    PowerCondition p c m n := by
  obtain ⟨d,q,hpad,hf⟩ := w
  intro a ha hb
  have ht := iid_power_test hf hpad (fun i => (h.pos i).le) ha hb
  simpa only [Nat.cast_pow, Nat.cast_ofNat, powerSum] using ht

/-- Both bounds hold for all witnesses, with no convergence premise on the yield. -/
theorem exact_return_necessary (h : Law p) {c : ℝ} (hc : c ∈ Set.Ioo (0:ℝ) 1)
    (m : ℕ → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, Returns p c (m n) n →
      0 ≤ gamma p c m n ∧ crit p c - C / root n ≤ deficit p c m n := by
  obtain ⟨C,hC,ht⟩ := third_order h hc m
  refine ⟨C,hC,?_⟩
  filter_upwards [ht, power_gap h hc m] with n hd hg
  intro w
  exact ⟨hg (w.test h), hd (w.test h)⟩

#print axioms Returns.test
#print axioms exact_return_necessary
end CatalystBridge
