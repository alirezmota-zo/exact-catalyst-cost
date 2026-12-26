import SchmidtOverlap
import ExactReturn

/-!
# Exact catalyst return from finite local Kraus trees

The pure-state error is expressed as √(1 − |overlap|²). Only the final
spectrum factors with the initial catalyst. Intermediate measurements may
act on system and catalyst jointly within each laboratory.
-/
set_option autoImplicit false
noncomputable section
open Finset PowerTests LocalMeasurements Filter
namespace CatalystBridge

variable {ι : Type*} [Fintype ι] {p : ι → ℝ} {ε : ℝ} {m n : ℕ}

/-- Padded iid input, joint local protocol, arbitrary output Schmidt bases
relative to the target, and the same pure catalyst in the final product.
The two finite dimensions and the number of rounds are unbounded. -/
def OperationalReturn (p : ι → ℝ) (ε : ℝ) (m n : ℕ) : Prop :=
  ∃ (d K : ℕ) (q s : Fin d → ℝ) (r : Fin K → ℝ) (t : Fin (2^m) ↪ Fin d)
    (U V : Fin d → Fin d → ℂ),
    Padded q p n ∧ (∀ i, 0 ≤ s i) ∧ (∑ i, s i = 1) ∧
    (∀ j, 0 ≤ r j) ∧ (∑ j, r j = 1) ∧
    Protocol (joint s r) (joint q r) ∧ BasisChange U ∧ BasisChange V ∧
    Real.sqrt (1 - ‖overlap s t U V‖^2) ≤ ε

theorem fidelity_threshold (he : ε ∈ Set.Ioo (0:ℝ) 1) :
    1 - ε^2 ∈ Set.Ioo (0:ℝ) 1 := by
  obtain ⟨hp,hb⟩ := he
  constructor <;> nlinarith

theorem amplitude_fidelity {z : ℂ} (hz : Real.sqrt (1 - ‖z‖^2) ≤ ε) :
    1 - ε^2 ≤ ‖z‖^2 := by
  have hb := pow_le_pow_left₀ (Real.sqrt_nonneg _) hz 2
  by_cases h : 0 ≤ 1 - ‖z‖^2
  · rw [Real.sq_sqrt h] at hb
    linarith
  · linarith [sq_nonneg ε]

/-- Neither a doubly stochastic matrix nor a Schmidt-aligned output is
an assumption of the finite tree model. -/
theorem OperationalReturn.returns (op : OperationalReturn p ε m n)
    (h : Law p) (he : ε ∈ Set.Ioo (0:ℝ) 1) : Returns p (1 - ε^2) m n := by
  obtain ⟨d,K,q,s,r,t,U,V,hpad,hs,_hs1,hr,hr1,tree,hu,hv,heps⟩ := op
  have hm : 0 < 2^m := by positivity
  obtain ⟨e,hal⟩ := aligned_slots s t hm hu hv
  have hq : ∀ i, 0 ≤ q i := by
    obtain ⟨f,hf,hz⟩ := hpad
    intro i
    by_cases hi : i ∈ Set.range f
    · obtain ⟨w,rfl⟩ := hi
      rw [hf]
      exact prod_nonneg fun _ _ => (h.pos _).le
    · exact le_of_eq (hz i hi).symm
  exact ⟨d,q,hpad,hm,(fidelity_threshold he).1.le,hq,s,K,r,e,hs,hr,hr1,
    tree.mix,(amplitude_fidelity heps).trans hal⟩

theorem OperationalReturn.test (op : OperationalReturn p ε m n)
    (h : Law p) (he : ε ∈ Set.Ioo (0:ℝ) 1) :
    PowerCondition p (1 - ε^2) m n :=
  (op.returns h he).test h

/-- The constants are independent of the tree, catalyst dimension, output
bases and padding. The yield sequence is fixed before the constant. -/
theorem operational_necessary (h : Law p) (he : ε ∈ Set.Ioo (0:ℝ) 1)
    (m : ℕ → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, OperationalReturn p ε (m n) n →
      0 ≤ gamma p (1 - ε^2) m n ∧
      crit p (1 - ε^2) - C / root n ≤ deficit p (1 - ε^2) m n := by
  obtain ⟨C,hC,ht⟩ := exact_return_necessary h (fidelity_threshold he) m
  refine ⟨C,hC,?_⟩
  filter_upwards [ht] with n hn
  exact fun op => hn (op.returns h he)

#print axioms fidelity_threshold
#print axioms amplitude_fidelity
#print axioms OperationalReturn.returns
#print axioms OperationalReturn.test
#print axioms operational_necessary
end CatalystBridge
end
