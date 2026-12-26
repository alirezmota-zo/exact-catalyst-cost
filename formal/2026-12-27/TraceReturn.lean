import PureDistance
import SchmidtVectors
import OperationalReturn

/-!
# Finite catalyst return with the half trace norm as error

The distance is measured on the system output and its maximally entangled
target. The same catalyst law occurs at the two endpoints of the protocol.
-/
set_option autoImplicit false
noncomputable section
open PowerTests LocalMeasurements Filter CatalystBridge
namespace CatalystTrace

variable {ι : Type*} [Fintype ι] {p : ι → ℝ} {ε : ℝ} {m n : ℕ}

/-- Evaluate the half trace norm in the actual output and target bases. -/
theorem schmidt_distance {d M : ℕ} (t : Fin M ↪ Fin d) (hm : 0 < M)
    (s : Fin d → ℝ) (hs : ∀ i, 0 ≤ s i) (hsum : ∑ i, s i = 1)
    {U V : Fin d → Fin d → ℂ} (hu : BasisChange U) (hv : BasisChange V) :
    CatalystTrace.dist (schmidtTarget t) (schmidtOutput s U V) =
      Real.sqrt (1 - ‖overlap s t U V‖ ^ 2) := by
  rw [distance_eq _ _ (schmidtTarget_norm t hm) (schmidtOutput_norm s hs hsum hu hv),
    schmidt_overlap]

/-- The finite local protocol of OperationalReturn, tested by half trace norm. -/
def TraceReturn (p : ι → ℝ) (ε : ℝ) (m n : ℕ) : Prop :=
  ∃ (d K : ℕ) (q s : Fin d → ℝ) (r : Fin K → ℝ) (t : Fin (2^m) ↪ Fin d)
    (U V : Fin d → Fin d → ℂ),
    Padded q p n ∧ (∀ i, 0 ≤ s i) ∧ (∑ i, s i = 1) ∧
    (∀ j, 0 ≤ r j) ∧ (∑ j, r j = 1) ∧
    Protocol (joint s r) (joint q r) ∧ BasisChange U ∧ BasisChange V ∧
    CatalystTrace.dist (schmidtTarget t) (schmidtOutput s U V) ≤ ε

omit [Fintype ι] in
theorem trace_iff : TraceReturn p ε m n ↔ OperationalReturn p ε m n := by
  constructor
  · rintro ⟨d,K,q,s,r,t,U,V,hp,hs,hsum,hr,hrsum,tree,hu,hv,herr⟩
    rw [schmidt_distance t (by positivity) s hs hsum hu hv] at herr
    exact ⟨d,K,q,s,r,t,U,V,hp,hs,hsum,hr,hrsum,tree,hu,hv,herr⟩
  · rintro ⟨d,K,q,s,r,t,U,V,hp,hs,hsum,hr,hrsum,tree,hu,hv,herr⟩
    refine ⟨d,K,q,s,r,t,U,V,hp,hs,hsum,hr,hrsum,tree,hu,hv,?_⟩
    rwa [schmidt_distance t (by positivity) s hs hsum hu hv]

theorem trace_necessary (h : Law p) (he : ε ∈ Set.Ioo (0:ℝ) 1)
    (m : ℕ → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, TraceReturn p ε (m n) n →
      0 ≤ gamma p (1 - ε^2) m n ∧
      crit p (1 - ε^2) - C / root n ≤ deficit p (1 - ε^2) m n := by
  simpa only [trace_iff] using operational_necessary h he m

#print axioms schmidt_distance
#print axioms trace_iff
#print axioms trace_necessary
end CatalystTrace
end
