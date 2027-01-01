/-
Unconditional equality of two genuine full-target degree-d critical
little fills of the same actual return when the old fill lies in the
new source. The actual physical one-hole harmonic separator is
constructed by the universal end and global cyclic deck proof;
all compactness/fullness/nontriviality inputs are derived.
-/
module
public import GeneralMultibrot.ActualLittleFillProperties
public import GeneralMultibrot.CanonicalSingleHoleSeparator
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualLittleFillEquality
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualLittleFillCanonicalEquality
set_option maxHeartbeats 1000000

/-- The actual new little filled set is exactly the old one, not just a
larger invariant set containing it. All analytic and degree hypotheses
are proved for the true polynomial-like domains, except the explicit
domain component/fullness/critical orbit geometry. -/
theorem actual_little_fill_eq_from_containment {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {c : ℂ} (L₁ L₂ : LittleReturn d c n)
    (hU₁ : L₁.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L₁.V) 0)
    (hU₂ : L₂.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L₂.V) 0)
    (hVc₁ : IsPreconnected L₁.V) (hVc₂ : IsPreconnected L₂.V)
    (hVb₁ : Bornology.IsBounded L₁.V) (hVb₂ : Bornology.IsBounded L₂.V)
    (hVf₁ : IsPreconnected L₁.Vᶜ) (hVf₂ : IsPreconnected L₂.Vᶜ)
    (hSkip₁ : ∀ z∈L₁.U,∀ i:ℕ,0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (hSkip₂ : ∀ z∈L₂.U,∀ i:ℕ,0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (h0 : (0:ℂ)∈littleFill L₁) (hSub : littleFill L₁⊆L₂.U) :
    littleFill L₂=littleFill L₁ := by
  obtain ⟨hKcomp,hKconn,hKfull,hKnon⟩ :=
    actual_little_fill_geometry hd hn L₁ hU₁ hVb₁ hVf₁ hSkip₁ h0
  have hKV : littleFill L₁⊆L₂.V := hSub.trans (subset_closure.trans L₂.closureIn)
  have hVne : L₂.V.Nonempty := ⟨0,hKV h0⟩
  have hVsc := actual_full_target_simplyConnected L₂.Vopen hVc₂ hVb₂ hVf₂ hVne
  obtain ⟨h,hCont,hZero,hOne,hStrict,hLoc⟩ :=
    actual_single_hole_separator L₂.Vopen hVsc hVb₂ hKcomp hKconn hKfull hKnon hKV
  exact actual_old_new_little_fill_eq hd hn L₁ L₂ hU₁ hU₂ hVc₁ hVc₂ hVb₁ hVb₂ hVf₁ hVf₂
    hSkip₁ hSkip₂ h0 hSub ⟨hCont,hZero,hOne,hStrict,hLoc⟩

end GeneralMultibrot.ActualLittleFillCanonicalEquality
