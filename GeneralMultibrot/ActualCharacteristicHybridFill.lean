/-
The canonical raw characteristic return preserves the actual marked
hybrid filled set. The marked β noncut input is now discharged by the
degree-neutral actual angle-zero cutpoint theorem, together with the
true critical-value phase homeomorphism.
-/
module
public import GeneralMultibrot.ActualLittlePhaseHomeomorph
public import GeneralMultibrot.ActualBetaNoncut
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.ActualBetaNoncut
open GeneralMultibrot.ActualCharacteristicExactFill
open GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualBackwardSectorChain
open GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualCharacteristicHybridFill
set_option maxHeartbeats 1000000

/-- Actual marked phase noncut for a genuine straightening homeomorphism
mapping the trapped critical point to zero and the prescribed phase
vertex to the angle-zero landing. No assumed noncut of the original
little filled set. -/
theorem actual_marked_phase_noncut_of_angle_zero_hybrid {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {c a q β : ℂ} (L : LittleReturn d c n)
    (hU : L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVc : IsPreconnected L.V) (hVb : Bornology.IsBounded L.V)
    (hVf : IsPreconnected L.Vᶜ)
    (hSkip : ∀ z∈L.U,∀ i:ℕ,0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (h0 : (0:ℂ)∈littleFill L)
    (hq : q∈criticalIter d c '' littleFill L)
    (χ : ↥(littleFill L)≃ₜ ↥(filledJuliaSet d a))
    (hχ0 : (χ ⟨0,h0⟩:ℂ)=0)
    (hMark : ∀ z : ↥(littleFill L), (z:ℂ)=(criticalIter d c)^[n-1] q→(χ z:ℂ)=β)
    (hβ : (0:ℝ)∈landingAngles d hd a β) :
    IsPreconnected ((criticalIter d c '' littleFill L) \ {q}) := by
  have h0K : (0:ℂ)∈filledJuliaSet d a := by
    have hh := (χ ⟨0,h0⟩).2
    rwa [hχ0] at hh
  have ha : a∈multibrotSet d := (mem_multibrotSet_iff_bounded d a).2 h0K
  exact actual_marked_phase_noncut_of_hybrid hd hn L hU hVc hVb hVf hSkip h0 hq χ hMark
    (actual_angle_zero_noncut hd ha hβ).isPreconnected

/-- Canonical raw/critical-zero restriction with EXACT old little fill,
from the actual characteristic portrait and the genuine marked
straightening homeomorphism of an already specified renormalization.
Nothing about geometric nesting, old mark noncut or equality of
the new and old little sets is presumed. -/
theorem actual_characteristic_return_preserves_hybrid_fill {d n : ℕ}
    (hd : 2≤d) (hn : 0<n) {c q a β : ℂ} (hc : c∈multibrotSet d)
    {A B H : ℝ} (hAB : A<B) (hB1 : B<A+1) (hH : 0<H)
    (hA : A∈landingAngles d hd c q) (hB : B∈landingAngles d hd c q)
    (hAP : (phaseAngle A)^(d^n)=phaseAngle A)
    (hAM : ∀ k,0<k→(phaseAngle A)^(d^k)=phaseAngle A→n≤k)
    (hFix : orbitPoint d c q n=q) (hRep : 1<‖cycleMultiplier d c q n‖)
    (hcU : c∈connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
      (physicalStrip hd c (1,(A+B)/2)))
    (hEx : ∀ j : ℕ,∀ α∈landingAngles d hd c (orbitPoint d c q j),α∉Ioo A B)
    (hAvoid : ∀ j : ℕ,∀ α∈landingAngles d hd c (orbitPoint d c q j),
      Disjoint (actualClosedRay hd c α (orbitPoint d c q j))
        (connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
          (physicalStrip hd c (1,(A+B)/2))))
    (Lold : LittleReturn d c n)
    (hOldU : Lold.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' Lold.V) 0)
    (hOldVc : IsPreconnected Lold.V) (hOldVb : Bornology.IsBounded Lold.V)
    (hOldVf : IsPreconnected Lold.Vᶜ)
    (hOldSkip : ∀ z∈Lold.U,∀ i:ℕ,0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (hOld0 : (0:ℂ)∈littleFill Lold)
    (hqK1 : q∈criticalIter d c '' littleFill Lold)
    (χ : ↥(littleFill Lold)≃ₜ ↥(filledJuliaSet d a))
    (hχ0 : (χ ⟨0,hOld0⟩:ℂ)=0)
    (hMark : ∀ z : ↥(littleFill Lold), (z:ℂ)=(criticalIter d c)^[n-1] q→(χ z:ℂ)=β)
    (hβ : (0:ℝ)∈landingAngles d hd a β) :
    ∃ V : Set ℂ,∃ L : LittleReturn d c n,
      L.V=(criticalIter d c) ⁻¹' V ∧
      L.U=(criticalIter d c) ⁻¹' backwardSource d c n 0 V q ∧
      L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0 ∧
      Bornology.IsBounded L.V ∧ IsPreconnected L.V ∧ IsPreconnected L.Vᶜ ∧
      (∀ z∈L.U,∀ i:ℕ,0 < i → i < n → (criticalIter d c)^[i] z≠0) ∧
      littleFill L=littleFill Lold :=
  actual_characteristic_return_preserves_little_fill hd hn hc hAB hB1 hH hA hB hAP hAM hFix hRep hcU
    hEx hAvoid Lold hOldU hOldVc hOldVb hOldVf hOldSkip hOld0 hqK1
    (actual_marked_phase_noncut_of_angle_zero_hybrid hd hn Lold hOldU hOldVc hOldVb hOldVf hOldSkip hOld0
      hqK1 χ hχ0 hMark hβ)

end GeneralMultibrot.ActualCharacteristicHybridFill
