/-
The complete actual inverse-petal family of a selected thin
obstacle, in the same normalized Context. Regular model sample
points are chosen inside the actual nontrivial connected target
petals by finite critical-value avoidance. The relative cardinal
bound r*d^s is intrinsic; no absolute-period exponent enters.
-/
module
public import GeneralMultibrot.ActualDLContextPeriodicPhaseData
public import GeneralMultibrot.ActualDLThinInversePetalFamily
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLContextPeriodicPhaseData
open GeneralMultibrot.ActualDLThinInversePetalFamily GeneralMultibrot.ActualDLPreimageAttachment
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualDLContextThinInversePetals
set_option maxHeartbeats 1600000

theorem actual_context_thin_inverse_petals {d p q s r n m:ℕ}{hd:2≤d}{c a y:ℂ}
    (C:Context d p q hd c a)
    {W:Set ℂ}(hWK:W⊆C.K)
    (B:Fin r→Set ℂ)
    (hB:∀i,IsCompact (B i)∧IsConnected (B i)∧IsPreconnected (B i)ᶜ∧(B i).Nontrivial∧
      B i⊆filledJuliaSet d c∧AttachedMarked hd c y (B i))
    (hReg:∀j:ℕ,(criticalIter d c)^[j] c≠y)(hN:0<n)(hPer:ExactPeriodicPoint d c y m)
    (hMu:cycleMultiplier d c y m≠0){A:ℝ}(hA:A∈landingAngles d hd c y)(hAP:(phaseAngle A)^(d^n)=phaseAngle A)
    (hWComp:∀z∈W,W=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'(⋃i,B i)) z):
    ∃ι:Type,∃hι:Finite ι,∃I:ι→Fin r,∃U:ι→Set ℂ,
      Nat.card ι≤r*d^s∧W=⋃i:ι,U i∧
      ∀i:ι,U i⊆W∧IsCompact (U i)∧IsConnected (U i)∧IsPreconnected (U i)ᶜ∧
        (U i).Nontrivial∧U i⊆filledJuliaSet d c∧AttachedMarked hd c y (U i)∧
        (((criticalIter d c)^[p*s]) ''U i=B (I i))∧
        ∀z∈U i,U i=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'B (I i)) z:=by
  classical
  obtain ⟨_,_,hInv,hConj,_⟩:=actual_context_periodic_phase_data C
  have hCv:(criticalValueSet d a s).Finite:=(Set.finite_Icc 1 s).image _
  have hMark(i:Fin r):∃w∈B i,C.H w∉criticalValueSet d a s:=by
    have hC:=C.H.isPreconnected_image.mpr ((hB i).2.1.isPreconnected)
    have hNon: (C.H ''B i).Nontrivial:=(hB i).2.2.2.1.image C.H.injective
    obtain ⟨z,hz,hzReg⟩:=(hC.infinite_of_nontrivial hNon).exists_notMem_finite hCv
    obtain ⟨w,hw,rfl⟩:=hz
    exact ⟨w,hw,hzReg⟩
  choose mark hmark hmarkReg using hMark
  exact actual_thin_inverse_petal_family hd C.hp C.hc hWK C.H.injective.injOn hInv hConj B mark hmark hmarkReg
    hB hReg hN hPer hMu hA hAP hWComp

end GeneralMultibrot.ActualDLContextThinInversePetals
