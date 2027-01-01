/-
Actual complete thin inverse flower in the old positive-residue
context, with both true neighbouring physical fat petals on
distinct actual marked attachment sides. All required physical
component and conjugacy facts derive from the chosen Context.
-/
module
public import GeneralMultibrot.ActualDLContextPeriodicPhaseData
public import GeneralMultibrot.ActualDLPhysicalThinObstacle
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLContextPeriodicPhaseData
open GeneralMultibrot.ActualDLPhysicalThinObstacle GeneralMultibrot.ActualDLPhysicalFatWindowContacts
open GeneralMultibrot.ActualDLPreimageAttachment GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualDLContextPhysicalThinObstacle
set_option maxHeartbeats 1800000

theorem actual_context_thin_obstacle {d p q s n m:ℕ}{hd:2≤d}{c a y:ℂ}
    (C:Context d p q hd c a)
    {Q E R₀ Rminus Rplus:Set ℂ}
    (hQK:Q⊆C.K)(hQC:IsCompact Q)(hQp:IsConnected Q)(hQf:IsPreconnected Qᶜ)(hQn:Q.Nontrivial)
    (hQA:AttachedMarked hd c y Q)(hReg:∀j:ℕ,(criticalIter d c)^[j] c≠y)
    (hN:0<n)(hPer:ExactPeriodicPoint d c y m)(hMu:cycleMultiplier d c y m≠0)
    {A:ℝ}(hA:A∈landingAngles d hd c y)(hAP:(phaseAngle A)^(d^n)=phaseAngle A)
    (hER:E⊆R₀)(hRn:E.Nontrivial)(hRG:E⊆filledJuliaSet d a)
    (hRcomp:∀w∈E,E=connectedComponentIn (((criticalIter d a)^[s])⁻¹'(C.H ''Q)) w)
    (hR0G:R₀⊆filledJuliaSet d a)(hRminusG:Rminus⊆filledJuliaSet d a)(hRplusG:Rplus⊆filledJuliaSet d a)
    (hR0c:IsCompact R₀)(hR0p:IsConnected R₀)
    (hRminusc:IsCompact Rminus)(hRminusp:IsConnected Rminus)
    (hRplusc:IsCompact Rplus)(hRplusp:IsConnected Rplus)
    {u v:ℂ}(hRminus:Rminus∩R₀={u})(hRplus:Rplus∩R₀={v})
    (S' T':RaySector hd a)(hNe:S'.x≠T'.x)(hS':S'.x∈E)(hT':T'.x∈E)
    (hMinus:Rminus⊆S'.reg)(hPlus:Rplus⊆T'.reg)
    (hDS':Disjoint E S'.reg)(hDT':Disjoint E T'.reg)
    (hCS':closure S'.reg∩E={S'.x})(hCT':closure T'.reg∩E={T'.x}):
    let W:=C.H.symm ''E
    let Z₀:=C.H.symm ''R₀
    let Zminus:=C.H.symm ''Rminus
    let Zplus:=C.H.symm ''Rplus
    W⊆Z₀∧W⊆C.K∧C.H ''W=E∧IsCompact W∧IsConnected W∧IsPreconnected Wᶜ∧W.Nontrivial∧
      AttachedMarked hd c y W∧(∀z∈W,W=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'Q) z)∧
      ∃S T:RaySector hd c,S.x≠T.x∧S.x∈W∧T.x∈W∧Zminus⊆S.reg∧Zplus⊆T.reg∧
        Disjoint W S.reg∧Disjoint W T.reg∧closure S.reg∩W={S.x}∧closure T.reg∩W={T.x}∧
        Disjoint Zminus W∧Disjoint Zplus W:=by
  obtain ⟨hKc,hKG,hInv,hConj,hOld⟩:=actual_context_periodic_phase_data C
  obtain ⟨hR0C,hR0P⟩:=actual_context_pullback_compact_connected C hR0G hR0c hR0p
  have hRmP: IsConnected (C.K∩C.H⁻¹'Rminus):=(actual_context_pullback_compact_connected C hRminusG hRminusc hRminusp).2
  have hRpP: IsConnected (C.K∩C.H⁻¹'Rplus):=(actual_context_pullback_compact_connected C hRplusG hRplusc hRplusp).2
  obtain ⟨hWZ,hWImg,hWc,hWp,hWf,hWn,hWA,hWcomp,hSides⟩:=
    actual_physical_thin_obstacle hd C.hc C.ha hKc hKG hQK hQC hQp hQf hQn hQA hReg hN hPer hMu hA hAP
      C.H.continuous.continuousOn C.H.injective.injOn C.Himg hInv hConj (hOld s)
      hER hRn hRG hRcomp hR0G hRminusG hRplusG hR0C hR0P hRmP hRpP hRminus hRplus
      S' T' hNe hS' hT' hMinus hPlus hDS' hDT' hCS' hCT'
  have hW:C.H.symm ''E=C.K∩C.H⁻¹'E:=actual_context_model_subset C hRG
  have h0:C.H.symm ''R₀=C.K∩C.H⁻¹'R₀:=actual_context_model_subset C hR0G
  have h1:C.H.symm ''Rminus=C.K∩C.H⁻¹'Rminus:=actual_context_model_subset C hRminusG
  have h2:C.H.symm ''Rplus=C.K∩C.H⁻¹'Rplus:=actual_context_model_subset C hRplusG
  dsimp only
  rw[hW,h0,h1,h2]
  exact ⟨hWZ,inter_subset_left,hWImg,hWc,hWp,hWf,hWn,hWA,hWcomp,hSides⟩

end GeneralMultibrot.ActualDLContextPhysicalThinObstacle
