/- The true first beta window is an outside attachment of the whole
normalized satellite bush, not simply an arbitrary angle sector.
The old critical-value orbit stays in that bush, so every inverse
sheet of this exact window is regular. -/
module
public import GeneralMultibrot.ActualDLModelFatChain
public import GeneralMultibrot.ActualDLFullInverseMarkerSectors
@[expose] public section
noncomputable section
open Set Function Filter Topology
open GeneralMultibrot.ActualDLModelFatChain GeneralMultibrot.ActualDLModelPhaseCriticalGap
open GeneralMultibrot.ActualDLNormalizedThinBush GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDLFullInverseMarkerSectors GeneralMultibrot.ActualDLStageGeometry
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualRawPhaseCapture GeneralMultibrot.RationalRayLanding GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualFixedSectorComplements
namespace GeneralMultibrot.ActualDLFatBaseOutsideSector
set_option maxHeartbeats 1600000

/-- Exact normalized first outside sector, immediate from the actual
noncritical-phase exclusion and the true one-point beta-chain contact. -/
theorem actual_base_beta_sector_outside_whole_bush {d q:ℕ}(hd:2≤d)(hq:2≤q)
    {c a β x:ℂ}(hc:c∈multibrotSet d)(ha:ExactPeriodicPoint d c a 1)
    (hRep:1<‖cycleMultiplier d c a 1‖)
    (L:LittleReturn d c q)(hU:L.U=connectedComponentIn (((criticalIter d c)^[q])⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V)(hVb:Bornology.IsBounded L.V)(hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀k:ℕ,0<k→k<q→(criticalIter d c)^[k] z≠0)
    (h0:(0:ℂ)∈littleFill L)
    {A B:ℝ}(G:Level (n:=q) hd c a A B (criticalIter d c ''littleFill L))
    (hAP:(phaseAngle A)^(d^q)=phaseAngle A)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→q≤k)
    {C D:ℝ}(hC0:C<0)(hD0:0<D)(hCrit:NextGap (landingAngles d hd c a) C D)
    (hD1:D<C+1)(hZero:(0:ℂ)∈inside hd c a C D)
    (hxF:criticalIter d c x=a)(hxne:x≠a)(hxK:x∈littleFill L)
    (hL:C/(d:ℝ)∈landingAngles d hd c x)(hR:D/(d:ℝ)∈landingAngles d hd c x)
    (hWin:(closure (inside hd c x (C/d) (D/d))∩filledJuliaSet d c)⊆
        closure (inside hd c a C D)∩filledJuliaSet d c)
    (hContact:littleFill L∩(closure (inside hd c x (C/d) (D/d))∩filledJuliaSet d c)={x})
    (hBeta:β∈inside hd c x (C/d) (D/d)):
    let E:=⋃i:Fin q,(criticalIter d c)^[i.val] ''littleFill L
    ∃P:RaySector hd c,P.x=x∧P.A=C/d∧P.B=D/d∧P.A<0∧0<P.B∧β∈P.reg∧
      P.x∈E∧Disjoint E P.reg∧closure P.reg∩E={x}∧∀j:ℕ,(criticalIter d c)^[j] c≠P.x:=by
  let f:=criticalIter d c
  let K:=littleFill L
  let E:=⋃i:Fin q,f^[i.val] ''K
  have hFix:f a=a:=by simpa only[orbitPoint,iterate_one] using ha.periodic.2
  have haK:a∈K:=by
    have hFull:=actual_first_phase_fill_full_preimage hd (by omega:0<q) L hU h0
    change a∈littleFill L
    rw[←hFull];change f a∈f ''K;rw[hFix];exact G.oldPoint
  have hOther:=actual_model_other_phase_avoids_critical_gap (B:=B) hc hq ha hRep G.gap.1 hAP hAM hCrit hD1 hZero
    L hU hVc hVb hVf hSkip h0 haK
  have hdR:0<(d:ℝ):=by positivity
  have hd1:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
  have hLR:C/(d:ℝ)<D/(d:ℝ):=(div_lt_div_iff_of_pos_right hdR).2 (by linarith)
  have hR1:D/(d:ℝ)<C/(d:ℝ)+1:=by
    have hW:(D-C)/(d:ℝ)<1:=(div_lt_one hdR).2 (by linarith)
    rw[sub_div] at hW;linarith
  let P:RaySector hd c:=⟨x,C/d,D/d,hLR,hR1,hL,hR⟩
  have hEG:E⊆filledJuliaSet d c:=by
    intro z hz
    obtain ⟨i,⟨v,hv,rfl⟩⟩:=mem_iUnion.1 hz
    exact littleCycle_subset_filled (by omega:0<q) L (mem_littleCycle.2 ⟨i.val,i.isLt,v,hv,rfl⟩)
  have haNo:a∉closure P.reg∩filledJuliaSet d c:=by
    intro he
    exact hxne (mem_singleton_iff.1 (hContact ▸ (show a∈K∩(closure P.reg∩filledJuliaSet d c) from ⟨haK,he⟩))).symm
  have hPCl:E∩closure P.reg={x}:=by
    refine subset_antisymm ?_ ?_
    · intro z hz
      obtain ⟨i,hi⟩:=mem_iUnion.1 hz.1
      have hW:z∈closure P.reg∩filledJuliaSet d c:=⟨hz.2,hEG hz.1⟩
      by_cases h:i.val=0
      · rw[h,iterate_zero,image_id] at hi
        exact hContact ▸ (show z∈K∩(closure P.reg∩filledJuliaSet d c) from ⟨hi,hW⟩)
      · have hzNe:z≠a:=fun he=>haNo (he ▸ hW)
        exact False.elim (disjoint_left.1 (hOther i.val (Nat.pos_of_ne_zero h) i.isLt)
          ⟨hi,hzNe⟩ (hWin hW).1)
    · intro z hz
      have he:z=x:=mem_singleton_iff.1 hz
      subst z
      refine ⟨mem_iUnion.2 ⟨⟨0,by omega⟩,?_⟩,(hContact.symm ▸ mem_singleton x).2.1⟩
      simpa only[iterate_zero,image_id] using hxK
  have hxE:x∈E:=(hPCl.symm ▸ mem_singleton x).1
  have hPD:Disjoint E P.reg:=by
    refine disjoint_left.2 (fun z hz hzR=>P.x_not_mem ?_)
    have he:z=x:=mem_singleton_iff.1 (hPCl ▸ (show z∈E∩closure P.reg from ⟨hz,subset_closure hzR⟩))
    change x∈P.reg
    exact he ▸ hzR
  have hReg:∀j:ℕ,f^[j] c≠x:=by
    intro j he
    have hh:f (f^[j] c)=a:=he.symm ▸ hxF
    rw[←iterate_succ_apply' f j c] at hh
    exact G.avoidOrbit (j+1) hh
  exact ⟨P,rfl,rfl,rfl,div_neg_of_neg_of_pos hC0 hdR,div_pos hD0 hdR,hBeta,hxE,hPD,
    by rw[inter_comm,hPCl],hReg⟩

end GeneralMultibrot.ActualDLFatBaseOutsideSector
