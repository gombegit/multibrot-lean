/- All actual normalized beta windows needed for the H4 physical
reference. In addition to open nesting and regularity, the first
window is an actual single-contact outside sector of the ENTIRE
fine flower. The zero-bin marker of every inflated flower is a
true noncut point of its full connected inverse component. -/
module
public import GeneralMultibrot.ActualDLModelFatChainStrong
public import GeneralMultibrot.ActualDLNormalizedZeroBushNoncut
public import GeneralMultibrot.ActualDLFatBaseOutsideSector
@[expose] public section
open Set Function Topology Complex Bornology Filter
open GeneralMultibrot
open GeneralMultibrot.ActualDLModelFatChain GeneralMultibrot.ActualDLNormalizedZeroBushNoncut
open GeneralMultibrot.ActualDLFatBaseOutsideSector GeneralMultibrot.ActualDLStageGeometry
open GeneralMultibrot.ActualDLModelPhaseCriticalGap GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDLActualTree GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.CutTopology GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDLPhysicalFatComponents
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.ActualRawPhaseCapture
open GeneralMultibrot.RepellingLandingMotion
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2500000

theorem actual_H4_model_reference_windows {d q:ℕ}(hd:2 ≤ d)(hq:2≤q){a α β:ℂ}
    (ha:a∈RepellingInfinite d)(hα:criticalIter d a α=α)
    (hβ:criticalIter d a β=β)(hβ0:(0:ℝ)∈landingAngles d hd a β)(hβne:β≠α)
    (P:MarkedReturnData d q a)
    {A B:ℝ}(G:Level (n:=q) hd a α A B (criticalIter d a ''littleFill P.L))
    (hAP:(phaseAngle A)^(d^q)=phaseAngle A)(hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→q≤k):
    let Bush:=⋃i:Fin q,(criticalIter d a)^[i.val] ''littleFill P.L
    ∃C D:ℝ,∃V:ℕ→RaySector hd a,C<0∧0<D∧(V 0).x=α∧
      (∀t,(V t).A=C/(d:ℝ)^t)∧(∀t,(V t).B=D/(d:ℝ)^t)∧
      (∀t,criticalIter d a (V (t+1)).x=(V t).x)∧
      (∀t,β∈(V t).reg)∧(∀t,(V t).x≠a)∧(∀t,a∉(V t).reg)∧
      (∀t,(V t).reg⊆(V 0).reg)∧(∀t,0<t→(V t).reg⊆(V 1).reg)∧
      (V 1).x∈Bush∧Disjoint Bush (V 1).reg∧closure (V 1).reg∩Bush={(V 1).x}∧
      (∀s:ℕ,(V (s+1)).x∈connectedComponentIn (((criticalIter d a)^[s])⁻¹'Bush) α∧
        IsPreconnected (connectedComponentIn (((criticalIter d a)^[s])⁻¹'Bush) α\{(V (s+1)).x}))∧
      ∃H:ℂ→ℂ,∃R:ℕ→Set ℂ,
        (∀t,R t=H^[t] ''littleFill P.L)∧(∀t,(V t).x=H^[t] α)∧
        ExactPeriodicPoint d a α 1∧1<‖cycleMultiplier d a α 1‖∧α∈littleFill P.L∧
        H α=(V 1).x∧criticalIter d a (V 1).x=α∧(V 1).x≠α∧(V 1).x∈littleFill P.L∧
        NextGap (landingAngles d hd a α) C D∧D<C+1∧(0:ℂ)∈(V 0).reg∧
        (∀t,IsCompact (R t)∧IsConnected (R t)∧IsPreconnected (R t)ᶜ∧(R t).Nontrivial)∧
        (∀t,R t∩R (t+1)={(V (t+1)).x})∧
        (∀s t,s+2≤t→Disjoint (R s) (R t))∧
        (∀t,criticalIter d a '' R (t+1)=R t)∧
        (∀t,0<t→∀i:Fin q,Disjoint (R t) (G.W i))∧
        (∀t,R t⊆Tree G 1 0 (filledJuliaSet d a))∧
        β∈Tree G 1 0 (filledJuliaSet d a)∧
        (∀i:Fin q,((criticalIter d a)^[i.val] ''littleFill P.L)⊆Tree G 1 0 (filledJuliaSet d a))∧
        (∀t m,t≤m→∀z∈R t,R t=connectedComponentIn (((criticalIter d a)^[m])⁻¹'((criticalIter d a)^[m-t] ''littleFill P.L)) z)∧
        (∀t,closure (V (t+1)).reg∩filledJuliaSet d a⊆closure (V t).reg∩filledJuliaSet d a)∧
        (∀s t,t≤s→R s⊆closure (V t).reg∩filledJuliaSet d a)∧
        (∀t,R t∩(closure (V (t+1)).reg∩filledJuliaSet d a)={(V (t+1)).x})∧
        (∀s t,s+2≤t→Disjoint (R s) (closure (V t).reg∩filledJuliaSet d a))∧
        (∀t,0<t→Bush∩R t⊆{(V t).x})∧
        (∀t,a∉R t)∧(∀t,(V t).x≠(V (t+1)).x):=by
  let g:=criticalIter d a
  let L:=P.L
  let Bush:=⋃i:Fin q,g^[i.val] ''littleFill L
  have hαP:IsPeriodicPt g 1 α:=by
    change g^[1] α=α
    rw [iterate_one]
    exact hα
  have hαEx:ExactPeriodicPoint d a α 1:=⟨one_pos,le_antisymm (hαP.minimalPeriod_le one_pos) (hαP.minimalPeriod_pos one_pos)⟩
  have hRep:1<‖cycleMultiplier d a α 1‖:=ha.2.1 α 1 hαEx.periodic
  have hcS:a∈inside hd a α A B:=by
    have hAL:Tendsto (fun t=>physicalStrip hd a (t,A)) (𝓝[>] 0) (𝓝 α):=by simp only [physicalStrip_eq_angle_ray];exact G.gap.1
    have hBL:Tendsto (fun t=>physicalStrip hd a (t,B)) (𝓝[>] 0) (𝓝 α):=by simp only [physicalStrip_eq_angle_ray];exact G.gap.2.1
    have hLine:=actual_closed_pair_line hd ha.1 hAL hBL
    rcases CutTopology.closure_comp hLine.1 _ (G.closed_capture G.critical) with h|h
    · exact h
    · have he:a=α:=mem_singleton_iff.1 (hLine.2 ▸ (show a∈filledJuliaSet d a∩cut hd a α A B from ⟨G.global G.critical,h⟩))
      exact False.elim (G.avoidOrbit 0 he)
  obtain ⟨C,D,x,H,hC,hD,hCrit,hD1,hZero,hβC,hxF,hxne,hxK,hHx,hData⟩:=
    actual_normalized_fat_chain_strong hd hq ha.1 hαEx hRep hβ hβne hβ0 L P.component P.connected P.bounded P.full P.skip P.zero G hcS hAP hAM
  obtain ⟨hR,hTouch,hDis,hRstep,hPos,hFat,hβFat,hPetals,hComp,hAngles,hβV,hNest,hWin,hContact,hSep,hBush,hRc,hStep,hNe,V,hV,hOpen,hOpen1⟩:=hData
  let R:ℕ→Set ℂ:=fun t=>H^[t] ''littleFill L
  have hαK:α∈littleFill L:=by
    have hFull:=actual_first_phase_fill_full_preimage hd (by omega:0<q) L P.component P.zero
    rw [←hFull]
    change g α∈g ''littleFill L
    rw [show g α=α from hα]
    exact G.oldPoint
  have hV0:(V 0).x=α:=by simpa only [iterate_zero,id_eq] using (hV 0).1
  have hV1:(V 1).x=x:=by simpa only [iterate_one,hHx] using (hV 1).1
  have hVStep:∀t,g (V (t+1)).x=(V t).x:=fun t=>by rw [(hV (t+1)).1,(hV t).1];exact hStep t
  have hVα:∀t,β∈(V t).reg:=by intro t;simpa only [RaySector.reg,(hV t).1,(hV t).2.1,(hV t).2.2] using hβV t
  have hVNo:∀t,(V t).x≠a:=by
    have hF:∀t,g^[t] (V t).x=α:=by
      intro t;induction t with
      | zero=>simpa only [iterate_zero,id_eq] using hV0
      | succ t ih=>rw [iterate_succ_apply,hVStep t,ih]
    intro t he
    have hf:=hF t
    rw [he] at hf
    exact G.avoidOrbit t hf
  have hOther:=actual_model_other_phase_avoids_critical_gap (B:=B) ha.1 hq hαEx hRep G.gap.1 hAP hAM hCrit hD1 hZero
    L P.component P.connected P.bounded P.full P.skip P.zero hαK
  have hcCf:a∉(V 0).reg:=by
    intro he
    apply disjoint_left.1 (hOther 1 one_pos (by omega))
      (show a∈g^[1] ''littleFill L\{α} from ⟨by simpa only [iterate_one] using G.critical,G.avoidOrbit 0⟩)
    exact subset_closure (by simpa only [RaySector.reg,hV0,(hV 0).2.1,(hV 0).2.2,pow_zero,div_one] using he)
  have hVcf:∀t,a∉(V t).reg:=fun t he=>hcCf (hOpen t he)
  have hxWin:(closure (inside hd a x (C/d) (D/d))∩filledJuliaSet d a)⊆closure (inside hd a α C D)∩filledJuliaSet d a:=by
    simpa only [Nat.zero_add,iterate_zero,id_eq,iterate_one,hHx,pow_one,pow_zero,div_one] using hNest 0
  have hxContact:littleFill L∩(closure (inside hd a x (C/d) (D/d))∩filledJuliaSet d a)={x}:=by
    simpa only [Nat.zero_add,iterate_zero,image_id,id_eq,iterate_one,hHx,pow_one] using hContact 0
  have hxL:C/(d:ℝ)∈landingAngles d hd a x:=by simpa only [iterate_one,hHx,pow_one] using (hAngles 1).1
  have hxR:D/(d:ℝ)∈landingAngles d hd a x:=by simpa only [iterate_one,hHx,pow_one] using (hAngles 1).2
  have hβx:β∈inside hd a x (C/d) (D/d):=by simpa only [iterate_one,hHx,pow_one] using hβV 1
  obtain ⟨V₁,hV₁x,hV₁A,hV₁B,_,_,_,hV₁Bsh,hV₁dis,hV₁contact,_⟩:=
    actual_base_beta_sector_outside_whole_bush hd hq ha.1 hαEx hRep L P.component P.connected P.bounded P.full P.skip P.zero G hAP hAM
      hC hD hCrit hD1 hZero hxF hxne hxK hxL hxR hxWin hxContact hβx
  have hV₁:V₁.reg=(V 1).reg:=by simp only [RaySector.reg,hV₁x,hV₁A,hV₁B,hV1,(hV 1).2.1,(hV 1).2.2,pow_one]
  have hV₁p:V₁.x=(V 1).x:=hV₁x.trans hV1.symm
  rw [hV₁p] at hV₁Bsh
  rw [hV₁] at hV₁dis
  rw [hV₁,←hV1] at hV₁contact
  have hVA:∀t,(V t).A<0:=fun t=>by rw [(hV t).2.1];exact div_neg_of_neg_of_pos hC (by positivity)
  have hVB:∀t,0<(V t).B:=fun t=>by rw [(hV t).2.2];exact div_pos hD (by positivity)
  have hSCA:∀t,(V (t+1)).A=(V t).A/(d:ℝ):=fun t=>by rw [(hV (t+1)).2.1,(hV t).2.1,pow_succ,div_div]
  have hSCB:∀t,(V (t+1)).B=(V t).B/(d:ℝ):=fun t=>by rw [(hV (t+1)).2.2,(hV t).2.2,pow_succ,div_div]
  have hCrit':NextGap (landingAngles d hd a α) (V 0).A (V 0).B:=by simpa only [(hV 0).2.1,(hV 0).2.2,pow_zero,div_one] using hCrit
  have hZero':(0:ℂ)∈(V 0).reg:=by simpa only [RaySector.reg,hV0,(hV 0).2.1,(hV 0).2.2,pow_zero,div_one] using hZero
  have hTouch':∀t,R t∩R (t+1)={(V (t+1)).x}:=by
    intro t
    rw [(hV (t+1)).1,iterate_succ_apply,hHx]
    exact hTouch t
  have hWin':∀t,R t⊆closure (V t).reg∩filledJuliaSet d a:=fun t=>by simpa only [RaySector.reg,(hV t).1,(hV t).2.1,(hV t).2.2] using hWin t t le_rfl
  refine ⟨C,D,V,hC,hD,hV0,fun t=>(hV t).2.1,fun t=>(hV t).2.2,hVStep,hVα,hVNo,hVcf,hOpen,hOpen1,hV₁Bsh,hV₁dis,hV₁contact,?_,?_⟩
  · intro s
    exact actual_normalized_zero_chain_bush_noncut ha hq hαEx hRep hβ hβ0 P hαK G.gap.1 hAP hAM V hV0 hCrit' hZero'
      hVA hVB hSCA hSCB hVα hVNo hVcf hVStep (hV1.symm ▸ hxne) R (by simp only [R,iterate_zero,image_id,L]) hR hTouch' hWin' hComp s
  · refine ⟨H,R,fun _=>rfl,fun t=>(hV t).1,hαEx,hRep,hαK,hHx.trans hV1.symm,hV1.symm ▸ hxF,hV1.symm ▸ hxne,hV1.symm ▸ hxK,hCrit,hD1,hZero',hR,hTouch',hDis,hRstep,hPos,hFat,hβFat,hPetals,hComp,?_,?_,?_,?_,?_,hRc,?_⟩
    · intro t
      simpa only [RaySector.reg,(hV t).1,(hV t).2.1,(hV t).2.2,(hV (t+1)).1,(hV (t+1)).2.1,(hV (t+1)).2.2] using hNest t
    · intro s t hst
      simpa only [RaySector.reg,(hV t).1,(hV t).2.1,(hV t).2.2] using hWin s t hst
    · intro t
      simpa only [RaySector.reg,(hV (t+1)).1,(hV (t+1)).2.1,(hV (t+1)).2.2,iterate_succ_apply,hHx] using hContact t
    · intro s t hst
      simpa only [RaySector.reg,(hV t).1,(hV t).2.1,(hV t).2.2] using hSep s t hst
    · intro t ht
      have he:(V t).x=H^[t-1] x:=by
        calc
          (V t).x=H^[t] α:=(hV t).1
          _=H^[t-1+1] α:=congrArg (fun n:ℕ=>H^[n] α) (Nat.sub_add_cancel (by omega:1≤t)).symm
          _=H^[t-1] x:=by rw [iterate_succ_apply,hHx]
      rw[he];exact hBush t ht
    · intro t;rw[(hV t).1,(hV (t+1)).1];exact hNe t

end GeneralMultibrot.ActualDLRealAttachment
