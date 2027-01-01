/-
Private general-degree Multibrot. Complete local AL Phase A attachment
inputs for one genuine old/new satellite return and ALL relative
children at a specified residue. Compact packages contain only actual
previously established polynomial-like geometry, not the conclusion.
-/
module
public import GeneralMultibrot.ActualPhaseARelativeAttachment
public import GeneralMultibrot.ActualRelativeCriticalInverseFull
public import GeneralMultibrot.ActualNormalizedAttachmentFamilies

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualRelativeChildChartImages GeneralMultibrot.ActualRelativeMarkedChildGeometry
open GeneralMultibrot.ActualRawValueModelMark GeneralMultibrot.ActualRelativeRawChartGeometry
open GeneralMultibrot.ActualRelativeCriticalInverse GeneralMultibrot.ActualRelativeOldMarkExclusion
open GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualShortestPortraitSector
noncomputable section
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualRelativeCriticalInverseFull
open GeneralMultibrot.ActualNormalizedAttachmentFamilies GeneralMultibrot.ActualMarkedStripCellRefinement
open GeneralMultibrot.ActualFixedSectorComplements GeneralMultibrot.ActualCFreeGapPullback
namespace GeneralMultibrot.ActualPhaseABushNoBypass
set_option maxHeartbeats 2700000

/-- Full actual residue attachment: every old fiber misses every new
child, the old marker is outside the new reserved value sector, and
the entire critical child's d excluded inverse sides are univalent
for the old full return. The model-side closed child geometry is
derived from the already established actual raw side, not presumed. -/
theorem actual_phaseA_relative_bush_no_bypass {d p q i:ℕ} (hd:2≤d) (hq:2≤q) (hi:i<p)
    {c a y β:ℂ} (hc:c∈RepellingInfinite d) (hPer:ExactPeriodicPoint d c y p)
    (Lold:LittleReturn d c p) (Lnew:LittleReturn d c (p*q)) (Lc:LittleReturn d a q)
    (O:ReturnGeom Lold) (N:ReturnGeom Lnew)
    (hSub:littleFill Lnew⊆littleFill Lold)
    (hy:y∈criticalIter d c '' littleFill Lnew)
    {J:ℂ→ℂ} {V0:Set ℂ} (T:HybridGeom (a:=a) Lold J V0) (hChildImg:J '' littleFill Lnew=littleFill Lc)
    (hβK:β∈(criticalIter d c)^[i+1] '' littleFill Lold)
    (hβFix:(criticalIter d c)^[p] β=β) (hβNe:β≠(criticalIter d c)^[i] y)
    {A B H:ℝ} (hA:A∈landingAngles d hd c y) (hB:B∈landingAngles d hd c y)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hBP:(phaseAngle B)^(d^(p*q))=phaseAngle B)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p*q≤k)
    {W0 W1 Wlast:Set ℂ}
    (M0:MarkedStrip hd c (q*p-i) y A B H ((criticalIter d c)^[i+1] '' littleFill Lnew) W0)
    (M1:MarkedStrip hd c (q*p-((q-1)*p+i)) y A B H ((criticalIter d c)^[(q-1)*p+i+1] '' littleFill Lnew) W1)
    (Mlast:MarkedStrip hd c (q*p-(p-1)) y A B H ((criticalIter d c)^[p] '' littleFill Lnew) Wlast)
    {r rlast:Fin d} (hr:M0.x r=(criticalIter d c)^[i] y)
    (hrlast:Mlast.x rlast=(criticalIter d c)^[p-1] y)
    {mold:ℕ} {yold:ℂ} {Ao Bo:ℝ} {Wold X Ω Bush:Set ℂ}
    (Mold:MarkedStrip hd c mold yold Ao Bo H ((criticalIter d c)^[i+1] '' littleFill Lold) Wold)
    (old:CellMark Mold X Ω)
    (hFull:range Mold.x={z|z∈((criticalIter d c)^[i+1] '' littleFill Lold)∧(criticalIter d c)^[p] z=β})
    (hBush:((criticalIter d c)^[(q-1)*p+i+1] '' littleFill Lnew)⊆Bush) :
    ∀u v:↥(X∩frontier Ω),u≠v→∀D:Set ℂ,IsPreconnected D→D⊆filledJuliaSet d c\Bush→u.1∈D→v.1∉D := by
  let f:=criticalIter d c
  let F:=f^[p]
  let k:=p-i-1
  let G:=f^[k]
  let K:=f^[i+1] '' littleFill Lold
  let C:=fun j:Fin q=>f^[j.val*p+i+1] '' littleFill Lnew
  let b:=f^[i] y
  let J':=J∘G
  let C0:=f^[i+1] '' littleFill Lnew
  let C1:=f^[(q-1)*p+i+1] '' littleFill Lnew
  have hp:0<p:=hPer.1
  obtain ⟨P,Q,hPQ,hQ1,haS,hRep,hPper,hPmin,hEnds,hCht⟩:=
    actual_raw_critical_residue_model_mark hd hq hc T.ha hPer Lold Lnew
      O.Ueq O.Vconn O.Vbounded O.zero N.Ueq N.Vconn N.Vbounded N.Vfull N.skip N.zero hSub hy
      T.zero T.cont T.inj T.openMap T.V0open T.Ksub T.V0sub T.conj T.image hA hAP hAM Mlast hrlast
  obtain ⟨hGb,hbNe,hC0K,hbC0,hG,hU,hW,hEnd',hChart,⟨V,V',hGK,hKcomp,hKG,hV,hV',hKV',hVsub,hJ'c,hJ'i,hJ'o,hJ'img,hConj',hBack⟩⟩:=
    actual_relative_raw_value_chart_geometry hd hq hi hc T.ha hPer Lold Lnew
      O.Ueq O.Vconn O.Vbounded O.Vfull O.skip O.zero N.Ueq N.Vconn N.Vbounded N.Vfull N.skip N.zero hSub hy
      T.zero T.cont T.inj T.openMap T.V0open T.Ksub T.V0sub T.conj T.image hA hB hAP hBP hAM
      M0 Mlast hr hrlast hPQ hQ1 haS hEnds
  change J' b=J (f^[p-1] y) at hGb
  have hKsub:K⊆V:=hKV'.trans hVsub
  have hbK: b∈K:=hC0K hbC0
  have him0:J' '' C0=criticalIter d a '' littleFill Lc:=by
    simpa only [Nat.zero_mul,zero_add,iterate_one] using
      actual_relative_child_model_image hi Lold Lnew Lc T.Ksub T.conj hSub hChildImg 0
  have hBCl:J' b∈closure (inside hd a (J' b) P Q):=by
    have hCl:J' b∈closure (J' '' (K∩inside hd c b (M0.L r) (M0.R r))):=
      mem_closure_image (hJ'c.continuousAt (hV.mem_nhds (hKsub hbK))) hU
    rw [hChart] at hCl
    exact closure_mono inter_subset_right hCl
  have hClosed:criticalIter d a '' littleFill Lc⊆closure (inside hd a (J' b) P Q):=by
    rw [←him0]
    rintro _ ⟨z,hz,rfl⟩
    by_cases he:z=b
    · rw [he];exact hBCl
    · have hIn:z∈inside hd c b (M0.L r) (M0.R r):=by
        change z∈inside hd c ((criticalIter d c)^[i] y) _ _
        rw [←hr]
        exact M0.puncture_inward r ⟨hz,by rwa [hr]⟩
      have e:J' z∈J' '' (K∩inside hd c b (M0.L r) (M0.R r)):=mem_image_of_mem _ ⟨hC0K hz,hIn⟩
      rw [hChart] at e
      exact subset_closure e.2
  have hβImgNe:J' β≠J' b:=fun he=>hβNe (hJ'i (hKsub hβK) (hKsub hbK) he)
  have hBper:ExactPeriodicPoint d c b p:=exact_periodic_shift hPer i
  have hPQ':NextGap (landingAngles d hd a (J' b)) P Q:=by rw [hGb];exact hPQ
  have haS':a∈inside hd a (J' b) P Q:=by rw [hGb];exact haS
  have hRep':1<‖cycleMultiplier d a (J' b) 1‖:=by rw [hGb];exact hRep
  obtain ⟨hOldB,hOldOut,hAllOldOut⟩:=
    actual_relative_old_mark_and_fiber_avoid_all_children hd hq hi T.ha Lold Lnew Lc
      T.Ksub T.conj hSub hChildImg hBper.periodic.2 hβFix ⟨hbK,hβK⟩ hGK hβImgNe hRep' hPQ' hQ1 haS' hPper hPmin hClosed
  have hβOut:β∉inside hd c b (M0.L r) (M0.R r):=by
    intro he
    have e:J' β∈J' '' (K∩inside hd c b (M0.L r) (M0.R r)):=mem_image_of_mem _ ⟨hβK,he⟩
    rw [hChart] at e
    exact hOldB (subset_closure e.2)
  obtain ⟨hC,_,_⟩:=actual_relative_marked_children_geometry (i:=i) hd hq hi hc hPer Lold Lnew
    O.Ueq O.Vconn O.Vbounded O.zero N.Ueq N.Vconn N.Vbounded N.Vfull N.skip N.zero hSub hy hA hAP hAM
  have hCL:=hC (⟨q-1,by omega⟩:Fin q)
  have hC1data:C1⊆K∧b∈C1∧IsCompact C1∧IsPreconnected C1∧(C1\{b}).Nonempty:=hCL
  have hChart0:J' '' (K∩inside hd c b (M0.L r) (M0.R r))=filledJuliaSet d a∩inside hd a (J (f^[p-1] y)) P Q:=by
    rw [←hGb];exact hChart
  have hbNe0:J (f^[p-1] y)≠a:=by rw [←hGb];exact hbNe
  have hGKmap:MapsTo G K (littleFill Lold):=fun z hz=>hGK ▸ mem_image_of_mem G hz
  have hFam:=actual_relative_critical_child_normalized_family hd hq hi hc T.ha hPer Lold Lnew
    T.cont T.inj T.openMap T.V0open T.Ksub T.V0sub T.conj T.image hA hB hAP hBP hAM M0 M1 hr
    hKcomp hKG hKsub hV hGKmap hJ'c hJ'i hJ'o hJ'img hBack hC0K hC1data.1 hC1data.2.1 hC1data.2.2.2.2
    hbNe0 hPQ.2.2.1 hQ1 hPQ.1 hPQ.2.1 haS hChart0 hU hW hEnd'
  have hBetaT:J' β∈inside hd a (J' b) Q (P+1):=by
    change J' β∈gapSector hd a (J' b) Q (P+1)
    rw [opposite_sector_compl_closure hd T.ha hPQ'.2.2.1 hQ1 hPQ'.1 hPQ'.2.1]
    exact hOldB
  have hAvoidFiber(r:Fin d):Mold.x r∉C1:=by
    have e:Mold.x r∈range Mold.x:=mem_range_self _
    rw [hFull] at e
    exact hAllOldOut _ e.2 ⟨q-1,by omega⟩
  have hFInv:MapsTo F K K:=by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨F z,littleFill_return_invariant Lold hz,?_⟩
    change f^[i+1] (f^[p] z)=f^[p] (f^[i+1] z)
    rw [←iterate_add_apply,←iterate_add_apply,Nat.add_comm]
  have hConjK:∀z∈K,J' (F z)=criticalIter d a (J' z):=fun z hz=>hConj' z (hKV' hz)
  have hModel:∀j,∃ S:Set ℂ,J' '' (K∩outside hd c (M1.x j) (M1.L j) (M1.R j))=filledJuliaSet d a∩S∧
      BijOn (criticalIter d a) S (inside hd a (J' b) Q (P+1)):=by
    intro j
    obtain ⟨S',he,hBij,_⟩:=hFam j
    refine ⟨S',he,?_⟩
    rw [hGb]
    exact hBij
  have hSep:=actual_marked_cell_pair_separation hd hc.1 Mold M1 old hFull hC1data.1 hAvoidFiber hBush
    hKsub hJ'i hFInv hConjK hJ'img hβK hBetaT hModel
  intro u v hne
  obtain ⟨r,_,_,hD⟩:=hSep.2 u v hne
  exact hD

end GeneralMultibrot.ActualPhaseABushNoBypass
