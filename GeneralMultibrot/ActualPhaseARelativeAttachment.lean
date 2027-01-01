/-
Private general-degree Multibrot. Complete local AL Phase A attachment
inputs for one genuine old/new satellite return and ALL relative
children at a specified residue. Compact packages contain only actual
previously established polynomial-like geometry, not the conclusion.
-/
module
public import GeneralMultibrot.ActualPhaseAOrbitCellIncidence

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
namespace GeneralMultibrot.ActualPhaseARelativeAttachment
set_option maxHeartbeats 2700000

/-- Exact actual geometric information about a little return. This is
the already verified output of the characteristic source construction
and hybrid model lifting. -/
structure ReturnGeom {d p:ℕ} {c:ℂ} (L:LittleReturn d c p) : Prop where
  Ueq:L.U=connectedComponentIn (((criticalIter d c)^[p]) ⁻¹' L.V) 0
  Vconn:IsPreconnected L.V
  Vbounded:Bornology.IsBounded L.V
  Vfull:IsPreconnected L.Vᶜ
  skip:∀z∈L.U,∀k:ℕ,0<k→k<p→(criticalIter d c)^[k] z≠0
  zero:(0:ℂ)∈littleFill L

/-- Actual open hybrid straightening of the old polynomial-like
return. The function and model are genuine; all fields occur in the
checked construction. -/
structure HybridGeom {d p:ℕ} {c a:ℂ} (L:LittleReturn d c p) (J:ℂ→ℂ) (V0:Set ℂ) : Prop where
  ha:a∈multibrotSet d
  zero:J 0=0
  cont:ContinuousOn J L.V
  inj:InjOn J L.V
  openMap:∀W:Set ℂ,IsOpen W→W⊆L.V→IsOpen (J '' W)
  V0open:IsOpen V0
  Ksub:littleFill L⊆V0
  V0sub:V0⊆L.U
  conj:∀z∈V0,J ((criticalIter d c)^[p] z)=criticalIter d a (J z)
  image:J '' littleFill L=filledJuliaSet d a

/-- Full actual residue attachment: every old fiber misses every new
child, the old marker is outside the new reserved value sector, and
the entire critical child's d excluded inverse sides are univalent
for the old full return. The model-side closed child geometry is
derived from the already established actual raw side, not presumed. -/
theorem actual_phaseA_relative_attachment {d p q i:ℕ} (hd:2≤d) (hq:2≤q) (hi:i<p)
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
    (hrlast:Mlast.x rlast=(criticalIter d c)^[p-1] y) :
    let K:=(criticalIter d c)^[i+1] '' littleFill Lold
    let C:=fun j:Fin q=>(criticalIter d c)^[j.val*p+i+1] '' littleFill Lnew
    let b:=(criticalIter d c)^[i] y
    β∉inside hd c b (M0.L r) (M0.R r) ∧
    (∀j,β∉C j) ∧ (∀x:ℂ,(criticalIter d c)^[p] x=β→∀j,x∉C j) ∧
    (∀s,InjOn ((criticalIter d c)^[p]) (K∩outside hd c (M1.x s) (M1.L s) (M1.R s))) := by
  dsimp only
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
  have hInv:=actual_relative_critical_child_full_inverse hd hq hi hc T.ha hPer Lold Lnew
    T.cont T.inj T.openMap T.V0open T.Ksub T.V0sub T.conj T.image hA hB hAP hBP hAM M0 M1 hr
    hKcomp hKG hKsub hV hGKmap hJ'c hJ'i hJ'o hJ'img hBack hC0K hC1data.1 hC1data.2.1 hC1data.2.2.2.2
    hbNe0 hPQ.2.2.1 hQ1 hPQ.1 hPQ.2.1 haS hChart0 hU hW hEnd'
  exact ⟨hβOut,hOldOut,hAllOldOut,hInv⟩

end GeneralMultibrot.ActualPhaseARelativeAttachment
