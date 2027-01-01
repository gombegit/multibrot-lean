/-
The next complete physical bush inside a given positive old phase
corresponds to normalized model phase offsets q*j. The literal
absolute times are ((q*r−1)+q*j)*p+i+1, including the return wrap.
The true global selected union is full with marked outside sectors.
-/
module
public import GeneralMultibrot.ActualDLSelectedPetalUnionChart
public import GeneralMultibrot.ActualDLPhysicalFatComponents
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualDLSelectedPetalUnionChart GeneralMultibrot.ActualDLPhysicalFatComponents
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDLPreimageAttachment
open GeneralMultibrot.ActualAllResidueParentChart GeneralMultibrot.ActualRelativeChildChartImages
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualDLPositiveRelativeBush
set_option maxHeartbeats 1800000

/-- Whole true selected physical third-level bush on every old
positive residue, normalized by the same actual earlier chart. -/
theorem actual_positive_relative_bush {d p q r:ℕ}(hd:2≤d)(hp:0<p)(hq:0<q)(hr:0<r)
    {c a y:ℂ}(hc:c∈multibrotSet d)
    (P:MarkedReturnData d p c)(C:MarkedReturnData d (p*(q*r)) c)
    (hSub:littleFill C.L⊆littleFill P.L)
    (J:ℂ≃ₜℂ)(hConj:∀z∈P.L.U,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))
    (hImg:J ''littleFill P.L=filledJuliaSet d a)
    (L:LittleReturn d a (q*r))
    (hLU:L.U=connectedComponentIn (((criticalIter d a)^[q*r])⁻¹' L.V) 0)
    (hLVc:IsPreconnected L.V)(hLVb:Bornology.IsBounded L.V)(hL0:(0:ℂ)∈littleFill L)
    (hChildImg:J ''littleFill C.L=littleFill L)
    {A B:ℝ}(G:Level (n:=p*(q*r)) hd c y A B (criticalIter d c ''littleFill C.L))
    (hPer:ExactPeriodicPoint d c y (p*q))(hMu:cycleMultiplier d c y (p*q)≠0)
    (hAP:(phaseAngle A)^(d^(p*(q*r)))=phaseAngle A)
    (hBmod:IsConnected (⋃j:Fin r,(criticalIter d a)^[q*j.val] ''littleFill L))
    (i:Fin p):
    let K:=(criticalIter d c)^[i.val+1] ''littleFill P.L
    let T:=J∘((criticalIter d c)^[p-i.val-1])
    let Q:=⋃j:Fin r,(criticalIter d c)^[(q*r-1+q*j.val)*p+i.val+1] ''littleFill C.L
    let Qmod:=⋃j:Fin r,(criticalIter d a)^[q*j.val] ''littleFill L
    Q⊆K∧T ''Q=Qmod∧IsCompact Q∧IsConnected Q∧IsPreconnected Qᶜ∧Q.Nontrivial∧
      Q⊆filledJuliaSet d c∧AttachedMarked hd c y Q:=by
  let f:=criticalIter d c
  let g:=criticalIter d a
  let F:=f^[p]
  let K0:=littleFill P.L
  let C0:=littleFill C.L
  let K:=f^[i.val+1] ''K0
  let T:=J∘f^[p-i.val-1]
  let u:Fin r→ℕ:=fun j=>(q*r-1+q*j.val)*p+i.val+1
  let Q:=⋃j:Fin r,f^[u j] ''C0
  let Qmod:=⋃j:Fin r,g^[q*j.val] ''littleFill L
  obtain ⟨V,V',hTail,hKC,hKG,hVo,hV'o,hKV,hV'V,hTc,hTi,hTo,hTImg,hTconj,_⟩:=
    actual_parent_chart_every_residue hd hp i.isLt P.L P.component P.connected P.bounded P.full P.skip P.zero
      J.continuous.continuousOn J.injective.injOn (fun W hW _=>J.isOpenMap W hW) P.L.Uopen
      (littleFill_subset_U P.L) (subset_refl _) hConj hImg
  have hQK:Q⊆K:=by
    intro z hz;obtain ⟨j,⟨w,hw,rfl⟩⟩:=mem_iUnion.1 hz
    let l:=q*r-1+q*j.val
    have hF:(F^[l]) w∈K0:=(show MapsTo F K0 K0 from fun z hz=>littleFill_return_invariant P.L hz).iterate _ (hSub hw)
    refine ⟨_,hF,?_⟩
    change f^[i.val+1] (F^[l] w)=f^[l*p+i.val+1] w
    rw[←iterate_mul,←iterate_add_apply,show i.val+1+p*l=l*p+i.val+1 by ring]
  have hLRet:=actual_return_image_little_fill hd L hLU hLVc hLVb hL0
  have hImageOne(j:Fin r):T ''(f^[u j] ''C0)=g^[q*j.val] ''littleFill L:=by
    have h:=actual_relative_child_model_image i.isLt P.L C.L L (littleFill_subset_U P.L) hConj hSub hChildImg (q*r-1+q*j.val)
    change T ''(f^[u j] ''C0)=g^[q*r-1+q*j.val+1] ''littleFill L at h
    have he:g^[q*r-1+q*j.val+1] ''littleFill L=g^[q*j.val] ''littleFill L:=by
      rw[show q*r-1+q*j.val+1=q*j.val+q*r by have hqr:=Nat.mul_pos hq hr;omega,iterate_add,image_comp,hLRet]
    exact h.trans he
  have hImage:T ''Q=Qmod:=by
    ext z;constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨j,hj⟩:=mem_iUnion.1 hw
      exact mem_iUnion.2 ⟨j,hImageOne j ▸ mem_image_of_mem _ hj⟩
    · intro hz;obtain ⟨j,hj⟩:=mem_iUnion.1 hz
      obtain ⟨w,hw,he⟩:=(hImageOne j).symm ▸ hj
      exact ⟨w,mem_iUnion.2 ⟨j,hw⟩,he⟩
  have hGq:=actual_selected_petal_union_chart hd hr hc C.L C.component C.connected C.bounded C.full C.skip C.zero G hPer hMu hAP u
    (hTc.mono (hQK.trans (hKV.trans hV'V))) (hTi.mono (hQK.trans (hKV.trans hV'V))) hImage hBmod
  exact ⟨hQK,hImage,hGq⟩

end GeneralMultibrot.ActualDLPositiveRelativeBush
