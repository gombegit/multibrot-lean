/- Complete topology-side physical RawData factory for an arbitrary
reused top positive contour: independently chosen marker buffers and
actual literal source gap, with real local compact collapse/trim and
actual canonical compact class. This avoids all assumptions that a top
inverse contour is a level in a different global AF_t chart. -/
module
public import GeneralMultibrot.ActualPrimitiveArbitraryRawAttachment
public import GeneralMultibrot.ActualPrimitivePhysicalRawData
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitivePhysicalTrimFrame
open GeneralMultibrot.ActualPrimitiveArbitraryRawAttachment
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (coreUnion middleAt)
open GeneralMultibrot.ActualPrimitiveMappedRawSeedRecovery (MappedSeed)
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.ActualPrimitiveBoundedClassRecovery (Y)
open GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
open GeneralMultibrot.ActualPrimitivePhysicalRawData
open GeneralMultibrot.ActualPrimitiveChosenAttachmentData
open GeneralMultibrot.ActualPrimitiveMarkedCollapse
open GeneralMultibrot.ActualPrimitiveTrimClassReflection (fullIncl)
namespace GeneralMultibrot.ActualPrimitiveArbitraryRawFactory
set_option maxHeartbeats 6500000
variable {n:ℕ}{W G:Fin n→Set ℂ}{V:Set ℂ}(D:TrimFrame W G V)
variable (O:ℂ≃ₜℂ)(hO:V=O ''ball 0 1)
include hO in
theorem source_eq:D.original=Y O (K:=coreUnion G):=by rw [TrimFrame.original,hO];rfl
def trimMap:Y O (K:=coreUnion G)≃ₜD.F.thin:=(Homeomorph.setCongr (source_eq D O hO).symm).trans D.T
def thinIncl:D.F.thin⊆Y O (K:=coreUnion G):=by
  rw [←source_eq D O hO,D.thin_eq]
  intro z hz
  refine ⟨hz.1,?_⟩
  intro h;obtain ⟨i,hi⟩:=mem_iUnion.1 h
  exact hz.2 (mem_iUnion.2 ⟨i,subset_closure ((D.C.D i).sub hi)⟩)
variable {κ:Type*}(E:κ→ℂ≃ₜℂ)(B:κ→ℝ)
variable (M:↥((coreUnion G)ᶜ)≃ₜext E)(k:ℂ→ℂ)(idx:Fin n≃κ)
variable (hM:∀z:↥((coreUnion G)ᶜ),(M z:ℂ)=k z)
variable (hEnd:∀i,EndTo (G i) (disk E (idx i)) k)
variable (hBuf:∀i,MapsTo k (closure (W i)\G i) (broad E B (idx i)))
variable {i j:Fin n}(γ:C(I₀,ℂ))(Q:MappedSeed W G (i:=i) (j:=j) γ E B M k idx)
variable (hγ:∀t:I₀,γ t∈V)(h0:γ 0∈frontier (W i))(h1:γ 1∈frontier (W j))
variable (hProper:Proper D.F.thinᶜ γ)
variable (R:ℝ)(hR:R<1)(hg:∀t:I₀,‖O.symm (γ t)‖<R)
variable (hWouter:∀l,∀z∈closure (W l),‖O.symm z‖<R)
variable (A:κ→ℂ≃ₜℂ)(r:κ→ℝ)
variable (hSh0:‖(A (idx i)).symm (γ 0)‖<r (idx i))(hSh1:‖(A (idx j)).symm (γ 1)‖<r (idx j))
theorem actual_boundary_off(l:Fin n){z:ℂ}(hz:z∈frontier (W l)):z∉D.C.host:=by
  intro h;obtain ⟨u,hu⟩:=mem_iUnion.1 h
  by_cases he:u=l
  · subst u;exact hz.2 ((D.C.D l).open_disk.interior_eq.symm ▸ hu)
  · exact disjoint_left.1 (D.C.separated he) (subset_closure hu) hz.1
theorem actual_boundary_norm(l:Fin n){z:ℂ}(hz:z∈frontier (W l)):‖(D.F.A l).symm z‖=1:=by
  rw [D.chart];exact (D.C.D l).unit ⟨z,hz⟩
include hγ Q in
theorem actual_raw_original(t:I₀):γ t∈D.original:=by
  refine ⟨hγ t,?_⟩
  intro h;apply (Q.attached.path (middleAt t)).property
  change (Q.attached.path (middleAt t):ℂ)∈⋃u,G u
  rw [Q.attached.raw_eq];exact h
include hProper h0 h1 in
theorem actual_raw_off(t:I₀):γ t∉D.C.host:=by
  by_cases h:t=0
  · subst t;exact actual_boundary_off D i h0
  by_cases h':t=1
  · subst t;exact actual_boundary_off D j h1
  have ht:γ t∈D.F.thin:=not_not.mp (hProper.2.2 t h h')
  rw [D.thin_eq] at ht
  intro hn;obtain ⟨u,hu⟩:=mem_iUnion.1 hn
  exact ht.2 (mem_iUnion.2 ⟨u,subset_closure hu⟩)
include hM hEnd hBuf hγ h0 h1 hProper hg hWouter Q in
theorem actual_arbitrary_attachment_data:
    ∃C:Attachment O R E B M (thinIncl D O hO) (idx i) (idx j) (gapThin D γ hProper),
      PHom (trimMap D O hO∘C.path) (gapThin D γ hProper)∧
      (∀t:J,(t:ℝ)≤1/3→(C.path t:ℂ)∈closure (W i)\G i)∧
      (∀t:J,2/3≤(t:ℝ)→(C.path t:ℂ)∈closure (W j)\G j)∧
      (∀O:Set ℂ,IsOpen O→G i⊆O→∃δ>0,∀t:J,(t:ℝ)<δ→(C.path t:ℂ)∈O)∧
      (∀O:Set ℂ,IsOpen O→G j⊆O→∃δ>0,∀t:J,1-δ<(t:ℝ)→(C.path t:ℂ)∈O)∧
      ∀t:I₀,(C.path (middleAt t):ℂ)=γ t:=by
  obtain ⟨β,hβ,hMid,hClass,hLo,hHi,hNearL,hNearR⟩:=actual_arbitrary_canonical_attachment D γ
    (actual_raw_original D E B M k idx γ Q hγ) (actual_raw_off D γ h0 h1 hProper) hProper i j
    (actual_boundary_norm D i h0) (actual_boundary_norm D j h1)
  let p:=Homeomorph.setCongr (source_eq D O hO)∘β
  have hp:Continuous p:=(Homeomorph.setCongr (source_eq D O hO)).continuous.comp hβ.continuous
  have hRange(t:J):‖O.symm (p t:ℂ)‖<R:=by
    change ‖O.symm (β t:ℂ)‖<R
    by_cases hL:(t:ℝ)≤1/3
    · exact hWouter i _ (hLo t hL).1
    by_cases hR':2/3≤(t:ℝ)
    · exact hWouter j _ (hHi t hR').1
    let u:I₀:=⟨3*(t:ℝ)-1,by linarith,by linarith⟩
    have he:middleAt u=t:=Subtype.ext (by change (1+(3*(t:ℝ)-1))/3=t;ring)
    rw [←he,hMid];exact hg u
  have hRaw(t:J):markPath O E M p (middleAt (clos t))=markRaw O E M (thinIncl D O hO) (gapThin D γ hProper t):=by
    apply congrArg M
    apply Subtype.ext
    exact hMid (clos t)
  have hVal(t:J):(markPath O E M p t:ℂ)=k (β t):=hM _
  have hLeft(t:J)(ht:(t:ℝ)≤1/3):(markPath O E M p t:ℂ)∈broad E B (idx i):=by rw [hVal];exact hBuf i (hLo t ht)
  have hRight(t:J)(ht:2/3≤(t:ℝ)):(markPath O E M p t:ℂ)∈broad E B (idx j):=by rw [hVal];exact hBuf j (hHi t ht)
  have hLow:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qL E (markPath O E M p) (idx i) t‖<1+ε:=by
    intro ε hε
    let X:=E (idx i) ''ball (0:ℂ) (1+ε)
    have hX:IsOpen X:=(E (idx i)).isOpenMap _ isOpen_ball
    have hCX:disk E (idx i)⊆X:=image_mono (closedBall_subset_ball (by linarith))
    obtain ⟨U,hU,hGU,hMap⟩:=hEnd i X hX hCX
    obtain ⟨δ,hδ,hD⟩:=hNearL U hU hGU
    refine ⟨δ,hδ,fun t ht=>?_⟩
    obtain ⟨z,hz,he⟩:=hMap ⟨hD t ht,fun h=>(β t).property.2 (mem_iUnion.2 ⟨i,h⟩)⟩
    unfold qL
    rw [hVal,←he,(E (idx i)).symm_apply_apply]
    exact mem_ball_zero_iff.1 hz
  have hHigh:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qR E (markPath O E M p) (idx j) t‖<1+ε:=by
    intro ε hε
    let X:=E (idx j) ''ball (0:ℂ) (1+ε)
    have hX:IsOpen X:=(E (idx j)).isOpenMap _ isOpen_ball
    have hCX:disk E (idx j)⊆X:=image_mono (closedBall_subset_ball (by linarith))
    obtain ⟨U,hU,hGU,hMap⟩:=hEnd j X hX hCX
    obtain ⟨δ,hδ,hD⟩:=hNearR U hU hGU
    refine ⟨δ,hδ,fun t ht=>?_⟩
    obtain ⟨z,hz,he⟩:=hMap ⟨hD (revJ t) (by change 1-δ<1-(t:ℝ);linarith),
      fun h=>(β (revJ t)).property.2 (mem_iUnion.2 ⟨j,h⟩)⟩
    unfold qR
    rw [hVal,←he,(E (idx j)).symm_apply_apply]
    exact mem_ball_zero_iff.1 hz
  refine ⟨⟨p,hp,hRange,hRaw,hLeft,hRight,hLow,hHigh⟩,?_,hLo,hHi,hNearL,hNearR,hMid⟩
  have he:trimMap D O hO∘p=D.T∘β:=by
    funext t;change D.T ((Homeomorph.setCongr (source_eq D O hO).symm) ((Homeomorph.setCongr (source_eq D O hO)) (β t)))=D.T (β t)
    congr 1
  rw [he];exact hClass
include hM hEnd hBuf hγ h0 h1 hProper hR hg hWouter hSh0 hSh1 Q in
theorem actual_arbitrary_raw_data:
    ∃C:RawData O R (trimMap D O hO) E B M (thinIncl D O hO) (idx i) (idx j)
      (A (idx i)) (A (idx j)) (r (idx i)) (r (idx j)),
      C.raw=γ∧C.path=gapThin D γ hProper∧markPath O E M C.chosen.path=Q.path∧
      (∀t:J,(t:ℝ)≤1/3→(C.canonical.path t:ℂ)∈closure (W i)\G i)∧
      (∀t:J,2/3≤(t:ℝ)→(C.canonical.path t:ℂ)∈closure (W j)\G j)∧
      (∀O:Set ℂ,IsOpen O→G i⊆O→∃δ>0,∀t:J,(t:ℝ)<δ→(C.canonical.path t:ℂ)∈O)∧
      (∀O:Set ℂ,IsOpen O→G j⊆O→∃δ>0,∀t:J,1-δ<(t:ℝ)→(C.canonical.path t:ℂ)∈O)∧
      ∀t:I₀,(C.canonical.path (middleAt t):ℂ)=γ t:=by
  obtain ⟨C,hC,hCL,hCR,hNL,hNR,hCM⟩:=actual_arbitrary_attachment_data D O hO E B M k idx hM hEnd hBuf γ Q hγ h0 h1 hProper R hg hWouter
  obtain ⟨P,hP⟩:=actual_chosen_attachment_data γ E B M k idx Q O R hR (thinIncl D O hO) (gapThin D γ hProper) (fun _=>rfl) hg (hWouter i) (hWouter j)
  exact ⟨⟨γ,gapThin D γ hProper,gapThin_proper D γ hProper,fun _=>rfl,hSh0,hSh1,P,C,hC⟩,rfl,rfl,hP,hCL,hCR,hNL,hNR,hCM⟩
end GeneralMultibrot.ActualPrimitiveArbitraryRawFactory
#print axioms GeneralMultibrot.ActualPrimitiveArbitraryRawFactory.actual_arbitrary_raw_data
