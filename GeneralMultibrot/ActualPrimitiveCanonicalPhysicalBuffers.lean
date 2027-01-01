/- Actual hypotheses of the canonical raw attachment follow from
literal compact source contours and the marked inverse end maps.
The radial stub's nonclosed inner end can approach a non-LC source
compactum; no selected source boundary point is necessary. -/
module
public import GeneralMultibrot.ActualPrimitiveCanonicalAttachmentData
public import GeneralMultibrot.ActualPrimitiveMarkedCollapse
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualPrimitiveCanonicalRawAttachment GeneralMultibrot.ActualPrimitiveCanonicalAttachmentData
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveMarkedCollapse
open GeneralMultibrot.ActualPrimitiveBoundedClassRecovery (Y)
namespace GeneralMultibrot.ActualPrimitiveCanonicalPhysicalBuffers
set_option maxHeartbeats 3500000
variable {q:ℕ}{V:Set ℂ}{C:Fin q→Set ℂ}
variable {P:Option (Fin q)→ℂ→ℂ}{h:Option (Fin q)→ℝ}
variable (H:Sys (physicalDomain V C) (physicalF V C) P h)(L:LowSystem H)
variable {K:Set ℂ}{ι:Type*}(O:ℂ≃ₜℂ)
variable (h0:trimmed H L (fun _=>0)=Y O (K:=K))
variable (E:ι→ℂ≃ₜℂ)(M:↥(Kᶜ)≃ₜext E)(g:ℂ→ℂ)
variable (hM:∀x:trimmed H L (fun _=>0),(markSource H L O h0 E M x:ℂ)=g x)
variable (e:Fin q)(i:ι)
include hM in
theorem actual_marked_low_filter
    (hEnd:EndTo (C e) (disk E i) g):
    ∀ε>0,∃W∈physicalF V C (some e),∀x:trimmed H L (fun _=>0),(x:ℂ)∈W→
      ‖(E i).symm (markSource H L O h0 E M x:ℂ)‖<1+ε:=by
  intro ε hε
  let A:=E i ''ball (0:ℂ) (1+ε)
  have hAo:IsOpen A:=(E i).isOpenMap _ isOpen_ball
  have hDA:disk E i⊆A:=image_mono (closedBall_subset_ball (by linarith))
  obtain ⟨W,hWo,hCW,hG⟩:=hEnd A hAo hDA
  refine ⟨W,hWo.mem_nhdsSet.2 hCW,?_⟩
  intro x hx
  have hxc:(x:ℂ)∉C e:=fun h=>x.property.1.2 (mem_iUnion.mpr ⟨e,h⟩)
  obtain ⟨w,hw,he⟩:=hG ⟨hx,hxc⟩
  rw [hM,←he,(E i).symm_apply_apply]
  exact mem_ball_zero_iff.1 hw
variable (a:Option (Fin q)→ℝ)(ha:∀e,0≤a e∧a e<L.k e/2)
variable (he:0<a (some e))(z:ℂ)(hz:z.im=a (some e))
variable (W:Set ℂ)(hW:W=C e∪P (some e) '' S (a (some e)))
variable (hTop:P (some e) z∈closure W)
include he hz hW hTop in
theorem actual_original_stub_closed {u:ℝ}(hu:u∈Ioc (0:ℝ) 1):
    P (some e) (originalZ a (some e) z u)∈closure W:=by
  rcases lt_or_eq_of_le hu.2 with hlt|heq
  · apply subset_closure
    rw [hW]
    refine Or.inr ⟨originalZ a (some e) z u,?_,rfl⟩
    exact ⟨by simpa [originalZ] using mul_pos hu.1 he,
      by simpa [originalZ] using mul_lt_of_lt_one_left he hlt⟩
  · have hEq:originalZ a (some e) z u=z:=by
      rw [heq,originalZ,←hz];norm_num only [Complex.ofReal_one,one_mul];exact Complex.re_add_im z
    rwa [hEq]
variable (B:ι→ℝ)(hBuf:MapsTo g (closure W\C e) (broad E B i))
include hM he hz hW hTop hBuf in
theorem actual_original_stub_buffer (x:trimmed H L (fun _=>0)) {u:ℝ}
    (hu:u∈Ioc (0:ℝ) 1)(hx:(x:ℂ)=P (some e) (originalZ a (some e) z u)):
    (markSource H L O h0 E M x:ℂ)∈broad E B i:=by
  rw [hM]
  apply hBuf
  refine ⟨?_,fun h=>x.property.1.2 (mem_iUnion.mpr ⟨e,h⟩)⟩
  rw [hx]
  exact actual_original_stub_closed e a he z hz W hW hTop hu
include he hz hW hTop in
theorem actual_original_stub_outer_radius {R:ℝ}
    (hOuter:∀w∈closure W,‖O.symm w‖<R){u:ℝ}(hu:u∈Ioc (0:ℝ) 1):
    ‖O.symm (P (some e) (originalZ a (some e) z u))‖<R:=
  hOuter _ (actual_original_stub_closed e a he z hz W hW hTop hu)
/-- Every finite union of the real compact source contours and finite
raw path ranges in one true Jordan cap has a single strict outer
radial buffer. The nonclosed stub then stays in it by containment in
its literal closed collar. -/
theorem actual_compact_outer_radius (C₀:Set ℂ)(hC:IsCompact C₀)(hne:C₀.Nonempty)
    (hSub:C₀⊆O ''ball (0:ℂ) 1):
    ∃R:ℝ,0<R∧R<1∧∀z∈C₀,‖O.symm z‖<R:=by
  obtain ⟨w,hw,hmax⟩:=hC.exists_isMaxOn hne (continuous_norm.comp O.symm.continuous).continuousOn
  have hlt:‖O.symm w‖<1:=by
    obtain ⟨v,hv,he⟩:=hSub hw
    rw [←he,O.symm_apply_apply];exact mem_ball_zero_iff.1 hv
  let R:ℝ:=(‖O.symm w‖+1)/2
  refine ⟨R,by dsimp [R];positivity,by dsimp [R];linarith,?_⟩
  intro z hz
  exact (hmax hz).trans_lt (by dsimp [R];linarith)
end GeneralMultibrot.ActualPrimitiveCanonicalPhysicalBuffers
#print axioms GeneralMultibrot.ActualPrimitiveCanonicalPhysicalBuffers.actual_marked_low_filter
#print axioms GeneralMultibrot.ActualPrimitiveCanonicalPhysicalBuffers.actual_original_stub_buffer
#print axioms GeneralMultibrot.ActualPrimitiveCanonicalPhysicalBuffers.actual_compact_outer_radius
