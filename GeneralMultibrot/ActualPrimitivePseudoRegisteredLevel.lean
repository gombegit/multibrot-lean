/- The marked CENTER disks and original corrected physical atlas are
kept together. The real QR branch in LevelGeometry applies to the
literal partial corrected iterate, not a polynomial surrogate or a
global MRMT straightening. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveRegisteredProject
public import GeneralMultibrot.ActualPrimitiveSmoothHorizonDerivatives
public import GeneralMultibrot.ActualPrimitivePseudoRegularCover
public import GeneralMultibrot.ActualPrimitiveCenterBufferPreselectionRecovery
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveOriginalAtlasFamily GeneralMultibrot.ActualPrimitiveAtlasProjection
open GeneralMultibrot.ActualPrimitiveRegisteredProject GeneralMultibrot.ActualPrimitivePseudoQR
open GeneralMultibrot.ActualPrimitivePseudoRegularCover GeneralMultibrot.ActualPrimitiveSmoothHorizonDerivatives
open GeneralMultibrot.ActualPrimitiveCenterBufferPreselectionRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (disk broad)
namespace GeneralMultibrot.ActualPrimitivePseudoRegisteredLevel
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {d p:ℕ}{a c:ℂ}{φ:ℂ≃ₜℂ}{K L:Set ℂ}
variable (hd:2≤d)(Pc:PartTower (criticalIter d a) K)(Qc:PartTower (criticalIter d c ∘ φ) L)
variable (M:MarkedParts (criticalIter d a) (criticalIter d c ∘ φ) K L Pc Qc)
variable (hφ0:φ 0=0){β:NoWanderingDomains.BeltramiCoeff}(hQC:NoWanderingDomains.IsQCAnalytic φ β)
variable (V:Set ℂ)
variable (hOrb:∀i:ℕ,(criticalIter d c ∘ φ)^[i] 0∈L)

include hOrb in
theorem actual_corrected_atlas_regular (t:ℕ):
    physicalDomain V (Qc.P 0).E⊆(actualPseudoValues (criticalIter d c ∘ φ) t)ᶜ:=by
  intro z hz hCrit
  obtain ⟨i,hi,rfl⟩:=hCrit
  apply hz.2
  have h:=hOrb i
  have hEq:L=⋃j,(Qc.P 0).E j:=by
    simpa only[ActualPrimitiveFiniteMarkedPartMap.core,iterate_zero,preimage_id] using (Qc.P 0).actual_whole_union
  exact hEq ▸ h

include hd hφ0 hQC hOrb in
theorem actual_corrected_atlas_cover (t:ℕ):
    IsCoveringMap (physicalMap Qc t V).restrict:=by
  have hc:=((actual_pseudo_regular_cover (c:=c) (φ:=φ) (by omega:0<d) hQC hφ0 t).mono
    (actual_corrected_atlas_regular (c:=c) (φ:=φ) Qc V hOrb t)).isCoveringMap_restrictPreimage
  let e:↥(physicalDomain ((criticalIter d c ∘ φ)^[t]⁻¹'V) (Qc.P t).E)≃ₜ↥((criticalIter d c ∘ φ)^[t]⁻¹'physicalDomain V (Qc.P 0).E):=
    Homeomorph.setCongr (actual_original_domain_preimage Qc t V).symm
  have hc':IsCoveringMap (((physicalDomain V (Qc.P 0).E).restrictPreimage ((criticalIter d c ∘ φ)^[t]))∘e):=
    hc.comp_homeomorph e
  convert hc' using 1
  funext z
  apply Subtype.ext
  rfl

include hOrb in
theorem actual_corrected_atlas_regular_source (t:ℕ){z:ℂ}
    (hz:z∈physicalDomain ((criticalIter d c ∘ φ)^[t]⁻¹'V) (Qc.P t).E):
    ∀i<t,(criticalIter d c ∘ φ)^[i] z≠0:=by
  intro i hi he
  have hh:(criticalIter d c ∘ φ)^[t] z∈physicalDomain V (Qc.P 0).E:=
    physicalMap Qc t V hz
  apply actual_corrected_atlas_regular (c:=c) (φ:=φ) Qc V hOrb t hh
  refine ⟨t-i,⟨by omega,by omega⟩,?_⟩
  rw [←he]
  change (criticalIter d c ∘ φ)^[t-i] ((criticalIter d c ∘ φ)^[i] z) = _
  rw [←iterate_add_apply,Nat.sub_add_cancel hi.le]

variable (D:AdmissibleSource d p c)(hp:0<p)
variable {q:ℂ→ℂ}{C:Set ℂ}(hC:IsClosed C)(hCE:C⊆D.E)
variable (hq:ContDiff ℝ 1 q)(hφ:∀z,φ z=z+q z)(hOff:∀z∉C,φ z=z)
variable {e:ℝ}(he:0≤e)(he2:e<1/2)(hSmall:∀z,‖fderiv ℝ q z‖≤e)
variable (Horizon t:ℕ)(ht:t≤Horizon*p)
variable {κ:ℝ}(hκ:((1+e)^2/(1-2*e))^Horizon≤κ)
variable (At:Atlas Qc t ((criticalIter d c ∘ φ)^[t]⁻¹'V))
variable (Buf:ActualPrimitiveCenterBufferPreselectionRecovery.Buffer (fun j:Fin (Qc.P t).n=>(Pc.P t).E ((M.e t).symm j)) (Qc.P t).E (M.k t))
/-- Exactly the disk from the preselected prior buffer, reindexed by
the actual center label; no new geometric chart is chosen. -/
def centerDisk(i:Fin (Pc.P t).n):ℂ≃ₜℂ:=Buf.E (M.e t i)
def centerRadius(i:Fin (Pc.P t).n):ℝ:=Buf.r (M.e t i)
theorem actual_center_disk_eq(i:Fin (Pc.P t).n):
    disk (centerDisk (Pc:=Pc) (Qc:=Qc) M t Buf) i=(Pc.P t).E i:=by
  change Buf.E (M.e t i) '' closedBall 0 1=(Pc.P t).E i
  rw [Buf.coreEq,(M.e t).symm_apply_apply]
theorem actual_center_radius_pos(i:Fin (Pc.P t).n):1<centerRadius (Pc:=Pc) (Qc:=Qc) M t Buf i:=by
  exact Buf.rpos _
theorem actual_center_broad_disjoint:Pairwise (Disjoint on broad (centerDisk (Pc:=Pc) (Qc:=Qc) M t Buf) (centerRadius (Pc:=Pc) (Qc:=Qc) M t Buf)):=by
  intro i j hne
  exact Buf.disjoint ((M.e t).injective.ne hne)
theorem actual_center_core:
    ActualPrimitiveFiniteMarkedPartMap.core (criticalIter d a) K (0+t)=⋃i,disk (centerDisk (Pc:=Pc) (Qc:=Qc) M t Buf) i:=by
  rw [Nat.zero_add]
  exact (Pc.P t).actual_whole_union.trans (iUnion_congr (fun i=>(actual_center_disk_eq (Pc:=Pc) (Qc:=Qc) M t Buf i).symm))

include hOrb hd hφ0 hQC hp hC hCE hq hφ hOff he he2 hSmall ht hκ in
/-- A physical level's covering and finite smooth QR bounds are
genuinely derived on its entire original corrected open domain. -/
def actualRegisteredLevel:LevelGeometry (P:=Pc) (Q:=Qc) V κ t:=by
  have hDer:=actual_pseudo_smooth_horizon_derivatives hd hp D hC hCE hq hφ hφ0 hOff he he2 hSmall Horizon t ht
  have hKpos:0<((1+e)^2/(1-2*e))^Horizon:=pow_pos (div_pos (by positivity) (by linarith)) _
  refine ⟨At,centerDisk (Pc:=Pc) (Qc:=Qc) M t Buf,actual_center_core (Pc:=Pc) (Qc:=Qc) M t Buf,
    actual_corrected_atlas_cover hd Qc hφ0 hQC V hOrb t,Or.inr ⟨hDer.1.contDiffOn,?_⟩⟩
  intro z hz
  obtain ⟨E,hE,hQR⟩:=hDer.2 z (actual_corrected_atlas_regular_source Qc V hOrb t hz)
  exact ⟨E,hE,hQR.mono hKpos hκ⟩

include hOrb hd hφ0 hQC hp hC hCE hq hφ hOff he he2 hSmall ht hκ in
theorem actual_registered_level_preserves_prior :
    (actualRegisteredLevel (M:=M) hd Pc Qc hφ0 hQC V hOrb D hp hC hCE hq hφ hOff he he2 hSmall Horizon t ht hκ At Buf).atlas=At∧
    (∀i,(actualRegisteredLevel (M:=M) hd Pc Qc hφ0 hQC V hOrb D hp hC hCE hq hφ hOff he he2 hSmall Horizon t ht hκ At Buf).E i=Buf.E (M.e t i)):=by
  exact ⟨rfl,fun _=>rfl⟩
end GeneralMultibrot.ActualPrimitivePseudoRegisteredLevel
