/- Extend each genuine noncritical little-cycle tail to a global
analytic QC chart on an open collar of its full compact phase,
then transport one aligned return comparison along every phase.
Contact agreement between different phase charts is deliberately
not postulated or inferred merely from this extension. -/
module
public import GeneralMultibrot.ActualAKLSFinitePhaseComparisons
public import GeneralMultibrot.ActualLittlePhaseHomeomorph
public import GeneralMultibrot.ActualAnalyticDiskQCExtension
public import GeneralMultibrot.ActualReturnDiskNormalForm

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualPreimageFullness GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.ActualAnalyticDiskQCExtension
open GeneralMultibrot.ActualAKLSQCLocalDistortion GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.ActualAKLSFinitePhaseComparisons
namespace GeneralMultibrot.ActualAKLSOpenPhaseTailComparison
set_option maxHeartbeats 4000000

theorem actual_finite_little_phase_comparison_open_tail {d n:ℕ}(hd:2≤d)(hn:0<n)
    {a b:ℂ}(Ta:TrackedReturn d hd a n)(Tb:TrackedReturn d hd b n)
    {H:ℂ→ℂ}{bH:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H bH)
    (hImg:H '' littleFill Ta.L=littleFill Tb.L)
    {U:Set ℂ}(hU:IsOpen U)(hKU:littleFill Ta.L⊆U)
    (hConj:∀z∈U,(criticalIter d b)^[n] (H z)=H ((criticalIter d a)^[n] z))
    {i:ℕ}(hin:i < n):
    ∃J:ℂ→ℂ,∃bJ:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic J bJ∧
      J '' ((criticalIter d a)^[i] '' littleFill Ta.L)=
        (criticalIter d b)^[i] '' littleFill Tb.L∧
      (∀z∈littleFill Ta.L,J ((criticalIter d a)^[i] z)=(criticalIter d b)^[i] (H z))∧
      (i=0→J=H)∧
      ∃W:Set ℂ,IsOpen W∧((criticalIter d a)^[i] '' littleFill Ta.L)⊆W∧
        (∀z∈W,(criticalIter d b)^[n] (J z)=J ((criticalIter d a)^[n] z))∧
        ∀z∈W,(criticalIter d b)^[n-i] (J z)=H ((criticalIter d a)^[n-i] z):=by
  by_cases hi:i=0
  · subst i
    refine ⟨H,bH,hH,?_,?_,fun _=>rfl,U,hU,?_,hConj,?_⟩
    · simpa using hImg
    · simp
    · simpa using hKU
    · simpa using hConj
  have hip:0 < i:=Nat.pos_of_ne_zero hi
  obtain ⟨A,bA,hA,hAImg,Wa,hWao,hKa,hAeq⟩:=actual_global_little_phase_tail hd hn Ta hip hin.le
  obtain ⟨B,bB,hB,hBImg,Wb,hWbo,hKb,hBeq⟩:=actual_global_little_phase_tail hd hn Tb hip hin.le
  let EB:=hB.1.1.homeomorph B
  obtain ⟨bI,hI,_⟩:=actual_qc_inversion_K hB
  obtain ⟨bHA,hHA⟩:=qc_comp hH hA
  obtain ⟨bJ,hJ⟩:=qc_comp hI hHA
  let J:ℂ→ℂ:=EB.symm∘H∘A
  have hJeq(z:ℂ):B (J z)=H (A z):=EB.apply_symm_apply _
  have hTransfer(z:ℂ)(hz:z∈littleFill Ta.L):
      J ((criticalIter d a)^[i] z)=(criticalIter d b)^[i] (H z):=by
    apply hB.1.1.injective
    have hzA:((criticalIter d a)^[i] z)∈Wa:=hKa (mem_image_of_mem _ hz)
    have hHz:H z∈littleFill Tb.L:=hImg ▸ mem_image_of_mem H hz
    have hzB:((criticalIter d b)^[i] (H z))∈Wb:=hKb (mem_image_of_mem _ hHz)
    rw [hJeq,hAeq hzA,hBeq hzB,←iterate_add_apply,Nat.sub_add_cancel hin.le,
      ←iterate_add_apply,Nat.sub_add_cancel hin.le]
    exact (hConj z (hKU hz)).symm
  have hImgJ:J '' ((criticalIter d a)^[i] '' littleFill Ta.L)=((criticalIter d b)^[i] '' littleFill Tb.L):=by
    ext y
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      rw [hTransfer z hz]
      exact mem_image_of_mem _ (hImg ▸ mem_image_of_mem H hz)
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨u,hu,rfl⟩:z∈H '' littleFill Ta.L:=hImg.symm ▸ hz
      exact ⟨_,mem_image_of_mem _ hu,hTransfer u hu⟩

  let f:=criticalIter d a
  let g:=criticalIter d b
  let Ka:=f^[i] '' littleFill Ta.L
  let Kb:=g^[i] '' littleFill Tb.L
  have hKaInv:MapsTo (f^[n]) Ka Ka:=by
    rintro _ ⟨u,hu,rfl⟩
    rw [←iterate_add_apply,add_comm n i,iterate_add_apply]
    exact mem_image_of_mem _ (littleFill_return_invariant Ta.L hu)
  have hKbInv:MapsTo (g^[n]) Kb Kb:=by
    rintro _ ⟨u,hu,rfl⟩
    rw [←iterate_add_apply,add_comm n i,iterate_add_apply]
    exact mem_image_of_mem _ (littleFill_return_invariant Tb.L hu)
  let W:=Wa∩(f^[n])⁻¹' Wa∩(A⁻¹' U)∩J⁻¹' (Wb∩(g^[n])⁻¹' Wb)
  have hW:IsOpen W:=((hWao.inter (hWao.preimage (return_continuous d a n))).inter
    (hU.preimage hA.1.1.continuous)).inter
      ((hWbo.inter (hWbo.preimage (return_continuous d b n))).preimage hJ.1.1.continuous)
  have hKW:Ka⊆W:=by
    intro z hz
    have hJz:J z∈Kb:=by change J z∈(criticalIter d b)^[i] '' littleFill Tb.L;exact hImgJ ▸ mem_image_of_mem J hz
    exact ⟨⟨⟨hKa hz,hKa (hKaInv hz)⟩,hKU (hAImg ▸ mem_image_of_mem A hz)⟩,
      hKb hJz,hKb (hKbInv hJz)⟩
  refine ⟨J,bJ,hJ,hImgJ,hTransfer,fun he=>False.elim (hi he),W,hW,hKW,?_,?_⟩
  · intro z hz
    apply hB.1.1.injective
    have hAz:A z=f^[n-i] z:=hAeq hz.1.1.1
    have hAF:A (f^[n] z)=f^[n] (A z):=by
      rw [hAeq hz.1.1.2,hAz,←iterate_add_apply,add_comm (n-i) n,iterate_add_apply]
    have hBZ:B (J z)=g^[n-i] (J z):=hBeq hz.2.1
    have hBF:B (g^[n] (J z))=g^[n] (B (J z)):=by
      rw [hBeq hz.2.2,hBZ,←iterate_add_apply,add_comm (n-i) n,iterate_add_apply]
    rw [hBF,hJeq,hJeq,hAF]
    exact hConj (A z) hz.1.2
  · intro z hz
    rw [←hAeq hz.1.1.1,←hBeq hz.2.1,hJeq]

end GeneralMultibrot.ActualAKLSOpenPhaseTailComparison
