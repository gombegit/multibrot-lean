/- Source-only. Pin the genuine normalized host section to the
annular exterior approach on a whole sufficiently low collar.
The chart may be an immersion globally; only the local physical
H-coordinate over its actual V and compact-cap identity are used.
No uniform size of this low collar is claimed or required for
the proper landed homotopy of the terminal radial completion. -/
module
public import GeneralMultibrot.ActualB13PhaseHostData
public import GeneralMultibrot.ActualFilledHostSection
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000
local notation "𝔻"=>ball (0:ℂ) 1

theorem actual_host_section_matches_physical_H_near_cap
    {Y K Ω:Set ℂ}(A:FilledEnd Y K){b:ℂ}(D:DiskCoordinates A.D b)
    {g:ℂ→ℂ}(hΩ:IsOpen Ω)(hKO:K⊆Ω)
    (hgc:ContinuousOn g Ω)(hgm:MapsTo g Ω 𝔻)
    (hPhys:∀z∈Ω,A.Q (D.φ (g z))=z)
    (hCap:∀z∈K,g z=D.ψ (A.H z)):
    ∃W:Set ℂ,IsOpen W∧K⊆W∧W⊆Ω∧W⊆A.V∧
      ∀z∈W,g z=D.ψ (A.H z):=by
  let O:=A.H '' A.V
  have hO:IsOpen O:=A.H.isOpenMap _ A.Vjordan.isOpen
  have hC:ContinuousOn (D.φ∘g) Ω:=D.φd.continuousOn.comp hgc hgm
  let W:=(Ω∩A.V)∩(D.φ∘g) ⁻¹' O
  have hW:IsOpen W:=(hC.mono inter_subset_left).isOpen_inter_preimage
    (hΩ.inter A.Vjordan.isOpen) hO
  have hKW:K⊆W:=by
    intro x hx
    refine ⟨⟨hKO hx,A.KV hx⟩,?_⟩
    change D.φ (g x)∈O
    have hHx:A.H x∈A.D:=A.HV (mem_image_of_mem A.H (A.KV hx))
    rw[hCap x hx,D.left _ hHx]
    exact mem_image_of_mem A.H (A.KV hx)
  refine ⟨W,hW,hKW,fun _ hz=>hz.1.1,fun _ hz=>hz.1.2,?_⟩
  intro x hx
  obtain ⟨z,hz,he⟩:=hx.2
  have hzX:z=x:=by
    have h:=show A.Q (A.H z)=z from A.QH hz
    rw[he,Function.comp_apply,hPhys _ hx.1.1] at h
    exact h.symm
  subst z
  have h:=congrArg D.ψ he
  rw[Function.comp_apply,D.right _ (hgm hx.1.1)] at h
  exact h.symm

theorem actual_filled_low_annulus_matches_host_section
    {Y K Ω:Set ℂ}(A:FilledEnd Y K){b:ℂ}(D:DiskCoordinates A.D b)
    {g:ℂ→ℂ}(hΩ:IsOpen Ω)(hKO:K⊆Ω)
    (hgc:ContinuousOn g Ω)(hgm:MapsTo g Ω 𝔻)
    (hPhys:∀z∈Ω,A.Q (D.φ (g z))=z)
    (hCap:∀z∈K,g z=D.ψ (A.H z)):
    ∃ε>0,∀w∈verticalStrip A.h,w.re<ε→
      A.Q (A.J (annularExp w))∈Ω∧
      g (A.Q (A.J (annularExp w)))=D.ψ (A.J (annularExp w)):=by
  obtain ⟨W,hW,hKW,hWΩ,hWV,hSection⟩:=
    actual_host_section_matches_physical_H_near_cap A D hΩ hKO hgc hgm hPhys hCap
  let O:=A.H '' W
  have hO:IsOpen O:=A.H.isOpenMap _ hW
  have hCO:A.C⊆O:=by rw[←A.HC];exact image_mono hKW
  obtain ⟨ε,hε,hLow⟩:=A.low O (hO.mem_nhdsSet.2 hCO)
  refine ⟨ε,hε,?_⟩
  intro w hw hεw
  obtain ⟨z,hz,he⟩:=hLow w hw hεw
  have hEq:A.Q (A.J (annularExp w))=z:=by
    rw[←he]
    exact A.QH (hWV hz)
  rw[hEq,←he]
  exact ⟨hWΩ hz,hSection z hz⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
