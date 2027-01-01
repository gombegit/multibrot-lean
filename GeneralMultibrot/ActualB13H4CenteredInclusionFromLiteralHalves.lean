/-  Let the actual positive-return halves and the actual shared
target section meet at the true β center. The source reference
π and the inclusion Jg are then constructed on the SAME strip.
No argument that a return and an inclusion agree away from the
center is used. -/
module
public import GeneralMultibrot.ActualDLH4LiftSelectedBetaReference
public import GeneralMultibrot.ActualDLH4FixedBetaOpenFromStarSectors
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.ActualDLRealAttachment
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3200000

theorem actual_H4_centered_inclusion_from_literal_halves
    {ι κ:Type*}{Y Y' W₀ W₁ Ω:Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y N P h)(HT:Sys Y' N' Q k)(a:Arc P h)(b:Arc Q k){inc:ℂ→ℂ}
    (incd:DifferentiableOn ℂ inc Y)(incm:MapsTo inc Y Y')
    {F:ℂ→ℂ}(Fm:MapsTo F Y Y')(FC:IsCoveringMap Fm.restrict)
    (C₁:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    (C₂:MarkedCoverIso (P a.f) (Q b.f) F (h a.f) (k b.f))
    (hSq:∀z∈S (h a.e),b.T (C₁.T z)=C₂.T (a.T z))
    (ζ:ProperIdealPath (k b.e) 0 (k b.e) univ b.J)
    {p₀ p₁ β w:ℂ}(Γ₀:Path p₀ β)(Γ₁:Path p₁ β)
    (hΓ₀:∀t:I,0<t→Γ₀ t∈Y)(hΓ₁:∀t:I,0<t→Γ₁ t∈Y)
    (hRel₀:∀t:I,0<t→F (Γ₀ t)=Q b.e (ζ.path (H4half t)))
    (hRel₁:∀t:I,0<t→F (Γ₁ t)=Q b.e (ζ.path (H4farHalf t)))
    (hInc₀:∀t∈Ioo (0:I) 1,inc (Γ₀ t)∈W₀)
    (hInc₁:∀t∈Ioo (0:I) 1,inc (Γ₁ t)∈W₁)
    {P₀ P₁ L₀ L₁ Lstar:ℂ→ℂ}{h₀ h₁:ℝ}{N₀ N₁:Filter ℂ}
    (A₀:AF W₀ N₀ P₀ h₀)(A₁:AF W₁ N₁ P₁ h₁)
    (hW₀:IsOpen W₀)(hWY₀:W₀⊆Y')(hW₁:IsOpen W₁)(hWY₁:W₁⊆Y')
    (L₀d:DifferentiableOn ℂ L₀ (S h₀))(L₀m:MapsTo L₀ (S h₀) (S (k b.e)))
    (L₀e:∀z∈S h₀,Q b.e (L₀ z)=P₀ z)
    (L₁d:DifferentiableOn ℂ L₁ (S h₁))(L₁m:MapsTo L₁ (S h₁) (S (k b.f)))
    (L₁e:∀z∈S h₁,Q b.f (L₁ z)=P₁ z)
    (hΩ:IsOpen Ω)(Lc:ContinuousOn Lstar Ω)(Lm:MapsTo Lstar Ω (S (k b.e)))
    (Le:∀z∈Ω,Q b.e (Lstar z)=z)
    (hw:w∈Ω)(hAnchor:ζ.path (H4half 1)=Lstar w)
    (hPin:P a.e (C₁.R (Lstar w))=β)(hInc:inc β=w)
    (hSector₀:∀z∈Ω∩W₀,Lstar z∈L₀ '' S h₀)
    (hSector₁:∀z∈Ω∩W₁,Lstar z∈(b.T' ∘ L₁) '' S h₁)
    {r₀ r₁:ℝ}(hr₀:r₀∈Ioo 0 (h a.e))(hr₁:r₁∈Ioo 0 (h a.f))
    (hP₀:∀z∈S r₀,inc (P a.e z)∈W₀)(hP₁:∀z∈S r₁,inc (P a.f z)∈W₁):
    ∃π:ProperIdealPath (h a.e) 0 (h a.e) univ a.J,
      (∀t:I,0<t→P a.e (π.path (H4half t))=Γ₀ t)∧
      (∀t:I,0<t→P a.e (π.path (H4farHalf t))=Γ₁ t)∧
      (∀t∈Ioo (0:I) 1,C₁.T (π.path t)=ζ.path t)∧
      ∃J:ℂ→ℂ,DifferentiableOn ℂ J (S (h a.e))∧MapsTo J (S (h a.e)) (S (k b.e))∧
      (∀z∈S (h a.e),Q b.e (J z)=inc (P a.e z))∧
      J (π.path (H4half 1))=C₁.T (π.path (H4half 1))∧
      (∀z∈S r₀,J z∈L₀ '' S h₀)∧(∀z∈S r₁,J (a.T' z)∈(b.T' ∘ L₁) '' S h₁)∧
      ∀α:ProperIdealPath (h a.e) 0 (h a.e) univ a.J,
        (∀ᶠ r in 𝓝[>] (0:ℝ),J ((actualProperPath α).extend r)∈L₀ '' S h₀)∧
        (∀ᶠ r in 𝓝[<] (1:ℝ),J ((actualProperPath α).extend r)∈(b.T' ∘ L₁) '' S h₁):=by
  obtain ⟨π,hπMid,hπ₀,hπ₁,hπ⟩:=actual_H4_lift_selected_beta_reference HS HT a b Fm FC
    C₁ C₂ hSq ζ Γ₀ Γ₁ hΓ₀ hΓ₁ hRel₀ hRel₁ (by rw[hAnchor,hPin])
  have hPathπ (t : I) : actualProperPath π t = π.path t := rfl
  have hHalf:(H4half 1:I)=⟨1/2,by norm_num,by norm_num⟩:=by
    apply Subtype.ext
    norm_num[H4half]
  have hMid:inc (P a.e ((actualProperPath π).extend (1/2)))=w:=by
    rw[Path.extend_apply _ (show (1/2:ℝ)∈Icc 0 1 by norm_num),←hHalf,hPathπ,hπ₀ 1 (by norm_num),Γ₀.target,hInc]
  have hAmber:Lstar (inc (P a.e ((actualProperPath π).extend (1/2))))=
      C₁.T ((actualProperPath π).extend (1/2)):=by
    rw[hMid,Path.extend_apply _ (show (1/2:ℝ)∈Icc 0 1 by norm_num),←hHalf,hPathπ,hπMid,hAnchor]
  have hNear:∀r∈Ioo (0:ℝ) (1/2),inc (P a.e ((actualProperPath π).extend r))∈W₀:=by
    intro r hr
    let t:I:=⟨2*r,by linarith[hr.1],by linarith[hr.2]⟩
    have ht:t∈Ioo (0:I) 1:=by
      constructor
      · change 0<2*r;linarith[hr.1]
      · change 2*r<1;linarith[hr.2]
    have he:H4half t=⟨r,hr.1.le,by linarith[hr.2]⟩:=by
      apply Subtype.ext
      change (2*r)/2=r
      ring
    rw[Path.extend_apply _ (show r∈Icc 0 1 from ⟨hr.1.le,by linarith[hr.2]⟩),←he,hPathπ,hπ₀ t ht.1]
    exact hInc₀ t ht
  have hFar:∀r∈Ioo (1/2:ℝ) 1,inc (P a.e ((actualProperPath π).extend r))∈W₁:=by
    intro r hr
    let t:I:=⟨2*(1-r),by linarith[hr.2],by linarith[hr.1]⟩
    have ht:t∈Ioo (0:I) 1:=by
      constructor
      · change 0<2*(1-r);linarith[hr.2]
      · change 2*(1-r)<1;linarith[hr.1]
    have he:H4farHalf t=⟨r,by linarith[hr.1],hr.2.le⟩:=by
      apply Subtype.ext
      change 1-(2*(1-r))/2=r
      ring
    rw[Path.extend_apply _ (show r∈Icc 0 1 from ⟨by linarith[hr.1],hr.2.le⟩),←he,hPathπ,hπ₁ t ht.1]
    exact hInc₁ t ht
  obtain ⟨J,Jd,Jm,Je,hJMid,_,_,hLow₀,hLow₁,hTail⟩:=
    actual_H4_fixed_beta_open_reference_from_star_sectors HS HT a b incd incm C₁
      A₀ A₁ hW₀ hW₁ hWY₀ hWY₁ L₀d L₀m L₀e L₁d L₁m L₁e Lc Lm Le π
      (show (1/2:ℝ)∈Ioo 0 1 by norm_num) hΩ (hMid.symm ▸ hw) hAmber
      hNear hFar hSector₀ hSector₁ hr₀ hr₁ hP₀ hP₁
  refine ⟨π,hπ₀,hπ₁,hπ,J,Jd,Jm,Je,?_,hLow₀,hLow₁,hTail⟩
  rwa[hHalf,←hPathπ,←Path.extend_apply (actualProperPath π) (show (1/2:ℝ)∈Icc 0 1 by norm_num)]

end GeneralMultibrot.ActualNormalizedFilledEnd
