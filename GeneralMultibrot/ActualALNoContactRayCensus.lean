/-
Private general-degree Multibrot AL6.3. Original global no-contact
side relation with the complete ACTUAL landed ray census, no
abstract phase-set input. The required ray-access separation is
exactly the true geometric occupied-side property already proved
for old periodic bushes; all rays, phases and first exits are
then constructed by ActualALClosedRayFamily.
-/
module
public import GeneralMultibrot.ActualALClosedRayFamily
public import GeneralMultibrot.CanonicalActualALNoContactGlobal

@[expose] public section
open Set Filter Topology Complex Function Bornology unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualALClosedRayFamily
noncomputable section
namespace GeneralMultibrot.ActualALNoContactRayCensus
set_option maxHeartbeats 1900000

theorem actual_AL_no_contact_from_physical_ray_census {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {K A O Y Z M M':Set ℂ}
    (hK:IsCompact K)(hKn:K.Nonempty)(hA:IsCompact A)
    (hKF:K⊆filledJuliaSet d c)(hAF:A⊆filledJuliaSet d c)(hKA:K⊆A)
    (hO:IsOpen O)(hOs:IsSimplyConnected O)(hOb:IsBounded O)(hAO:A⊆O)
    (hYK:Y⊆Kᶜ)(hZA:Z⊆Aᶜ)(hZY:Z⊆Y)(hOY:O\K⊆Y)(hOZ:O\A⊆Z)
    {φ θ ψ ξ P Q:ℂ→ℂ}{h k:ℝ}
    (EC:ExteriorPair K φ θ)(EF:ExteriorPair A ψ ξ)
    (C:UniversalEnd Y (𝓝ˢ K) θ Q k)(F:UniversalEnd Z (𝓝ˢ A) ξ P h)
    (RC:ReflectedOrdinaryEnd θ Q k)(RF:ReflectedOrdinaryEnd ξ P h)
    (hMK:M⊆K)(hMM:M⊆M')(hFin:(actualRayLandingPairs hd c M).Finite)
    (hN:(actualRayLandingPairs hd c M).Nonempty)
    (hSeparate:∀v∈actualRayLandingPairs hd c M,∀w∈actualRayLandingPairs hd c M,v≠w→
      ∀q:ℂ,Tendsto (ξ∘rayPt (fun (p:ℂ × ℂ)=>globalChi d hd p.1 p.2) c v.1) (𝓝[>] (0:ℝ)) (𝓝 q)→
        ¬Tendsto (ξ∘rayPt (fun (p:ℂ × ℂ)=>globalChi d hd p.1 p.2) c w.1) (𝓝[>] (0:ℝ)) (𝓝 q))
    {a₀ b₀ a₁ b₁ c₀ d₀ c₁ d₁:ℝ}
    (hFa:a₀∈actualRealRayMarks hd c M' RF∧b₀∈actualRealRayMarks hd c M' RF∧
      Disjoint (actualRealRayMarks hd c M' RF) (Ioo a₀ b₀))
    (hFb:a₁∈actualRealRayMarks hd c M' RF∧b₁∈actualRealRayMarks hd c M' RF∧
      Disjoint (actualRealRayMarks hd c M' RF) (Ioo a₁ b₁))
    (hCa:c₀∈actualRealRayMarks hd c M RC∧d₀∈actualRealRayMarks hd c M RC∧
      Disjoint (actualRealRayMarks hd c M RC) (Ioo c₀ d₀))
    (hCb:c₁∈actualRealRayMarks hd c M RC∧d₁∈actualRealRayMarks hd c M RC∧
      Disjoint (actualRealRayMarks hd c M RC) (Ioo c₁ d₁))
    (α:ProperIdealPath h 0 0 (Ioo a₀ b₀) (Ioo a₁ b₁))
    (β:ProperIdealPath k 0 0 (Ioo c₀ d₀) (Ioo c₁ d₁))
    (hPhys:∀t∈Ioo (0:I) 1,P (α.path t)=Q (β.path t))
    (hHop:(a₀=a₁∧b₀=b₁)∨b₀=a₁∨b₁=a₀):
    (c₀=c₁∧d₀=d₁)∨d₀=c₁∨d₁=c₀:=by
  obtain ⟨m,γ,q,q',γc,γzero,γone,γmap,γout,γinj,hq,hq',hFine,hCoarse,hDistinct,hFM,hCM⟩:=
    actual_AL_closed_ray_family hd hc hK hA hKF hAF hKA hAO hO hOb hMK hMM EC EF hFin hN hSeparate
  have hFSet:actualRealRayMarks hd c M' RF=RF.axisPhase ⁻¹' physicalMarkPhases hd c M' ξ:=by
    ext x;exact physical_mark_phase_iff hd RF x
  have hCSet:actualRealRayMarks hd c M RC=RC.axisPhase ⁻¹' physicalMarkPhases hd c M θ:=by
    ext x;exact physical_mark_phase_iff hd RC x
  rw [hFSet] at hFa hFb
  rw [hCSet] at hCa hCb
  exact actual_AL_no_contact_global_class hK hKn hA hKA hO hOs hOb hAO hYK hZA hZY hOY hOZ EC EF C F RC RF
    γ γc γzero γone γmap γout γinj q q' hq hq' hFine hCoarse hDistinct _ _ hFM hCM hFa hFb hCa hCb α β hPhys hHop

end GeneralMultibrot.ActualALNoContactRayCensus
