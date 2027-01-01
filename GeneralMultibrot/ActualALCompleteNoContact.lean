/-
Private general-degree Multibrot AL6.3, no-contact, zero-essential
actual topology. The complete physical original path starts and ends
in the same old periodic flower, and is represented by a trivial or
one-mark hop of the selected actual fine island. The full old
representative CANNOT approach its far ideal line (derived from the
literal physical terminal access and compact one-hole compression),
and its original real side class is trivial or a hop, derived from
the complete old global-ray census and the actual occupied two-side
condition. No artificial branch labels and no side-collapse premise.
-/
module
public import GeneralMultibrot.ActualALNoContactRayCensus
public import GeneralMultibrot.ActualALOldFineMarkSeparation
public import GeneralMultibrot.CanonicalActualTerminalAccessPhase

@[expose] public section
open Set Filter Topology Complex Function Bornology unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualALNoContactRayCensus GeneralMultibrot.ActualALOldFineMarkSeparation
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualDynamicalSectorSeparation
noncomputable section
namespace GeneralMultibrot.ActualALCompleteNoContact
set_option maxHeartbeats 2200000

theorem actual_AL_completed_no_contact_nonessential {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {K A O Y Z M M':Set ℂ}
    (hK:IsCompact K)(hKn:K.Nonempty)(hA:IsCompact A)
    (hKF:K⊆filledJuliaSet d c)(hAF:A⊆filledJuliaSet d c)(hKA:K⊆A)
    (hO:IsOpen O)(hOs:IsSimplyConnected O)(hOb:IsBounded O)(hAO:A⊆O)
    (hYK:Y⊆Kᶜ)(hZA:Z⊆Aᶜ)(hZY:Z⊆Y)(hOY:O\K⊆Y)(hOZ:O\A⊆Z)
    {φ θ ψ ξ P Q:ℂ→ℂ}{h k e:ℝ}
    (EC:ExteriorPair K φ θ)(EF:ExteriorPair A ψ ξ)
    (C:UniversalEnd Y (𝓝ˢ K) θ Q k)(F:UniversalEnd Z (𝓝ˢ A) ξ P h)
    (RC:ReflectedOrdinaryEnd θ Q k)(RF:ReflectedOrdinaryEnd ξ P h)
    (hMK:M⊆K)(hMM:M⊆M')(hFin:(actualRayLandingPairs hd c M).Finite)
    (hN:(actualRayLandingPairs hd c M).Nonempty)
    (hTwo:∀p∈M,∀a b:ℝ,a<b→b<a+1→
      Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>] 0) (𝓝 p)→
      Tendsto (fun t=>physicalStrip hd c (t,b)) (𝓝[>] 0) (𝓝 p)→
      (K∩connectedComponentIn (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ
        (physicalStrip hd c (1,(a+b)/2))).Nonempty∧
      (K∩connectedComponentIn (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ
        (physicalStrip hd c (1,(b+a+1)/2))).Nonempty)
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
    (β:ProperIdealPath k 0 e (Ioo c₀ d₀) (Ioo c₁ d₁))
    {s t:ℂ}(γ:Path s t)(ht:t∈K)
    (hP:∀v∈Ioo (0:I) 1,P (α.path v)=γ v)
    (hQ:∀v∈Ioo (0:I) 1,Q (β.path v)=γ v)
    (hHop:(a₀=a₁∧b₀=b₁)∨b₀=a₁∨b₁=a₀):
    e=0∧((c₀=c₁∧d₀=d₁)∨d₀=c₁∨d₁=c₀):=by
  have he:=actual_AL_no_contact_from_completed_path_old_trivial hK hKn hKA hAO hO hOs hOb
    hYK hZA hZY hOY EC C F RC α β γ ht hP hQ
  subst e
  exact ⟨rfl,actual_AL_no_contact_from_physical_ray_census hd hc hK hKn hA hKF hAF hKA hO hOs hOb
    hAO hYK hZA hZY hOY hOZ EC EF C F RC RF hMK hMM hFin hN
    (actual_AL_old_rays_separate_in_fine hd hc hA hAF hMK hKA EF hTwo)
    hFa hFb hCa hCb α β (fun v hv=>(hP v hv).trans (hQ v hv).symm) hHop⟩

end GeneralMultibrot.ActualALCompleteNoContact
