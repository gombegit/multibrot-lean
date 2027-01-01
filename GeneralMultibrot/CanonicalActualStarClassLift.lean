/-
Private general-degree Multibrot S1. Lift a true base-star
representative of the image flower class back into the ORIGINAL
source flower arc via its actual two physical marked-cover
transitions. The result lies entirely in a single actual
preimage component of that base star, with exact proper
ideal endpoints, rather than an assumed purely combinatorial
source-star label. No peripheral degree factor enters.
-/
module
public import GeneralMultibrot.CanonicalActualALAlignedCover
public import GeneralMultibrot.CanonicalActualEssentialInverseGap

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALCoverPinning GeneralMultibrot.CanonicalActualALAlignedCover
noncomputable section
namespace GeneralMultibrot.CanonicalActualStarClassLift
set_option maxHeartbeats 2400000

theorem actual_lift_star_flower_class {ι κ:Type*}
    {Y Y':Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y N P h)(HT:Sys Y' N' Q k)
    (a:Arc P h)(b:Arc Q k){F:ℂ→ℂ}
    (L:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    (M:MarkedCoverIso (P a.f) (Q b.f) F (h a.f) (k b.f))
    (hSq:∀z∈S (h a.e),b.T (L.T z)=M.T (a.T z))
    {J K:Set ℝ}(α:ProperIdealPath (k b.e) 0 (k b.e) J K)
    (x y:ℝ)(hx:α.path 0=(x:ℂ))
    (hy:Tendsto (b.T∘(actualProperPath α).extend) (𝓝[<] (1:ℝ)) (𝓝[S (k b.f)] (y:ℂ)))
    {D:Set ℂ}(hD:∀t∈Ioo (0:I) 1,Q b.e (α.path t)∈D):
    ∃β:ProperIdealPath (h a.e) 0 (h a.e) univ a.J,
      (∀t∈Ioo (0:I) 1,F (P a.e (β.path t))=Q b.e (α.path t))∧
      ∃z∈F⁻¹'D,∀t∈Ioo (0:I) 1,P a.e (β.path t)∈connectedComponentIn (F⁻¹'D) z:=by
  have hhy:Tendsto (fun t:ℝ=>b.T ((actualProperPath α).extend t+(0:ℤ))) (𝓝[<] 1)
      (𝓝[S (k b.f)] (y:ℂ)):=by simpa [Function.comp_def] using hy
  obtain ⟨β,_,hβ,hEnd,hFar⟩:=actual_nontrivial_essential_inverse_gap HS HT a b
    L.Rd L.Rm L.Tm L.TR M.Tm M.Rm M.RT hSq α 0
    (by simpa using hx) hhy (L.alo x) (M.alo y)
  let β':ProperIdealPath (h a.e) 0 (h a.e) univ a.J:=
    ⟨β.path,β.interior,β.start,⟨hEnd,β.finish.2⟩⟩
  have hPhys(t:I)(ht:t∈Ioo (0:I) 1):F (P a.e (β'.path t))=Q b.e (α.path t):=by
    rw [show β'.path=β.path from rfl,hβ t ht]
    simp only [Int.cast_zero,add_zero]
    rw [←L.phys _ (L.Rm (α.interior t ht)),L.TR _ (α.interior t ht)]
  have hPc:ContinuousOn (P a.e∘β'.path) (Ioo (0:I) 1):=
    (HS.af a.e).diff.continuousOn.comp β'.path.continuous.continuousOn β'.interior
  have hPS:MapsTo (P a.e∘β'.path) (Ioo (0:I) 1) (F⁻¹'D):=by
    intro t ht
    change F (P a.e (β'.path t))∈D
    rw [hPhys t ht];exact hD t ht
  let t₀:I:=⟨1/2,by norm_num,by norm_num⟩
  have ht₀:t₀∈Ioo (0:I) 1:=by change (0:ℝ)<1/2∧(1/2:ℝ)<1;norm_num
  let z:=P a.e (β'.path t₀)
  have hz:z∈F⁻¹'D:=hPS ht₀
  have hConn:IsPreconnected ((P a.e∘β'.path) '' Ioo (0:I) 1):=isPreconnected_Ioo.image _ hPc
  have hIn:((P a.e∘β'.path) '' Ioo (0:I) 1)⊆connectedComponentIn (F⁻¹'D) z:=
    hConn.subset_connectedComponentIn ⟨t₀,ht₀,rfl⟩ hPS.image_subset
  exact ⟨β',hPhys,z,hz,fun t ht=>hIn ⟨t,ht,rfl⟩⟩

/-- The global two-end alignment is derived by pinning the
actual ORIGINAL pair of source and image paths. In particular
the selected physical star component is attached to the exact
old lifted flower class, not to some uncalibrated inverse. -/
theorem actual_lift_star_flower_class_from_original {ι κ:Type*}
    {Y Y':Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y N P h)(HT:Sys Y' N' Q k)
    (a:Arc P h)(b:Arc Q k){F:ℂ→ℂ}
    (L:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    (M:MarkedCoverIso (P a.f) (Q b.f) F (h a.f) (k b.f))
    {J₀ K₀ J₁ K₁:Set ℝ}(α₀:ProperIdealPath (h a.e) 0 (h a.e) J₀ K₀)
    (α₁:ProperIdealPath (k b.e) 0 (k b.e) J₁ K₁)
    (hOrig:∀t∈Ioo (0:I) 1,Q b.e (α₁.path t)=F (P a.e (α₀.path t)))
    {u v:ℝ}(hu:Tendsto (a.T∘(actualProperPath α₀).extend) (𝓝[<] (1:ℝ))
      (𝓝[S (h a.f)] (u:ℂ)))
    (hv:Tendsto (b.T∘(actualProperPath α₁).extend) (𝓝[<] (1:ℝ))
      (𝓝[S (k b.f)] (v:ℂ)))
    {J K:Set ℝ}(α:ProperIdealPath (k b.e) 0 (k b.e) J K)
    (x y:ℝ)(hx:α.path 0=(x:ℂ))
    (hy:Tendsto (b.T∘(actualProperPath α).extend) (𝓝[<] (1:ℝ)) (𝓝[S (k b.f)] (y:ℂ)))
    {D:Set ℂ}(hD:∀t∈Ioo (0:I) 1,Q b.e (α.path t)∈D):
    ∃β:ProperIdealPath (h a.e) 0 (h a.e) univ a.J,
      (∀t∈Ioo (0:I) 1,F (P a.e (β.path t))=Q b.e (α.path t))∧
      ∃z∈F⁻¹'D,∀t∈Ioo (0:I) 1,P a.e (β.path t)∈connectedComponentIn (F⁻¹'D) z:=by
  obtain ⟨_,_,L',M',_,_,_,_,hSq⟩:=actual_AL_aligned_essential_isos HS HT a b L M α₀ α₁ hOrig hu hv
  exact actual_lift_star_flower_class HS HT a b L' M' hSq α x y hx hy hD

end GeneralMultibrot.CanonicalActualStarClassLift
