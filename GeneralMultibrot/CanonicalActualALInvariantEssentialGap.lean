/- Private general-degree AL6.3. The complete essential internal
gap replacement for one actual invariant target class. The original
fine gap and its literal image determine covering deck phase;
actual contact neighborhoods determine the two low collar joins.
The chosen avoiding target representative may have any equivalent
real lifts. No assumed inverse candidate, guessed corresponding
side, or coarse fixed-end homotopy remains. -/
module
public import GeneralMultibrot.CanonicalActualALAlignedIntrinsicInverse
public import GeneralMultibrot.CanonicalActualALEssentialInternalGeometry

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALCoverPinning GeneralMultibrot.CanonicalActualALAlignedIntrinsicInverse
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
noncomputable section
namespace GeneralMultibrot.CanonicalActualALInvariantEssentialGap
set_option maxHeartbeats 2400000

/-- Genuine physical essential gap avoids the *actual selected
periodic vertical* after replacement. Only its bona fide target
image on the punctured fine domain is required to lie in the
forbidden target arc. The whole closed selected source access
may continue beyond that punctured domain. -/
theorem actual_AL_invariant_nontrivial_gap_fixed_end {d:ℕ}(hd:2≤d){c:ℂ}
    {ι κ:Type*}{Y Y' Z K K' M M':Set ℂ}
    {N:ι→Filter ℂ}{N':κ→Filter ℂ}{P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y N P h)(HT:Sys Y' N' Q k)(a:Arc P h){m:ℕ}(l u:κ→Fin m→ℝ)(b:SideDatum Q k m)
    (hZ:IsOpen Z)(hYZ:Y⊆Z)(hKF:K⊆filledJuliaSet d c)(hK'F:K'⊆filledJuliaSet d c)
    (hYK:Y⊆Kᶜ)(hYK':Y⊆K'ᶜ)
    {φ θ ψ ξ P₀:ℂ→ℂ}{k₀:ℝ}{N₀:Filter ℂ}
    (E:ExteriorPair K φ θ)(E':ExteriorPair K' ψ ξ)
    (A:AF Y (𝓝ˢ K) (P a.e) (h a.e))(A':AF Y (𝓝ˢ K') (P a.f) (h a.f))
    (R:ReflectedOrdinaryEnd θ (P a.e) (h a.e))(R':ReflectedOrdinaryEnd ξ (P a.f) (h a.f))
    (B:AF Z N₀ P₀ k₀)
    {F:ℂ→ℂ}(C:MarkedCoverIso (P a.e) (Q b.arc.e) F (h a.e) (k b.arc.e))
    (C':MarkedCoverIso (P a.f) (Q b.arc.f) F (h a.f) (k b.arc.f))
    {T₀ T₁:Set ℝ}
    (hLMarks:∀x:ℝ,x∈actualRealRayMarks hd c M R↔C.b x∈T₀)
    (hMMarks:∀x:ℝ,x∈actualRealRayMarks hd c M' R'↔C'.b x∈T₁)
    (hT₀:∀x:ℝ,∀n:ℤ,x∈T₀↔x+n∈T₀)(hT₁:∀x:ℝ,∀n:ℤ,x∈T₁↔x+n∈T₁)
    {l₀ u₀ l₁ u₁:ℝ}
    (hS₀:ConsecutiveRealMarked (actualRealRayMarks hd c M R) l₀ u₀)
    (hS₁:ConsecutiveRealMarked (actualRealRayMarks hd c M' R') l₁ u₁)
    (hC₀:ConsecutiveRealMarked T₀ (l b.arc.e b.left+b.lx) (u b.arc.e b.left+b.lx))
    (hC₁:ConsecutiveRealMarked T₁ (l b.arc.f b.right+b.rx) (u b.arc.f b.right+b.rx))
    (α:ProperIdealPath (h a.e) 0 (h a.e) univ univ)(τ:ProperIdealPath (k b.arc.e) 0 (k b.arc.e) univ univ)
    {s t:S k₀}(γ:Path s t)(hOriginal:∀v∈Ioo (0:I) 1,P a.e (α.path v)=P₀ (γ v))
    (hPhys:∀v∈Ioo (0:I) 1,Q b.arc.e (τ.path v)=F (P a.e (α.path v)))
    (hNear:(α.path 0).re∈Ioo l₀ u₀)(hNear':(τ.path 0).re∈Ioo (l b.arc.e b.left+b.lx) (u b.arc.e b.left+b.lx))
    {x y:ℝ}(hx:x∈Ioo l₁ u₁)(hy:y∈Ioo (l b.arc.f b.right+b.rx) (u b.arc.f b.right+b.rx))
    (hFar:Tendsto (a.T∘(actualProperPath α).extend) (𝓝[<] (1:ℝ)) (𝓝[S (h a.f)] (x:ℂ)))
    (hFar':Tendsto (b.arc.T∘(actualProperPath τ).extend) (𝓝[<] (1:ℝ)) (𝓝[S (k b.arc.f)] (y:ℂ)))
    {BadPre Bad:Set ℂ}(hBadPre:IsClosed BadPre)(hSafe:MapsTo F (Y∩BadPre) Bad)
    (hContact:ActualEssentialContactNeighborhood hd c K M (Z\BadPre) (φ:=φ) R (P₀ s))
    (hContact':ActualEssentialContactNeighborhood hd c K' M' (Z\BadPre) (φ:=ψ) R' (P₀ t))
    (γ':C(I,ℂ))(hRep:actualIntrinsicPathRep l u (Sum.inl (Quotient.mk (actualSideSetoid Q k m) b)) γ')
    (hAvoid:∀v∈Ioo (0:I) 1,γ' v∉Bad):
    ∃δ:Path ((B.maps.restrict:S k₀→Z) s) ((B.maps.restrict:S k₀→Z) t),
      (∀v,(δ v:ℂ)∈Z\BadPre)∧(γ.map (B.actual_cover hZ).continuous).Homotopic δ:=by
  obtain ⟨β,hβ0,⟨z,hz,hβ1⟩,_,hβAvoid⟩:=actual_AL_aligned_intrinsic_nontrivial_inverse HS HT a l u b C C'
    hLMarks hMMarks hT₀ hT₁ hS₀ hS₁ hC₀ hC₁ α τ hPhys hNear hNear' hx hy hFar hFar' γ' hRep hAvoid
  have hβ(v:I)(hv:v∈Ioo (0:I) 1):P a.e (β.path v)∈Z\BadPre:=by
    have he:=A.maps (β.interior v hv)
    exact ⟨hYZ he,fun h=>hβAvoid v hv (hSafe ⟨he,h⟩)⟩
  exact actual_AL_essential_internal_fixed_end hd hZ hYZ (hZ.sdiff hBadPre) hKF hK'F hYK hYK'
    E E' A A' R R' B a.L α β γ hOriginal hβ hContact hContact'
    hS₀.2.2.symm hS₁.2.2.symm hNear hβ0 hx hz hFar hβ1

end GeneralMultibrot.CanonicalActualALInvariantEssentialGap
