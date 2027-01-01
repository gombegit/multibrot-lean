/- Private general-degree Multibrot AL6.3. Actual peripheral
essential internal replacement, with exact signed relative turn and
true marked source contacts. -/
module
public import GeneralMultibrot.CanonicalActualALAlignedPeripheralInverse
public import GeneralMultibrot.CanonicalActualALEssentialInternalGeometry
public import GeneralMultibrot.CanonicalActualIntrinsicWideRealization

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALCoverPinning GeneralMultibrot.CanonicalActualALAlignedPeripheralInverse GeneralMultibrot.CanonicalActualALAlignedIntrinsicInverse
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList GeneralMultibrot.CanonicalActualIntrinsicWideRealization
open GeneralMultibrot.CanonicalActualHopMarkCount
noncomputable section
namespace GeneralMultibrot.CanonicalActualALInvariantPeripheralGap
set_option maxHeartbeats 2200000

/-- Genuine same-flower essential replacement fixed at both physical
old contacts, after actual marked inverse alignment. -/
theorem actual_AL_invariant_peripheral_gap_fixed_end {d:ℕ}(hd:2≤d){c:ℂ}
    {κ:Type*}{Y Y' Z K M:Set ℂ}{N':κ→Filter ℂ}{Q:κ→ℂ→ℂ}{h:ℝ}{k:κ→ℝ}
    {P:ℂ→ℂ}{m:ℕ}(l u:κ→Fin m→ℝ)(b:PeripheralDatum κ m)
    (hZ:IsOpen Z)(hYZ:Y⊆Z)(hKF:K⊆filledJuliaSet d c)(hYK:Y⊆Kᶜ)
    {φ θ P₀:ℂ→ℂ}{k₀:ℝ}{N₀:Filter ℂ}
    (E:ExteriorPair K φ θ)(A:AF Y (𝓝ˢ K) P h)
    (A':AF Y' (N' b.endId) (Q b.endId) (k b.endId))
    (R:ReflectedOrdinaryEnd θ P h)(B:AF Z N₀ P₀ k₀)
    {F:ℂ→ℂ}(L:MarkedCoverIso P (Q b.endId) F h (k b.endId))
    {M':Set ℝ}(hMarks:∀x:ℝ,x∈actualRealRayMarks hd c M R↔L.b x∈M')
    (hPer:∀x:ℝ,∀s:ℤ,x∈M'↔x+s∈M')
    {l₀ u₀ l₁ u₁:ℝ}
    (hS₀:ConsecutiveRealMarked (actualRealRayMarks hd c M R) l₀ u₀)
    (hS₁:ConsecutiveRealMarked (actualRealRayMarks hd c M R) l₁ u₁)
    (n:ℤ)
    (hC₀:ConsecutiveRealMarked M' (l b.endId b.left+n) (u b.endId b.left+n))
    (hC₁:ConsecutiveRealMarked M' (l b.endId b.right+(n+b.turn:ℤ)) (u b.endId b.right+(n+b.turn:ℤ)))
    (α:ProperIdealPath h 0 0 univ univ)(τ:ProperIdealPath (k b.endId) 0 0 univ univ)
    {s t:S k₀}(γ:Path s t)(hOriginal:∀v∈Ioo (0:I) 1,P (α.path v)=P₀ (γ v))
    (hPhys:∀v∈Ioo (0:I) 1,Q b.endId (τ.path v)=F (P (α.path v)))
    (hNear:(α.path 0).re∈Ioo l₀ u₀)(hFar:(α.path 1).re∈Ioo l₁ u₁)
    (hNear':(τ.path 0).re∈Ioo (l b.endId b.left+n) (u b.endId b.left+n))
    (hFar':(τ.path 1).re∈Ioo (l b.endId b.right+(n+b.turn:ℤ)) (u b.endId b.right+(n+b.turn:ℤ)))
    {BadPre Bad:Set ℂ}(hBadPre:IsClosed BadPre)(hSafe:MapsTo F (Y∩BadPre) Bad)
    (hContact:ActualEssentialContactNeighborhood hd c K M (Z\BadPre) (φ:=φ) R (P₀ s))
    (hContact':ActualEssentialContactNeighborhood hd c K M (Z\BadPre) (φ:=φ) R (P₀ t))
    (γ':C(I,ℂ))(hRep:actualIntrinsicPathRep (P:=Q) (h:=k) l u (Sum.inr b) γ')
    (hAvoid:∀v∈Ioo (0:I) 1,γ' v∉Bad):
    ∃δ:Path ((B.maps.restrict:S k₀→Z) s) ((B.maps.restrict:S k₀→Z) t),
      (∀v,(δ v:ℂ)∈Z\BadPre)∧(γ.map (B.actual_cover hZ).continuous).Homotopic δ:=by
  obtain ⟨β,hβ0,hβ1,_,hβAvoid⟩:=actual_AL_aligned_intrinsic_peripheral_inverse l u b A' L
    hMarks hPer hS₀ hS₁ n hC₀ hC₁ α τ hPhys hNear hFar hNear' hFar' γ' hRep hAvoid
  have hβ(v:I)(hv:v∈Ioo (0:I) 1):P (β.path v)∈Z\BadPre:=by
    have he:=A.maps (β.interior v hv)
    exact ⟨hYZ he,fun h=>hβAvoid v hv (hSafe ⟨he,h⟩)⟩
  exact actual_AL_essential_internal_fixed_end hd hZ hYZ (hZ.sdiff hBadPre) hKF hKF hYK hYK
    E E A A R R B (identityEndLift P h) α β γ hOriginal hβ hContact hContact'
    hS₀.2.2.symm hS₁.2.2.symm hNear hβ0 hFar hβ1
    (by simpa using actual_proper_lower_finish_limit α)
    (by simpa using actual_proper_lower_finish_limit β)

end GeneralMultibrot.CanonicalActualALInvariantPeripheralGap
