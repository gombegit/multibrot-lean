/- Cmp finite raw cap transfer on the actual physical plane.
The two endpoint rays are literal marked rays; raising the
equipotential lets the common exterior map transport the
middle arc. No map of the actual filled bush by the QC
comparison is postulated. -/
module
public import GeneralMultibrot.ActualB13PhysicalRayCapClass
public import GeneralMultibrot.ActualB13LandedPathClassOperations
public import GeneralMultibrot.ActualB13FiniteHorizonPaths
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1

theorem actual_rank_cap_height_class {d:ℕ}(hd:2≤d){c x y:ℂ}
    (hc:c∈multibrotSet d){A B h₀ h₁:ℝ}(hA:A∈landingAngles d hd c x)
    (hB:B∈landingAngles d hd c y)(hh₀:0<h₀)(hh₁:0<h₁)
    {Z:Set ℂ}(hZ:Z⊆filledJuliaSet d c)(hx:x∉Z)(hy:y∉Z):
    Lnd Zᶜ (physicalRankCap hd c x y A B h₀) (physicalRankCap hd c x y A B h₁):=by
  obtain ⟨G,Gc,G0,G1,Gf,Gm⟩:=actual_physical_rank_cap_height_homotopy hd hc hA hB hh₀ hh₁ hZ hx hy
  refine ⟨G,Gc,fun z hz=>Gm z ⟨hz.1,landed_sub hz.2⟩,fun t ht=>⟨G0 t ht,G1 t ht⟩,?_⟩
  intro s hs
  simpa[physicalRankCap] using Gf s hs

theorem actual_finite_postcritical_complement_transport {d N:ℕ}{a b:ℂ}(Q:ℂ≃ₜℂ)
    (hMk:∀k∈Icc (1:ℕ) N,Q (criticalOrbit d a k)=criticalOrbit d b k):
    MapsTo Q (finitePostcritical d a N)ᶜ (finitePostcritical d b N)ᶜ:=by
  intro z hz h
  obtain ⟨k,hk,he⟩:=h
  exact hz ⟨k,hk,Q.injective ((hMk k hk).trans he)⟩

theorem actual_paired_physical_rank_cap_class {d:ℕ}(hd:2≤d)
    {a b x y x' y':ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {A B h₀ h₁ H:ℝ}(hh₀:0<h₀)(hh₁:0<h₁)
    (hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a y)
    (hA':A∈landingAngles d hd b x')(hB':B∈landingAngles d hd b y')
    {Z Z':Set ℂ}(hZ:Z⊆filledJuliaSet d a)(hZ':Z'⊆filledJuliaSet d b)
    (hx:x∉Z)(hy:y∉Z)(hx':x'∉Z')(hy':y'∉Z')
    (Q:ℂ≃ₜℂ)(hMap:MapsTo Q Zᶜ Z'ᶜ)
    (hRayA:∀t≥0,Q (landedPhysicalRay hd a x A t)=landedPhysicalRay hd b x' A t)
    (hRayB:∀t≥0,Q (landedPhysicalRay hd a y B t)=landedPhysicalRay hd b y' B t)
    (hOuter:∀t≥H,∀θ:ℝ,Q (physicalStrip hd a (t,θ))=physicalStrip hd b (t,θ)):
    Lnd Z'ᶜ (Q∘physicalRankCap hd a x y A B h₀) (physicalRankCap hd b x' y' A B h₁):=by
  let h:=3*(max H 0+1)
  have hh:0<h:=by dsimp[h];have:=le_max_right H 0;linarith
  have hH:H≤h/3:=by dsimp[h];have:=le_max_left H 0;linarith
  have S:=
    (actual_rank_cap_height_class hd ha hA hB hh₀ hh hZ hx hy).comp Q.continuous hMap
  have T:=actual_rank_cap_height_class hd hb hA' hB' hh hh₁ hZ' hx' hy'
  have hEq:=actual_physical_rank_cap_high_alignment hd hh hH hRayA hRayB hOuter
  exact S.trans (T.congr (fun t ht=>(hEq t ht).symm) (fun t ht=>rfl))

/-- The true finite orbit prefix is enough for Cmp; preperiodic
rank endpoints are proved safe using their genuine exact return. -/
theorem actual_paired_finite_rank_cap_class {d N:ℕ}(hd:2≤d)
    {a b x y x' y':ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {A B h₀ h₁ H:ℝ}(hh₀:0<h₀)(hh₁:0<h₁)
    (hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a y)
    (hA':A∈landingAngles d hd b x')(hB':B∈landingAngles d hd b y')
    (hx:x∉positivePostcritical d a)(hy:y∉positivePostcritical d a)
    (hx':x'∉positivePostcritical d b)(hy':y'∉positivePostcritical d b)
    (Q:ℂ≃ₜℂ)(hMk:∀k∈Icc (1:ℕ) N,Q (criticalOrbit d a k)=criticalOrbit d b k)
    (hRayA:∀t≥0,Q (landedPhysicalRay hd a x A t)=landedPhysicalRay hd b x' A t)
    (hRayB:∀t≥0,Q (landedPhysicalRay hd a y B t)=landedPhysicalRay hd b y' B t)
    (hOuter:∀t≥H,∀θ:ℝ,Q (physicalStrip hd a (t,θ))=physicalStrip hd b (t,θ)):
    Lnd (finitePostcritical d b N)ᶜ (Q∘physicalRankCap hd a x y A B h₀)
      (physicalRankCap hd b x' y' A B h₁):=
  actual_paired_physical_rank_cap_class hd ha.1 hb.1 hh₀ hh₁ hA hB hA' hB'
    ((finitePostcritical_subset_positive d a N).trans (actual_positive_postcritical_in_filled hd ha.1))
    ((finitePostcritical_subset_positive d b N).trans (actual_positive_postcritical_in_filled hd hb.1))
    (fun e=>hx (finitePostcritical_subset_positive d a N e))
    (fun e=>hy (finitePostcritical_subset_positive d a N e))
    (fun e=>hx' (finitePostcritical_subset_positive d b N e))
    (fun e=>hy' (finitePostcritical_subset_positive d b N e))
    Q (actual_finite_postcritical_complement_transport Q hMk) hRayA hRayB hOuter

end GeneralMultibrot.ActualNormalizedFilledEnd
