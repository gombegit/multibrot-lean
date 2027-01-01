/- Reusable exact periodic-end coarse slide for a true fine
marked essential representative. Keeps all actual physical
one-hole geometry, old global ray census, same selected fine
class, and coarse/fine deck normalization bundled for either
end. This is used twice for no-contact whole essential classes. -/
module
public import GeneralMultibrot.ActualALEssentialPrefixRayCensus
public import GeneralMultibrot.ActualALPeriodicEndCase
public import GeneralMultibrot.ActualALOldFineMarkSeparation

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualALEssentialPrefixRayCensus GeneralMultibrot.ActualALPeriodicEndCase
open GeneralMultibrot.ActualALOldFineMarkSeparation GeneralMultibrot.ActualALClosedRayFamily
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualRayStripPullback
noncomputable section
namespace GeneralMultibrot.ActualALPeriodicEndpointSlide
set_option maxHeartbeats 1800000

/-- All actual near geometric data, independent of the chosen
essential representative and its other endpoint. -/
structure Endpoint {d:ℕ}(hd:2≤d)(c:ℂ)
    (Y Z A M':Set ℂ)(P Q:ℂ→ℂ)(h k:ℝ)(ξ:ℂ→ℂ) where
  K:Set ℂ
  O:Set ℂ
  M:Set ℂ
  W:Set ℂ
  η:ℝ→ℂ
  φ:ℂ→ℂ
  θ:ℂ→ℂ
  ψ:ℂ→ℂ
  EC:ExteriorPair K φ θ
  EF:ExteriorPair A ψ ξ
  C:UniversalEnd Y (𝓝ˢ K) θ Q k
  F:UniversalEnd Z (𝓝ˢ A) ξ P h
  RC:ReflectedOrdinaryEnd θ Q k
  RF:ReflectedOrdinaryEnd ξ P h
  Kcompact:IsCompact K
  Knonempty:K.Nonempty
  Acompact:IsCompact A
  Kfilled:K⊆filledJuliaSet d c
  Afilled:A⊆filledJuliaSet d c
  Ksub:K⊆A
  Oopen:IsOpen O
  Osc:IsSimplyConnected O
  Obounded:Bornology.IsBounded O
  AO:A⊆O
  YK:Y⊆Kᶜ
  ZA:Z⊆Aᶜ
  ZY:Z⊆Y
  OY:O\K⊆Y
  OZ:O\A⊆Z
  MK:M⊆K
  MM:M⊆M'
  finiteRays:(actualRayLandingPairs hd c M).Finite
  nonemptyRays:(actualRayLandingPairs hd c M).Nonempty
  occupied:∀p∈M,∀a b:ℝ,a<b → b<a+1 →
      Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>] 0) (𝓝 p) →
      Tendsto (fun t=>physicalStrip hd c (t,b)) (𝓝[>] 0) (𝓝 p) →
      (K∩connectedComponentIn (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ (physicalStrip hd c (1,(a+b)/2))).Nonempty∧
      (K∩connectedComponentIn (actualClosedRay hd c a p∪actualClosedRay hd c b p)ᶜ (physicalStrip hd c (1,(b+a+1)/2))).Nonempty
  periodicCase:∀ p∈K,p∉M'→ActualPeriodicEndCase hd c K A M' W η (ψ:=ψ) RF p

/-- Exact same near periodic marked side of the original coarse
representative for another actual fine proper class with matching
consecutive mark interval. Physical new endpoint periodicity is
derived from the true same fine side and actual fan geometry. -/
theorem actual_AL_endpoint_slide {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {Y Z A M':Set ℂ}{P Q:ℂ→ℂ}{h k:ℝ}{ξ:ℂ→ℂ}
    (E:Endpoint hd c Y Z A M' P Q h k ξ)
    {e f g:ℝ}{J L J' L' J₀ L₀:Set ℝ}
    (α:ProperIdealPath h 0 e J L)(β:ProperIdealPath h 0 f J' L')
    (coarse:ProperIdealPath k 0 g J₀ L₀)
    {p q p' q':ℂ}(old:Path p q)(new:Path p' q')
    (hp:p∈E.K)(hpNo:p∉M')(hp':p'∈A)(hpNo':p'∉M')
    (hOldFine:∀t∈Ioo (0:I) 1,old t=P (α.path t))
    (hNewFine:∀t∈Ioo (0:I) 1,new t=P (β.path t))
    (hOldCoarse:∀t∈Ioo (0:I) 1,Q (coarse.path t)=old t)
    {l u a b:ℝ}(hS:l∈actualRealRayMarks hd c M' E.RF∧u∈actualRealRayMarks hd c M' E.RF∧Disjoint (actualRealRayMarks hd c M' E.RF) (Ioo l u))
    (hC:a∈actualRealRayMarks hd c E.M E.RC∧b∈actualRealRayMarks hd c E.M E.RC∧Disjoint (actualRealRayMarks hd c E.M E.RC) (Ioo a b))
    (hα:(α.path 0).re∈Ioo l u)(hβ:(β.path 0).re∈Ioo l u)
    (hab:a<b)(hb1:b<a+1)(hx:(coarse.path 0).re∈Ioo a b)
    {D:Set ℂ}(hAvoid:∀t∈Ioo (0:I) 1,new t∈D):
    ∃U:ℂ→ℂ,DifferentiableOn ℂ U (S h)∧MapsTo U (S h) (S k)∧(∀z∈S h,Q (U z)=P z)∧
      (∀t∈Ioo (0:I) 1,U (α.path t)=coarse.path t)∧
      ∃y∈Ioo a b,Tendsto (U∘(actualProperPath β).extend) (𝓝[>] (0:ℝ)) (𝓝[S k] (y:ℂ)):=by
  have hpK:=actual_periodic_replacement_endpoint E.EF E.F.af E.ZA α β old new hOldFine hNewFine hp hp'
    (E.periodicCase p hp hpNo) hS.2.2 hα hβ
  have hpN:p'∉E.M:=fun he=>hpNo' (E.MM he)
  have hz:((coarse.path 0).re:ℂ)=coarse.path 0:=by apply Complex.ext <;> simp[coarse.start.2]
  let coarseP:Path ((coarse.path 0).re:ℂ) (coarse.path 1):=(actualProperPath coarse).cast hz rfl
  exact actual_AL_essential_prefix_from_physical_ray_census hd hc E.Kcompact E.Knonempty E.Acompact E.Kfilled E.Afilled E.Ksub
    E.Oopen E.Osc E.Obounded E.AO E.YK E.ZA E.ZY E.OY E.OZ E.EC E.EF E.C E.F E.RC E.RF E.MK E.MM E.finiteRays E.nonemptyRays
    (actual_AL_old_rays_separate_in_fine hd hc E.Acompact E.Afilled E.MK E.Ksub E.EF E.occupied)
    hS hC α β hα hβ hab hb1 hx old new coarseP hpK hpN hOldFine hNewFine
    (fun t ht=>coarse.interior t ht) hOldCoarse hAvoid

end GeneralMultibrot.ActualALPeriodicEndpointSlide
