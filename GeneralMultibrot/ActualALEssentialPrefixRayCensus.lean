/-
Private general-degree Multibrot AL6.3. Original global no-contact
side relation with the complete ACTUAL landed ray census, no
abstract phase-set input. The required ray-access separation is
exactly the true geometric occupied-side property already proved
for old periodic bushes; all rays, phases and first exits are
then constructed by ActualALClosedRayFamily.
-/
module
public import GeneralMultibrot.ActualALClosedRayFamilyMarked
public import GeneralMultibrot.CanonicalActualPeriodicEssentialPrefix
public import GeneralMultibrot.CanonicalActualFiniteGapFromRays

@[expose] public section
open Set Filter Topology Complex Function Bornology unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualALClosedRayFamily
noncomputable section
namespace GeneralMultibrot.ActualALEssentialPrefixRayCensus
set_option maxHeartbeats 1900000

theorem actual_AL_essential_prefix_from_physical_ray_census {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {K A O Y Z M M':Set ℂ}
    (hK:IsCompact K)(hKn:K.Nonempty)(hA:IsCompact A)
    (hKF:K⊆filledJuliaSet d c)(hAF:A⊆filledJuliaSet d c)(hKA:K⊆A)
    (hO:IsOpen O)(hOs:IsSimplyConnected O)(hOb:IsBounded O)(hAO:A⊆O)
    (hYK:Y⊆Kᶜ)(hZA:Z⊆Aᶜ)(hZY:Z⊆Y)(hOY:O\K⊆Y)(hOZ:O\A⊆Z)
    {φ θ ψ ξ P Q:ℂ→ℂ}{h k e f:ℝ}
    (EC:ExteriorPair K φ θ)(EF:ExteriorPair A ψ ξ)
    (C:UniversalEnd Y (𝓝ˢ K) θ Q k)(F:UniversalEnd Z (𝓝ˢ A) ξ P h)
    (RC:ReflectedOrdinaryEnd θ Q k)(RF:ReflectedOrdinaryEnd ξ P h)
    (hMK:M⊆K)(hMM:M⊆M')(hFin:(actualRayLandingPairs hd c M).Finite)
    (hN:(actualRayLandingPairs hd c M).Nonempty)
    (hSeparate:∀v∈actualRayLandingPairs hd c M,∀w∈actualRayLandingPairs hd c M,v≠w→
      ∀q:ℂ,Tendsto (ξ∘rayPt (fun (p:ℂ × ℂ)=>globalChi d hd p.1 p.2) c v.1) (𝓝[>] (0:ℝ)) (𝓝 q)→
        ¬Tendsto (ξ∘rayPt (fun (p:ℂ × ℂ)=>globalChi d hd p.1 p.2) c w.1) (𝓝[>] (0:ℝ)) (𝓝 q))
    {l u a b x:ℝ}
    (hS:l∈actualRealRayMarks hd c M' RF∧u∈actualRealRayMarks hd c M' RF∧
      Disjoint (actualRealRayMarks hd c M' RF) (Ioo l u))
    (hC:a∈actualRealRayMarks hd c M RC∧b∈actualRealRayMarks hd c M RC∧
      Disjoint (actualRealRayMarks hd c M RC) (Ioo a b))
    {J L J' L':Set ℝ}(α:ProperIdealPath h 0 e J L)(β:ProperIdealPath h 0 f J' L')
    (hα:(α.path 0).re∈Ioo l u)(hβ:(β.path 0).re∈Ioo l u)
    (hab:a<b)(hb1:b<a+1)(hx:x∈Ioo a b)
    {p p' z z' cEnd:ℂ}(old:Path p z)(new:Path p' z')(oldCoarse:Path (x:ℂ) cEnd)
    (hp':p'∈K)(hpN:p'∉M)
    (hOldFine:∀v∈Ioo (0:I) 1,old v=P (α.path v))
    (hNewFine:∀v∈Ioo (0:I) 1,new v=P (β.path v))
    (hCoarse':∀v∈Ioo (0:I) 1,oldCoarse v∈GeneralMultibrot.CanonicalQuadCore.S k)
    (hOldCoarse:∀v∈Ioo (0:I) 1,Q (oldCoarse v)=old v)
    {D:Set ℂ}(hNewAvoid:∀v∈Ioo (0:I) 1,new v∈D):
    ∃T:ℂ→ℂ,DifferentiableOn ℂ T (GeneralMultibrot.CanonicalQuadCore.S h)∧
      MapsTo T (GeneralMultibrot.CanonicalQuadCore.S h) (GeneralMultibrot.CanonicalQuadCore.S k)∧
      (∀z∈GeneralMultibrot.CanonicalQuadCore.S h,Q (T z)=P z)∧
      (∀v∈Ioo (0:I) 1,T (α.path v)=oldCoarse v)∧
      ∃y∈Ioo a b,Tendsto (T∘(actualProperPath β).extend) (𝓝[>] (0:ℝ))
        (𝓝[GeneralMultibrot.CanonicalQuadCore.S k] (y:ℂ)):=by
  obtain ⟨m,γ,q,q',γc,γzero,γone,γmap,γout,γinj,hq,hq',hFine,hCoarse,hDistinct,hFM,hCM,hγM⟩:=
    actual_AL_closed_ray_family_marked hd hc hK hA hKF hAF hKA hAO hO hOb hMK hMM EC EF hFin hN hSeparate
  let MF:=physicalMarkPhases hd c M' ξ
  let MC:=physicalMarkPhases hd c M θ
  have hFSet:actualRealRayMarks hd c M' RF=RF.axisPhase ⁻¹' MF:=by
    ext x;exact physical_mark_phase_iff hd RF x
  have hCSet:actualRealRayMarks hd c M RC=RC.axisPhase ⁻¹' MC:=by
    ext x;exact physical_mark_phase_iff hd RC x
  have hMCfin:MC.Finite:=(finite_range q').subset hCM
  have hMCn:MC.Nonempty:=⟨RC.axisPhase a,(physical_mark_phase_iff hd RC a).mp hC.1⟩
  have hNorm:∀z∈MC,‖z‖=1:=by
    intro z hz
    obtain ⟨i,rfl⟩:=hCM hz
    exact hq' i
  obtain ⟨n,_,hn,r,hlt,hper,hCover,hSide⟩:=actual_sorted_real_marks hd RC hMCfin hMCn hNorm
    (fun z=>(physical_mark_phase_iff hd RC z))
  rw [hFSet] at hS
  rw [hCSet] at hC hCover
  have hCv:∀z:ℝ,RC.axisPhase z∈MC↔∃j:Fin n,∃s:ℤ,z=r j+s:=hCover
  have hSides:∀z:ℝ,z∉RC.axisPhase ⁻¹' MC→∃v w:ℝ,z∈Ioo v w∧v∈RC.axisPhase ⁻¹' MC∧
      w∈RC.axisPhase ⁻¹' MC∧Disjoint (RC.axisPhase ⁻¹' MC) (Ioo v w):=by
    intro z hz
    obtain ⟨j,s,hs⟩:=hSide z (fun he=>hz (hCSet ▸ he))
    exact ⟨r j+s,r (j+1)+s,hs,(hCv _).mpr ⟨j,s,rfl⟩,
      actual_sorted_next_is_mark RC r hper hCv j s,
      disjoint_left.mpr fun y hy hI=>actual_sorted_interval_mark_free RC r hlt hper hCv hI hy⟩
  exact actual_AL_essential_prefix_from_periodic_endpoints hK hKn hA hKA hO hOs hOb hAO hYK hZA hZY hOY hOZ
    EC EF C F RC RF γ γc γzero γone γmap γout γinj q q' hq hq' hFine hCoarse hDistinct MF MC hFM hCM hS hC hSides
    α β hα hβ hab hb1 hx old new oldCoarse hp' (fun i he=>hpN (he.symm ▸ hγM i)) hOldFine hNewFine hCoarse' hOldCoarse hNewAvoid

end GeneralMultibrot.ActualALEssentialPrefixRayCensus
