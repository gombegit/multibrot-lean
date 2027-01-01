/- Every genuine depth puzzle for the complete finite dividing
periodic phase graph is Jordan. Each preimage vertex has its entire
nontrivial landed ray star, with the literal eventual angular lattice. -/
module
public import GeneralMultibrot.ActualMultiStarGeometry
public import GeneralMultibrot.ActualMultiStarSectorIncidence
public import GeneralMultibrot.ActualGenericPuzzleJordan
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualDividingPeriodicPhases GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualMultiStarGeometry GeneralMultibrot.ActualMultiStarSectorIncidence
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualGenericPuzzleJordan
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.ActualExactPreimageRayPhase
namespace GeneralMultibrot.ActualMultiPuzzleJordan
set_option maxHeartbeats 2300000

theorem actual_multi_pulled_complete_star {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c x u:ℂ}(hc:c∈RepellingInfinite d)(n:ℕ)
    (hu:u∈pulledPhases d n (dividingPhases d hd c Q))(hx:u∈actualLandedPhases d hd c x):
    actualLandedPhases d hd c x⊆pulledPhases d n (dividingPhases d hd c Q)∧
    (actualLandedPhases d hd c x).Nontrivial:=by
  let y:=orbitPoint d c x n
  have huY:u^(d^n)∈actualLandedPhases d hd c y:=⟨by simp [norm_pow,hu.1],image_ray_lands hd (globalChart d hd) hc.1 hu.1 n hx.2⟩
  have hA:=dividing_is_full hd hQ hc hu.2 huY
  have hSub:actualLandedPhases d hd c x⊆pulledPhases d n (dividingPhases d hd c Q):=by
    intro v hv
    exact ⟨hv.1,hA.1 ⟨by simp [norm_pow,hv.1],image_ray_lands hd (globalChart d hd) hc.1 hv.1 n hv.2⟩⟩
  obtain ⟨v,hv,w,hw,hvw⟩:=hA.2
  obtain ⟨A,hAθ⟩:=exists_real_angle hv.1
  obtain ⟨B,hBθ⟩:=exists_real_angle hw.1
  have hAL:A∈landingAngles d hd c y:=by change Tendsto (rayPt _ c (phaseAngle A)) _ (𝓝 y);rw [hAθ];exact hv.2
  have hBL:B∈landingAngles d hd c y:=by change Tendsto (rayPt _ c (phaseAngle B)) _ (𝓝 y);rw [hBθ];exact hw.2
  obtain ⟨α,hα,hαP⟩:=iterate_preimage_of_landing_ray_exact_phase hd hc.1 hAL (n:=n) (rfl:orbitPoint d c x n=y)
  obtain ⟨β,hβ,hβP⟩:=iterate_preimage_of_landing_ray_exact_phase hd hc.1 hBL (n:=n) (rfl:orbitPoint d c x n=y)
  exact ⟨hSub,⟨phaseAngle α,⟨norm_phaseAngle _,hα⟩,phaseAngle β,⟨norm_phaseAngle _,hβ⟩,
    by intro he;apply hvw;rw [←hAθ,←hBθ,←hαP,←hβP,he]⟩⟩

theorem actual_multi_puzzle_jordan {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c a:ℂ}(hc:c∈RepellingInfinite d)
    {H:ℝ}(hH:0<H)(n:ℕ)(ha:a∈puzzleRegion hd c (pulledPhases d n (dividingPhases d hd c Q)) H):
    TauCeti.IsJordanDomain (connectedComponentIn
      (puzzleRegion hd c (pulledPhases d n (dividingPhases d hd c Q)) H) a):=by
  let A:=pulledPhases d n (dividingPhases d hd c Q)
  let X:={x:ℂ|∃u∈A,u∈actualLandedPhases d hd c x}
  have hFinA:A.Finite:=pulledPhases_finite hd (dividing_finite hd hQ c)
  have hFinX:X.Finite:=(hFinA.image (fun u=>landingPoint (fun p=>globalChi d hd p.1 p.2) c u)).subset (by
    rintro x ⟨u,hu,hx⟩
    exact ⟨u,hu,landingPoint_eq hx.2⟩)
  have hFull(x:ℂ)(hx:x∈X):actualLandedPhases d hd c x⊆A∧(actualLandedPhases d hd c x).Nontrivial:=by
    obtain ⟨u,hu,hx⟩:=hx
    exact actual_multi_pulled_complete_star hd hQ hc n hu hx
  have hData:∀x∈X,FiniteLatticeStar hd c x:=by
    intro x hx
    obtain ⟨hSub,v,hv,w,hw,hvw⟩:=hFull x hx
    obtain ⟨α,hα⟩:=exists_real_angle hv.1
    obtain ⟨β,hβ⟩:=exists_real_angle hw.1
    have hαL:α∈landingAngles d hd c x:=by
      change Tendsto (rayPt _ c (phaseAngle α)) _ (𝓝 x)
      rw [hα];exact hv.2
    have hβL:β∈landingAngles d hd c x:=by
      change Tendsto (rayPt _ c (phaseAngle β)) _ (𝓝 x)
      rw [hβ];exact hw.2
    let D:ℝ:=(d:ℝ)^n*((d:ℝ)^Q-1)
    have hD:0<D:=mul_pos (by positivity) (sub_pos.mpr (one_lt_pow₀ (by exact_mod_cast (show 1 < d by omega)) hQ.ne'))
    refine ⟨hFinA.subset hSub,⟨α,hαL,β,hβL,by rw [hα,hβ];exact hvw⟩,D,hD,?_⟩
    intro θ hθ
    have hP:= (hSub (show phaseAngle θ∈actualLandedPhases d hd c x from ⟨norm_phaseAngle _,hθ⟩)).2.1.2
    have hExp:(phaseAngle θ)^(d^n*d^Q)=(phaseAngle θ)^(d^n):=by
      simpa only [pow_zero,pow_one,←pow_mul] using hP
    rw [←phaseAngle_pow,←phaseAngle_pow] at hExp
    obtain ⟨j,hj⟩:=phaseAngle_eq_iff.mp hExp
    refine ⟨j,(eq_div_iff hD.ne').2 ?_⟩
    dsimp [D] at *
    push_cast at hj
    linear_combination hj
  have hRayEq:completeRaySet hd c A=oldCuts d hd c X:=by
    ext z
    constructor
    · rintro ⟨u,hu,hr⟩
      obtain ⟨x,hx⟩:=pulled_dividing_lands hd hc.1 n hu
      have hxA:u∈actualLandedPhases d hd c x:=⟨hu.1,hx⟩
      exact mem_iUnion₂.2 ⟨x,⟨u,hu,hxA⟩,complete_star_eq hd c x ▸ (⟨u,hxA,hr⟩:z∈completeRaySet hd c (actualLandedPhases d hd c x))⟩
    · intro hz
      obtain ⟨x,hx,hzX⟩:=mem_iUnion₂.1 hz
      exact completeRaySet_mono_local hd c (hFull x hx).1 ((complete_star_eq hd c x) ▸ hzX)
  have hEq:puzzleRegion hd c A H=(truncatedCuts d hd c X H)ᶜ:=by
    rw [puzzleRegion,hRayEq,truncatedCuts]
    ext z;simp [outer,not_le,and_comm]
  change a∈puzzleRegion hd c A H at ha
  change TauCeti.IsJordanDomain (connectedComponentIn (puzzleRegion hd c A H) a)
  rw [hEq] at ha ⊢
  exact actual_finite_star_cells_jordan hd hc.1 hH hFinX hData ha

end GeneralMultibrot.ActualMultiPuzzleJordan
