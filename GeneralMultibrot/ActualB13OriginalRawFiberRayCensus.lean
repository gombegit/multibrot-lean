/- COMPLETE actual global ray census at every point of the
original selected d-element raw fiber. The same true return
maps its literal vertex to the actual periodic divider.
Hence EVERY ray landing at that vertex, not merely the two
stored side rays, has an exact eventual periodic envelope
and avoids the full positive critical orbit. This is the
finite family used to enlarge the original QC phase grid. -/
module
public import GeneralMultibrot.ActualCompleteRawStrip
public import GeneralMultibrot.ActualB13OriginalRelativeOrbitPhaseFamily
public import GeneralMultibrot.ActualB13EventualPhysicalRaySafety
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualFiniteLandingPortrait
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2400000

theorem actual_original_raw_fiber_complete_ray_census {d m p Q:ℕ}(hd:2≤d)(hQ:0<Q)
    {c y:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p)
    {A B H:ℝ}{K U:Set ℂ}(R:MarkedStrip hd c m y A B H K U)
    (hA:A∈landingAngles d hd c y)(hB:B∈landingAngles d hd c y)
    (hNe:phaseAngle A≠phaseAngle B)(hFix:(phaseAngle A)^(d^Q)=phaseAngle A):
    let X:=range R.x
    let L:=actualRayLandingPairs hd c X
    L.Finite∧L.Nonempty∧
      (actualLandedPhases d hd c y).Nontrivial∧
      (∀u∈L,u.1∈eventualPhaseSet d m Q∧
        u.1^(d^m)∈actualLandedPhases d hd c y∧u.2∉positivePostcritical d c)∧
      ∀i:Fin d,∀u:ℂ,‖u‖=1→Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 (R.x i))→
        u∈eventualPhaseSet d m Q:=by
  intro X L
  have hμ:cycleMultiplier d c y p≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans (hc.2.1 _ _ hy.periodic)).ne')
  have hAll(i:Fin d)(u:ℂ)(hu:‖u‖=1)
      (hL:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 (R.x i))):
      u∈eventualPhaseSet d m Q∧u^(d^m)∈actualLandedPhases d hd c y∧R.x i∉positivePostcritical d c:=by
    have hAt:(criticalIter d c)^[m] (R.x i)=y:=(R.filled_fiber ▸ mem_range_self i).2
    have hLand:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (u^(d^m))) (𝓝[>]0) (𝓝 y):=by
      have h:=image_ray_lands hd (globalChart d hd) hc.1 hu m hL
      rwa[show orbitPoint d c (R.x i) m=y from hAt] at h
    have hU:‖u^(d^m)‖=1:=by simp[hu]
    have hP:=periodic_anchor_forces_every_landing_phase hd hc.1 hy hμ hQ (norm_phaseAngle A) hU hA hLand hFix
    have hSafe:=actual_eventual_landed_ray_avoids_full_orbit hd hQ hc hu hP hL
    exact ⟨⟨hu,hP⟩,⟨hU,hLand⟩,hSafe⟩
  have hPairs(u:ℂ × ℂ)(hu:u∈L):u.1∈eventualPhaseSet d m Q∧
      u.1^(d^m)∈actualLandedPhases d hd c y∧u.2∉positivePostcritical d c:=by
    obtain ⟨i,hi⟩:=hu.2.1
    rw[←hi]
    exact hAll i u.1 hu.1 (hi.symm ▸ hu.2.2)
  have hF:∀z∈X,{u:ℂ|‖u‖=1∧Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 z)}.Finite:=by
    rintro z ⟨i,rfl⟩
    exact (eventualPhaseSet_finite hd hQ).subset fun u hu=>(hAll i u hu.1 hu.2).1
  have hFin:L.Finite:=actual_ray_landing_pairs_finite hd (finite_range R.x) hF
  let j:Fin d:=⟨0,by omega⟩
  have hN:L.Nonempty:=⟨(phaseAngle (R.L j),R.x j),norm_phaseAngle _,mem_range_self j,(R.pair_gap j).1.1⟩
  exact ⟨hFin,hN,⟨phaseAngle A,⟨norm_phaseAngle _,hA⟩,phaseAngle B,⟨norm_phaseAngle _,hB⟩,hNe⟩,
    hPairs,fun i u hu hL=>(hAll i u hu hL).1⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
