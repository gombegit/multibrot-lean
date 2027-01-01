/- Change the normalized actual disk chart without changing the
physical half-radius starting point, ray or fixed endpoint class. -/
module
public import GeneralMultibrot.ActualBasinRadialInvariant
public import GeneralMultibrot.SatelliteStageEndpointAlignment
public import GeneralMultibrot.SatelliteActualReferencePath
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped unitInterval
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.SatelliteActualReferencePath GeneralMultibrot.SatelliteStageEndpointAlignment
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1500000

theorem actual_reference_radial_transfer {U:Set ℂ}{B D:ℂ→ℂ}
    (hB:JordanChart B)(hD:JordanChart D)
    (hBo:BijOn B (ball 0 1) U)(hDo:BijOn D (ball 0 1) U)(h0:B 0=D 0)
    {u:ℂ}(hu:‖u‖=1){y:ℂ}(R:Path (B u) y)
    {W:Set ℂ}{ρ:ℂ→ℝ}{ℓ:ℝ}
    (hS:Short W ρ ((hB.rad (q:=1/2) (by norm_num) (by norm_num) hu).trans R) ℓ):
    ∃ v:ℂ,∃ hv:‖v‖=1,∃ R':Path (D v) y,
      (∀t,R' t=R t)∧Short W ρ ((hD.rad (q:=1/2) (by norm_num) (by norm_num) hv).trans R') ℓ:=by
  obtain ⟨ω,hω,hEq⟩:=actual_closed_chart_rotation hB hD hBo hDo h0
  let v:=ω*u
  have hv:‖v‖=1:=by change ‖ω*u‖=1;rw [norm_mul,hω,hu,mul_one]
  have he:B u=D v:=hEq _ (mem_closedBall_zero_iff.2 hu.le)
  let R':Path (D v) y:=R.cast he.symm rfl
  have hR':∀ t,R' t=R t:=fun _=>rfl
  have hrad:=actual_same_center_radial_path hB hD hBo hDo h0 hu hv he
  refine ⟨v,hv,R',hR',?_⟩
  refine short_of_eq (γ:=((hB.rad (q:=1/2) (by norm_num) (by norm_num) hu).trans R)) ?_ hS
  intro t
  rw [Path.trans_apply,Path.trans_apply]
  split_ifs with h
  · exact hrad _
  · exact (hR' _).symm


theorem actual_frame_short_to_reference {U:Set ℂ}{B:ℂ→ℂ}
    (hB:JordanChart B)(hBo:BijOn B (ball 0 1) U)(hB0:B 0=0)
    (G:BasinRayFrame)(hGU:G.U=U)(hGz:G.z=0)
    {v:ℂ}(hv:‖v‖=1){y:ℂ}(R:Path (B v) y)
    (hR:∀ t:unitInterval,0<t→G.R t=R t)
    {ℓ:ℝ}(hS:Short G.Eᶜ (ed G.E) G.path ℓ):
    Short G.Eᶜ (ed G.E) ((hB.rad (q:=1/2) (by norm_num) (by norm_num) hv).trans R) ℓ:=by
  have hGB:BijOn G.D.Ψ (ball 0 1) U:=by
    have h:=G.D.ψbij.congr G.D.eqOpen.symm
    exact ⟨fun z hz=>hGU ▸ h.mapsTo hz,h.injOn,fun z hz=>h.surjOn (hGU.symm ▸ hz)⟩
  have hG0:G.D.Ψ 0=0:=(G.D.eqOpen (mem_ball_self one_pos)).trans (G.D.ψ0.trans hGz)
  have he:=path_eq_of_positive hR
  have hLand:G.D.Ψ G.u=B v:=by have h:=he 0;rw [G.R.source,R.source] at h;exact h
  have hRad:=actual_same_center_radial_path G.D.jordan hB hGB hBo (hG0.trans hB0.symm) G.u_norm hv hLand
  refine short_of_eq (γ:=G.path) ?_ hS
  intro t
  unfold BasinRayFrame.path
  rw [Path.trans_apply,Path.trans_apply]
  split_ifs
  · exact hRad _
  · exact he _

end GeneralMultibrot.ActualMotionQuasisymmetry
