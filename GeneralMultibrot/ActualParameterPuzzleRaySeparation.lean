/- Actual phase and height separation of base marked periodic rays
and the high Böttcher rays, also at escaping parameters. -/
module
public import GeneralMultibrot.ActualEscapingRayStep
public import GeneralMultibrot.ActualPeriodicProfileParameterAnalytic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.ActualEscapingRayStep GeneralMultibrot.PeriodicParameterExclusion
namespace GeneralMultibrot.ActualParameterPuzzleRaySeparation
set_option maxHeartbeats 1000000

theorem actual_high_ray_labels_eq {d:ℕ}(hd:2≤d){c u v:ℂ}
    (hu:‖u‖=1)(hv:‖v‖=1){s t:ℝ}(hs:greenPotential d c 0<s)(ht:greenPotential d c 0<t)
    (he:rayPt (fun p=>globalChi d hd p.1 p.2) c u s=
      rayPt (fun p=>globalChi d hd p.1 p.2) c v t):
    u=v∧s=t:=by
  have h1:=ray_green_any (globalChart d hd) hu hs
  have h2:=ray_green_any (globalChart d hd) hv ht
  rw [he,h2] at h1
  subst t
  have e1:=ray_phi_any (globalChart d hd) hu hs
  have e2:=ray_phi_any (globalChart d hd) hv hs
  rw [he,e2] at e1
  exact ⟨mul_left_cancel₀ (ofReal_ne_zero.mpr (Real.exp_pos _).ne') e1.symm,rfl⟩

theorem actual_periodic_ray_labels_eq {d q:ℕ}(hd:2≤d)(hq:0<q){c u v:ℂ}
    (hu:‖u‖=1)(hv:‖v‖=1)(hp:u^(d^q)=u)(hp':v^(d^q)=v)
    (hA:PhaseAllowed d (fun p=>globalPhi d hd p.1 p.2) c u)
    (hB:PhaseAllowed d (fun p=>globalPhi d hd p.1 p.2) c v)
    {s t:ℝ}(hs:0<s)(ht:0<t)
    (he:actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q s=
      actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c v q t):u=v∧s=t:=by
  have h1:=actualPeriodicRay_green hd (globalChart d hd) hu hq hp hA hs
  have h2:=actualPeriodicRay_green hd (globalChart d hd) hv hq hp' hB ht
  rw [he,h2] at h1
  subst t
  have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  obtain ⟨k,hk⟩:=pow_unbounded_of_one_lt (greenPotential d c 0/s) (one_lt_pow₀ hdR hq.ne')
  let i:=q*k
  have hH:greenPotential d c 0<(d:ℝ)^i*s:=by
    dsimp [i]
    rw [pow_mul]
    exact (div_lt_iff₀ hs).1 hk
  have hup:u^(d^i)=u:=by rw [periodic_phase_mod hd hp];simp [i]
  have hvp:v^(d^i)=v:=by rw [periodic_phase_mod hd hp'];simp [i]
  have hE:=congrArg (fun z:ℂ=>orbitPoint d c z i) he
  rw [actualPeriodicRay_step_iterate hd (globalChart d hd) hu hq hp hA hs i,
      actualPeriodicRay_step_iterate hd (globalChart d hd) hv hq hp' hB hs i,hup,hvp,
      actualPeriodicRay_eq_high hd (globalChart d hd) hu hq hp hA hH,
      actualPeriodicRay_eq_high hd (globalChart d hd) hv hq hp' hB hH] at hE
  exact ⟨(actual_high_ray_labels_eq hd hu hv hH hH hE).1,rfl⟩

end GeneralMultibrot.ActualParameterPuzzleRaySeparation
