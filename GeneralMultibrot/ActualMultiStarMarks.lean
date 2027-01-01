/- True moving periodic labels for an arbitrary finite forward-invariant
periodic phase family in the physical parameter puzzle. Different
rays can land at different orbit points; all exact initial collisions
and forward images are retained. -/
module
public import GeneralMultibrot.ActualParameterPuzzleInitialMarks
public import GeneralMultibrot.ActualLandingPhasePeriod
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualParameterPuzzleGeometry GeneralMultibrot.ActualParameterPuzzleNest
open GeneralMultibrot.ActualParameterPuzzlePhaseAvoidance
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ActualRepellingColandingLocus GeneralMultibrot.ActualWakeFullMarkBranch
open GeneralMultibrot.ActualWakeHyperbolicSupport GeneralMultibrot.ActualPeriodicProfileParameterAnalytic
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualWakeRepellingGap
namespace GeneralMultibrot.ActualMultiStarMarks
set_option maxHeartbeats 2600000

structure Labels {d q:ℕ}(hd:2≤d)(A:Set ℂ)(U:Set ℂ)(a:ℂ) where
  Y : ℂ→ℂ→ℂ
  holo : ∀u∈A,AnalyticOnNhd ℂ (Y u) U
  periodic : ∀u∈A,∀c∈U,PeriodicPointOfPeriod d c (Y u c) q
  repelling : ∀u∈A,∀c∈U,1<‖cycleMultiplier d c (Y u c) q‖
  land : ∀u∈A,∀c∈U,Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q) (𝓝[>]0) (𝓝 (Y u c))
  ray : ∀u∈A,∀t:ℝ,0<t→AnalyticOnNhd ℂ
    (fun c=>actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q t) U
  agree : ∀u∈A,∀v∈A,∀c∈U,Y u c=Y v c→EqOn (Y u) (Y v) U
  forward : ∀u∈A,∀c∈U,criticalIter d c (Y u c)=Y (u^d) c

theorem actual_multistar_labels {d q:ℕ}(hd:2≤d)(hq:0<q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a:ℂ}(ha:a∈RepellingInfinite d){A:Set ℂ}
    (hQ:A⊆eventualPhaseSet d 0 q)(hF:MapsTo (fun z:ℂ=>z^d) A A)
    {R:ℝ}(hR:0<R):
    Nonempty (Labels (q:=q) hd A (parameterPiece E A (R/(d:ℝ)) a 0) a):=by
  classical
  let U:=parameterPiece E A (R/(d:ℝ)) a 0
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let φ:=fun p:ℂ × ℂ=>globalPhi d hd p.1 p.2
  have hR':0<R/(d:ℝ):=by positivity
  have hGeom:=actual_parameterPiece_geometry hd hq E hE hQ hR' ha 0
  have haU:a∈U:=hGeom.1
  have hUo:IsOpen U:=hGeom.2.1
  have hUc:IsPreconnected U:=isPreconnected_connectedComponentIn
  have hAllowed(u:ℂ)(hu:u∈A)(c:ℂ)(hc:c∈U):PhaseAllowed d φ c u:=
    actual_parameter_piece_phase_allowed hd E hE hF hc ⟨(hQ hu).1,by simpa using hu⟩
  have hPer(u:ℂ)(hu:u∈A):u^(d^q)=u:=by simpa using (hQ hu).2
  have hH(u:ℂ)(hu:u∈A):
      ∃Z:ℂ→ℂ,AnalyticOnNhd ℂ Z U∧∀c∈U,PeriodicPointOfPeriod d c (Z c) q∧
        1<‖cycleMultiplier d c (Z c) q‖∧Tendsto (actualPeriodicRay d χ c u q) (𝓝[>]0) (𝓝 (Z c)):=by
    have hu1:‖u‖=1:=(hQ hu).1
    have hp:=hPer u hu
    have hUT:U\parabolicReturnParameters d q⊆repellingColandingLocus d hd q u u:=by
      intro c hc
      have hD:c∈LandingDomain d φ u q:=⟨hAllowed u hu c hc.1,hc.2⟩
      obtain ⟨Z,hZ,hL⟩:=analytic_periodic_landing_actual hd E hE hu1 hq hp
      have h:=hL c hD
      exact ⟨hD,hD,Z c,h.1,h.2.1,h.2.2,h.2.2⟩
    exact actual_wake_full_mark_branch hd E hE hu1 hq hp hUo hUT
  let Y:ℂ→ℂ→ℂ:=fun u=>if hu:u∈A then Classical.choose (hH u hu) else fun _=>0
  have hY(u:ℂ)(hu:u∈A):AnalyticOnNhd ℂ (Y u) U∧∀c∈U,PeriodicPointOfPeriod d c (Y u c) q∧
        1<‖cycleMultiplier d c (Y u c) q‖∧Tendsto (actualPeriodicRay d χ c u q) (𝓝[>]0) (𝓝 (Y u c)):=by
    rw [show Y u=Classical.choose (hH u hu) from dif_pos hu]
    exact Classical.choose_spec (hH u hu)
  have hYne(u:ℂ)(hu:u∈A)(c:ℂ)(hc:c∈U):cycleMultiplier d c (Y u c) q≠1:=by
    intro he
    have h:1<‖cycleMultiplier d c (Y u c) q‖:=(hY u hu).2 c hc |>.2.1
    rw [he,norm_one] at h
    exact (lt_irrefl _) h
  refine ⟨⟨Y,fun u hu=>(hY u hu).1,fun u hu c hc=>((hY u hu).2 c hc).1,
    fun u hu c hc=>((hY u hu).2 c hc).2.1,fun u hu c hc=>((hY u hu).2 c hc).2.2,
    ?_,?_,?_⟩⟩
  · intro u hu t ht
    exact analytic_actual_periodic_profile_height hd hq (hQ hu).1 (hPer u hu) hUo (hAllowed u hu) ht
  · intro u hu v hv c hc he
    exact continuous_periodic_marks_agree hUo hUc (hY u hu).1.continuousOn (hY v hv).1.continuousOn
      (fun c hc=>((hY u hu).2 c hc).1.2) (fun c hc=>((hY v hv).2 c hc).1.2)
      (hYne u hu) hc he
  · intro u hu c hc
    let Z:ℂ→ℂ:=fun b=>criticalIter d b (Y u b)
    have hv:u^d∈A:=hF hu
    have hZc:ContinuousOn Z U:=by
      dsimp[Z,criticalIter]
      exact ((hY u hu).1.continuousOn.pow d).add continuousOn_id
    have hZp(b:ℂ)(hb:b∈U):orbitPoint d b (Z b) q=Z b:=by
      change (criticalIter d b)^[q] ((criticalIter d b) (Y u b))=(criticalIter d b) (Y u b)
      rw [←iterate_succ_apply,iterate_succ_apply',show (criticalIter d b)^[q] (Y u b)=Y u b from ((hY u hu).2 b hb).1.2]
    have hLandA(v:ℂ)(hv:v∈A):Tendsto (rayPt χ a v) (𝓝[>]0) (𝓝 (Y v a)):=by
      have h:=((hY v hv).2 a haU).2.2
      have he:actualPeriodicRay d χ a v q=rayPt χ a v:=by
        funext t
        unfold actualPeriodicRay
        rw [dif_pos ha.1]
      rwa [he] at h
    have hZ0:Z a=Y (u^d) a:=by
      have h:=image_ray_lands hd (globalChart d hd) ha.1 (hQ hu).1 1 (hLandA u hu)
      exact tendsto_nhds_unique (by simpa only [pow_one,orbitPoint,iterate_one,Z] using h) (hLandA (u^d) hv)
    have hEq:=continuous_periodic_marks_agree hUo hUc (hY (u^d) hv).1.continuousOn hZc
      (fun b hb=>((hY (u^d) hv).2 b hb).1.2) hZp (hYne (u^d) hv) haU hZ0.symm
    exact (hEq hc).symm

end GeneralMultibrot.ActualMultiStarMarks
