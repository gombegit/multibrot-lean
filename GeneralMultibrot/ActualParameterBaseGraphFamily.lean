/- Physical forward-equivariant base graph marks. Every marked
point of the complete initial graph (including the exterior cap)
is moved holomorphically and bijectively in the actual parameter
puzzle, with the exact polynomial action on its labels. -/
module
public import GeneralMultibrot.ActualParameterInitialGraph
public import GeneralMultibrot.ActualParameterGraphLift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ActualEscapingRayStep GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualParameterPuzzleGeometry GeneralMultibrot.ActualParameterPuzzleNest
open GeneralMultibrot.ActualParameterPuzzlePhaseAvoidance GeneralMultibrot.ActualParameterPuzzleInitialMotion
open GeneralMultibrot.ActualParameterInitialGraph GeneralMultibrot.ActualParameterGraphLift
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ParameterRaysCore
namespace GeneralMultibrot.ActualParameterBaseGraphFamily
set_option maxHeartbeats 1900000

theorem actual_initialGraph_forward {d q:ℕ}(hd:2≤d)(hq:0<q)
    {A:Set ℂ}(hF:MapsTo (fun z:ℂ=>z^d) A A)(hP:A⊆eventualPhaseSet d 0 q)
    {R:ℝ}(hR:0<R){Y:ℂ→ℂ}{c:ℂ}
    (hY:ExactPeriodicPoint d c (Y c) 1)
    (hAllowed:∀u∈A,PhaseAllowed d (fun p=>globalPhi d hd p.1 p.2) c u):
    MapsTo (criticalIter d c) (initialGraph hd A q R Y c) (initialGraph hd A q R Y c):=by
  intro z hz
  rcases hz with hz|hz
  · apply Or.inl
    change R≤greenPotential d c (criticalIter d c z)
    rw [greenPotential_step d hd]
    exact hz.trans (le_mul_of_one_le_left (hR.le.trans hz) (by exact_mod_cast (show 1≤d by omega)))
  · rcases hz with hz|⟨u,hu,t,ht,he⟩
    · rw [mem_singleton_iff.1 hz]
      exact Or.inr (Or.inl hY.periodic.2)
    · have hu1:‖u‖=1:=(hP hu).1
      have hper:u^(d^q)=u:=by simpa using (hP hu).2
      have he':orbitPoint d c (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q t) 1=
          actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c (u^d) q ((d:ℝ)*t):=by
        simpa only [pow_one] using actualPeriodicRay_step_iterate hd (globalChart d hd) hu1 hq hper (hAllowed u hu) ht 1
      exact Or.inr (Or.inr ⟨u^d,hF hu,(d:ℝ)*t,by positivity,(he ▸ he').symm⟩)

theorem actual_parameter_base_graph_family {d q:ℕ}(hd:2≤d)(hq:0<q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a x:ℂ}(ha:a∈RepellingInfinite d)(hx:ExactPeriodicPoint d a x 1)
    (hQ:actualLandedPhases d hd a x⊆eventualPhaseSet d 0 q)
    {u₀:ℂ}(hu₀:u₀∈actualLandedPhases d hd a x){R:ℝ}(hR:0<R):
    let A:=actualLandedPhases d hd a x
    let U:=parameterPiece E A (R/(d:ℝ)) a 0
    ∃Y:ℂ→ℂ,AnalyticOnNhd ℂ Y U∧Y a=x∧
      (∀c∈U,ExactPeriodicPoint d c (Y c) 1)∧
      (∀u∈A,∀c∈U,Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q)
        (𝓝[>]0) (𝓝 (Y c)))∧
      ∃F:MovingMarks U a (initialGraph hd A q R Y),
        (∀c∈U,MapsTo (criticalIter d c) (initialGraph hd A q R Y c) (initialGraph hd A q R Y c))∧
        (∀z∈initialGraph hd A q R Y a,∀c∈U,criticalIter d c (F.g z c)=F.g (criticalIter d a z) c)∧
        (∀c∈U,F.g x c=Y c)∧
        (∀u∈A,∀t:ℝ,0<t→∀c∈U,
          F.g (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u t) c=
            actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q t)∧
        ∀u:ℂ,‖u‖=1→∀t:ℝ,R≤t→∀c∈U,
          F.g (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u t) c=
            DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c u t:=by
  intro A U
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let φ:=fun p:ℂ × ℂ=>globalPhi d hd p.1 p.2
  have hR':0<R/(d:ℝ):=by positivity
  have haU:a∈U:=(actual_parameterPiece_geometry hd hq E hE hQ hR' ha 0).1
  have hF:MapsTo (fun z:ℂ=>z^d) A A:=actual_fixed_portrait_forward hd ha.1 hx.periodic.2
  have hAllowed(u:ℂ)(hu:u∈A)(c:ℂ)(hc:c∈U):PhaseAllowed d φ c u:=
    actual_parameter_piece_phase_allowed hd E hE hF hc ⟨hu.1,by simpa using hu⟩
  have hPer(u:ℂ)(hu:u∈A):u^(d^q)=u:=by simpa using (hQ hu).2
  have hHigh(c:ℂ)(hc:c∈U):greenPotential d c 0<R:=by
    have hC:=actual_parameter_piece_critical_height hd E hR hc
    rw [pow_zero,div_one] at hC
    have h0:greenPotential d c c=(d:ℝ)*greenPotential d c 0:=by
      simpa [criticalIter,zero_pow (show d≠0 by omega)] using greenPotential_step d hd c 0
    rw [h0] at hC
    exact (le_mul_of_one_le_left (greenPotential_nonneg d hd c 0) (by exact_mod_cast (show 1≤d by omega))).trans_lt hC
  obtain ⟨D,M,Y,hY,hY0,hYp,hMY,hRay,hRays⟩:=actual_parameter_base_motion hd hq E hE ha hx hQ hu₀ hR
  let S:=initialGraph hd A q R Y
  let F:MovingMarks U a S:={
    g:=fun z c=>M.H (D.ψ c) z
    holo:=fun z hz=>(M.hol z).comp D.ψd D.ψb.mapsTo
    base:=fun z hz=>by rw [D.ψ0];exact M.start z
    bij:=fun c hc=>by
      have he:Set.image (M.H (D.ψ c)) (S a)=S c:=actual_initial_graph_motion_image hd ha.1 hY0 (hHigh a haU) (hHigh c hc) M (hMY c hc)
        (fun u hu t ht=>hRay u hu c hc t ht) (fun u hu t ht=>hRays u hu t ht c hc)
      refine ⟨?_,(M.H (D.ψ c)).injective.injOn,?_⟩
      · intro z hz
        change (M.H (D.ψ c)) z∈S c
        rw [←he]
        exact mem_image_of_mem _ hz
      · intro z hz
        rw [←he] at hz
        exact hz }

  refine ⟨Y,hY,hY0,fun c hc=>(hYp c hc).1,?_,F,?_,?_,hMY,?_,hRays⟩
  · intro u hu c hc
    have hL:=((M.H (D.ψ c)).continuous.continuousAt.tendsto).comp hu.2
    rw [hMY c hc] at hL
    apply hL.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hRay u hu c hc t ht
  · intro c hc
    exact actual_initialGraph_forward hd hq hF hQ hR (hYp c hc).1 (fun u hu=>hAllowed u hu c hc)
  · intro z hz c hc
    change criticalIter d c (M.H (D.ψ c) z)=M.H (D.ψ c) (criticalIter d a z)
    rcases hz with hz|hz
    · obtain ⟨u,hu,t,ht,he⟩:=actual_high_green_points_of_rays hd (hHigh a haU) hz
      have hu':‖u^d‖=1:=by rw [norm_pow,hu,one_pow]
      have hdt:R≤(d:ℝ)*t:=ht.trans (le_mul_of_one_le_left (hR.le.trans ht) (by exact_mod_cast (show 1≤d by omega)))
      rw [←he,hRays u hu t ht c hc,map_ray_any hd (globalChart d hd) hu ((hHigh c hc).trans_le ht),
          map_ray_any hd (globalChart d hd) hu ((hHigh a haU).trans_le ht),hRays (u^d) hu' _ hdt c hc]
    · rcases hz with hz|⟨u,hu,t,ht,he⟩
      · rw [mem_singleton_iff.1 hz,hY0,hMY c hc]
        have hax:criticalIter d a x=x:=hx.periodic.2
        have hcy:criticalIter d c (Y c)=Y c:=(hYp c hc).1.periodic.2
        rw [hax,hMY c hc,hcy]
      · have he':DynamicalRays.rayPt χ a u t=z:=by
          simpa only [actualPeriodicRay,dif_pos ha.1] using he
        have hdt:0<(d:ℝ)*t:=by positivity
        have hθ:‖u‖=1:=hu.1
        have hA':u^d∈A:=hF hu
        have hfa:criticalIter d a (DynamicalRays.rayPt χ a u t)=DynamicalRays.rayPt χ a (u^d) ((d:ℝ)*t):=by
          apply map_ray_any hd (globalChart d hd) hθ
          rw [greenPotential_zero_of_mem hd ha.1];exact ht
        have hfc:criticalIter d c (actualPeriodicRay d χ c u q t)=actualPeriodicRay d χ c (u^d) q ((d:ℝ)*t):=by
          simpa only [orbitPoint,iterate_one,pow_one] using actualPeriodicRay_step_iterate hd (globalChart d hd)
            hθ hq (hPer u hu) (hAllowed u hu c hc) ht 1
        rw [←he',hRay u hu c hc t ht,hfc,hfa,hRay (u^d) hA' c hc _ hdt]

  · intro u hu t ht c hc
    exact hRay u hu c hc t ht

end GeneralMultibrot.ActualParameterBaseGraphFamily
