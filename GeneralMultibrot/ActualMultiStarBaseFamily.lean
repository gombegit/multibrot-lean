/- Physical forward-equivariant base graph marks. Every marked
point of the complete initial graph (including the exterior cap)
is moved holomorphically and bijectively in the actual parameter
puzzle, with the exact polynomial action on its labels. -/
module
public import GeneralMultibrot.ActualMultiStarGraph
public import GeneralMultibrot.ActualMultiStarInitialMotion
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
open GeneralMultibrot.ActualMultiStarGraph GeneralMultibrot.ActualMultiStarMarks GeneralMultibrot.ActualMultiStarInitialMotion
namespace GeneralMultibrot.ActualMultiStarBaseFamily
set_option maxHeartbeats 1900000

theorem actual_multi_graph_forward {d q:ℕ}(hd:2≤d)(hq:0<q)
    {A:Set ℂ}(hF:MapsTo (fun z:ℂ=>z^d) A A)(hP:A⊆eventualPhaseSet d 0 q)
    {R:ℝ}(hR:0<R){Y:ℂ→ℂ→ℂ}{c:ℂ}
    (hY:∀u∈A,criticalIter d c (Y u c)=Y (u^d) c)
    (hAllowed:∀u∈A,PhaseAllowed d (fun p=>globalPhi d hd p.1 p.2) c u):
    MapsTo (criticalIter d c) (multiInitialGraph hd A q R Y c) (multiInitialGraph hd A q R Y c):=by
  intro z hz
  rcases hz with hz|hz
  · apply Or.inl
    change R≤greenPotential d c (criticalIter d c z)
    rw [greenPotential_step d hd]
    exact hz.trans (le_mul_of_one_le_left (hR.le.trans hz) (by exact_mod_cast (show 1≤d by omega)))
  · rcases hz with hz|⟨u,hu,t,ht,he⟩
    · obtain ⟨u,hu,rfl⟩:=hz
      rw [hY u hu]
      exact Or.inr (Or.inl (mem_image_of_mem _ (hF hu)))
    · have hu1:‖u‖=1:=(hP hu).1
      have hper:u^(d^q)=u:=by simpa using (hP hu).2
      have he':orbitPoint d c (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q t) 1=
          actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c (u^d) q ((d:ℝ)*t):=by
        simpa only [pow_one] using actualPeriodicRay_step_iterate hd (globalChart d hd) hu1 hq hper (hAllowed u hu) ht 1
      exact Or.inr (Or.inr ⟨u^d,hF hu,(d:ℝ)*t,by positivity,(he ▸ he').symm⟩)

theorem actual_multistar_base_graph_family {d q:ℕ}(hd:2≤d)(hq:0<q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a:ℂ}(ha:a∈RepellingInfinite d){A:Set ℂ}(hQ:A⊆eventualPhaseSet d 0 q)
    (hF:MapsTo (fun z:ℂ=>z^d) A A){R:ℝ}(hR:0<R):
    let U:=parameterPiece E A (R/(d:ℝ)) a 0
    ∃Y:Labels (q:=q) hd A U a,
      ∃F:MovingMarks U a (multiInitialGraph hd A q R Y.Y),
        (∀c∈U,MapsTo (criticalIter d c) (multiInitialGraph hd A q R Y.Y c) (multiInitialGraph hd A q R Y.Y c))∧
        (∀z∈multiInitialGraph hd A q R Y.Y a,∀c∈U,criticalIter d c (F.g z c)=F.g (criticalIter d a z) c)∧
        (∀u∈A,∀c∈U,F.g (Y.Y u a) c=Y.Y u c)∧
        (∀u∈A,∀t:ℝ,0<t→∀c∈U,
          F.g (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u t) c=
            actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q t)∧
        ∀u:ℂ,‖u‖=1→∀t:ℝ,R≤t→∀c∈U,
          F.g (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u t) c=
            DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c u t:=by
  intro U
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let φ:=fun p:ℂ × ℂ=>globalPhi d hd p.1 p.2
  have hR':0<R/(d:ℝ):=by positivity
  have haU:a∈U:=(actual_parameterPiece_geometry hd hq E hE hQ hR' ha 0).1
  have hAllowed(u:ℂ)(hu:u∈A)(c:ℂ)(hc:c∈U):PhaseAllowed d φ c u:=
    actual_parameter_piece_phase_allowed hd E hE hF hc ⟨(hQ hu).1,by simpa using hu⟩
  have hPer(u:ℂ)(hu:u∈A):u^(d^q)=u:=by simpa using (hQ hu).2
  have hHigh(c:ℂ)(hc:c∈U):greenPotential d c 0<R:=by
    have hC:=actual_parameter_piece_critical_height hd E hR hc
    rw [pow_zero,div_one] at hC
    have h0:greenPotential d c c=(d:ℝ)*greenPotential d c 0:=by
      simpa [criticalIter,zero_pow (show d≠0 by omega)] using greenPotential_step d hd c 0
    rw [h0] at hC
    exact (le_mul_of_one_le_left (greenPotential_nonneg d hd c 0) (by exact_mod_cast (show 1≤d by omega))).trans_lt hC
  obtain ⟨D,M,Y,hMY,hRay,hRays⟩:=actual_multistar_base_motion hd hq E hE ha hQ hF hR
  let S:=multiInitialGraph hd A q R Y.Y
  let F:MovingMarks U a S:={
    g:=fun z c=>M.H (D.ψ c) z
    holo:=fun z hz=>(M.hol z).comp D.ψd D.ψb.mapsTo
    base:=fun z hz=>by rw [D.ψ0];exact M.start z
    bij:=fun c hc=>by
      have he:Set.image (M.H (D.ψ c)) (S a)=S c:=actual_multi_graph_motion_image hd ha.1 (hHigh a haU) (hHigh c hc) M (fun u hu=>hMY u hu c hc)
        (fun u hu t ht=>hRay u hu c hc t ht) (fun u hu t ht=>hRays u hu t ht c hc)
      refine ⟨?_,(M.H (D.ψ c)).injective.injOn,?_⟩
      · intro z hz
        change (M.H (D.ψ c)) z∈S c
        rw [←he]
        exact mem_image_of_mem _ hz
      · intro z hz
        rw [←he] at hz
        exact hz }

  refine ⟨Y,F,?_,?_,hMY,?_,hRays⟩
  · intro c hc
    exact actual_multi_graph_forward hd hq hF hQ hR (fun u hu=>Y.forward u hu c hc) (fun u hu=>hAllowed u hu c hc)
  · intro z hz c hc
    change criticalIter d c (M.H (D.ψ c) z)=M.H (D.ψ c) (criticalIter d a z)
    rcases hz with hz|hz
    · obtain ⟨u,hu,t,ht,he⟩:=actual_high_green_points_of_rays hd (hHigh a haU) hz
      have hu':‖u^d‖=1:=by rw [norm_pow,hu,one_pow]
      have hdt:R≤(d:ℝ)*t:=ht.trans (le_mul_of_one_le_left (hR.le.trans ht) (by exact_mod_cast (show 1≤d by omega)))
      rw [←he,hRays u hu t ht c hc,map_ray_any hd (globalChart d hd) hu ((hHigh c hc).trans_le ht),
          map_ray_any hd (globalChart d hd) hu ((hHigh a haU).trans_le ht),hRays (u^d) hu' _ hdt c hc]
    · rcases hz with hz|⟨u,hu,t,ht,he⟩
      · obtain ⟨u,hu,rfl⟩:=hz
        rw [hMY u hu c hc,Y.forward u hu c hc,Y.forward u hu a haU,hMY (u^d) (hF hu) c hc]
      · have he':DynamicalRays.rayPt χ a u t=z:=by
          simpa only [actualPeriodicRay,dif_pos ha.1] using he
        have hdt:0<(d:ℝ)*t:=by positivity
        have hθ:‖u‖=1:=(hQ hu).1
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

end GeneralMultibrot.ActualMultiStarBaseFamily
