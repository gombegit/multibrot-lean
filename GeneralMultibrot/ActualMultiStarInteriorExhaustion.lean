/- Actual interior exhaustion of the finite parameter puzzle nest
when the true dynamical fixed stars shrink. A limit on its own
parameter graph inside the base would force the initial physical
critical value eventually to equal its repelling fixed mark.
The separate base-frontier/root exclusion is not assumed here. -/
module
public import GeneralMultibrot.ActualMultiStarTrimmedLocalGap
public import GeneralMultibrot.ActualMultiStarGraphFrontier
public import GeneralMultibrot.ActualMultiStarPulledMotion
public import GeneralMultibrot.ActualClusterStarShrinks
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualParameterPuzzleGeometry GeneralMultibrot.ActualParameterPuzzleNest
open GeneralMultibrot.ActualParameterPuzzlePhaseAvoidance GeneralMultibrot.ActualParameterPuzzleInitialMarks
open GeneralMultibrot.ActualParameterInitialGraph GeneralMultibrot.ActualParameterGraphFrontier
open GeneralMultibrot.ActualParameterPulledGraphAvoidance GeneralMultibrot.ActualParameterPulledMotion
open GeneralMultibrot.ActualParameterTrimmedGraph GeneralMultibrot.ActualParameterTrimmedLocalGap
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualRepellingFixedStar GeneralMultibrot.ActualFixedStarShrinks
open GeneralMultibrot.Slod
open GeneralMultibrot.ActualMultiStarMarks GeneralMultibrot.ActualMultiStarGraph
open GeneralMultibrot.ActualMultiStarGraphAvoidance GeneralMultibrot.ActualMultiStarGraphFrontier
open GeneralMultibrot.ActualMultiStarPulledMotion GeneralMultibrot.ActualMultiStarTrimmedGraph
open GeneralMultibrot.ActualMultiStarTrimmedLocalGap GeneralMultibrot.ActualClusterStar
open GeneralMultibrot.ActualClusterStarShrinks GeneralMultibrot.ActualMultiStarGeometry GeneralMultibrot.ActualDividingPeriodicPhases
namespace GeneralMultibrot.ActualMultiStarInteriorExhaustion
set_option maxHeartbeats 2800000

theorem actual_multistar_parameter_interior_exhaustion {d q N:ℕ}(hd:2 ≤ d)(hq:0 < q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a:ℂ}(ha:a∈RepellingInfinite d){R:ℝ}(hR:0 < R)
    (hNo:∀i:ℕ,0 < i→criticalOrbit d a i∉multiPiece hd a q R N 0):
    let A:=dividingPhases d hd a q
    let U:=fun n:ℕ=>parameterPiece E A (R/(d:ℝ)) a n
    ∀c∈multibrotSet d,c∈U 0→(∀n,c∈closure (U n))→∀n,c∈U n:=by
  intro A U
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let C:=globalChart d hd
  have hF:MapsTo (fun z:ℂ=>z^d) A A:=dividing_forward hd hq ha
  have hQ:A⊆eventualPhaseSet d 0 q:=fun _ hu=>hu.1
  have hGeom(n:ℕ):a∈U n∧IsOpen (U n):=by
    have h:=actual_parameterPiece_geometry hd hq E hE hQ (by positivity:0 < R/(d:ℝ)) ha n
    exact ⟨h.1,h.2.1⟩
  obtain ⟨Y,hMotion⟩:=actual_multistar_pulled_motion hd hq E hE ha hQ hF hR
  have hAllow(u:ℂ)(hu:u∈A)(c:ℂ)(hc:c∈U 0):PhaseAllowed d (fun p=>globalPhi d hd p.1 p.2) c u:=
    actual_parameter_piece_phase_allowed hd E hE hF hc ⟨(hQ hu).1,by simpa using hu⟩
  obtain ⟨D₀,M₀,_,_,hMark₀,hRay₀,_⟩:=hMotion 0
  intro c hcM hc₀ hCl m
  by_contra hOut
  have hFront:c∈frontier (U m):=by
    rw [(hGeom m).2.frontier_eq]
    exact ⟨hCl m,hOut⟩
  have hOwn:=actual_multistar_graph_frontier hd hq E hE hQ hF hR Y.land hc₀ hFront
  obtain ⟨u₀,hu₀,hOwnP⟩:∃u∈A,orbitPoint d c c m=Y.Y u c:=by
    change orbitPoint d c c m∈multiInitialGraph hd A q R Y.Y c at hOwn
    have hzG:greenPotential d c (orbitPoint d c c m)=0:=by
      change greenPotential d c ((criticalIter d c)^[m] c)=0
      rw [greenPotential_iterate d hd,show greenPotential d c c=(d:ℝ)*greenPotential d c 0 from by
        simpa [criticalIter,zero_pow (show d≠0 by omega)] using greenPotential_step d hd c 0,
        greenPotential_zero_of_mem hd hcM,mul_zero,mul_zero]
    rcases hOwn with hHigh|h
    · change R ≤ greenPotential d c (orbitPoint d c c m) at hHigh
      rw [hzG] at hHigh
      linarith
    · rcases h with h|⟨u,hu,t,ht,he⟩
      · obtain ⟨u,hu,he⟩:=h;exact ⟨u,hu,he.symm⟩
      · have hG:=actualPeriodicRay_green hd C (hQ hu).1 hq (by simpa using (hQ hu).2) (hAllow u hu c hc₀) ht
        rw [he,hzG] at hG
        linarith
  let x:=Y.Y u₀ a
  have hVertex:x∈markedVertices d hd a q:=actual_marked_vertex_of_label hd ha.1 rfl (fun u hu=>Y.land u hu a (hGeom 0).1) hu₀
  have hStars(k:ℕ):orbitPoint d a a m∈clusterStar hd a q R k x:=by
    let n:=m+k
    obtain ⟨D,M,hDepth,_,hMark,hRay,_⟩:=hMotion n
    obtain ⟨ρ,hρ,hGap⟩:=actual_multistar_trimmed_graph_local_gap hd hq (hGeom 0).2 ha.1 (hGeom 0).1 hQ hF hR Y hAllow D₀ M₀ hMark₀ hRay₀ hu₀ hc₀ k
    have hZc:ContinuousAt (fun t:ℂ=>orbitPoint d t t m) c:=
      (continuous_orbitPoint_joint d m).continuousAt.comp (continuous_id.continuousAt.prodMk continuous_id.continuousAt)
    have hDist:ContinuousAt (fun t:ℂ=>dist (orbitPoint d t t m) (Y.Y u₀ t)) c:=
      hZc.dist ((Y.holo u₀ hu₀).continuousOn.continuousAt ((hGeom 0).2.mem_nhds hc₀))
    have hv:∀ᶠ t in 𝓝 c,orbitPoint d t t m∈ball (Y.Y u₀ t) ρ:=by
      have h:=hDist.eventually_lt continuousAt_const (by rw [hOwnP,dist_self];exact hρ)
      exact h
    obtain ⟨b,hb,hbGap,hbBall⟩:=((mem_closure_iff_frequently.1 (hCl n)).and_eventually (hGap.and hv)).exists
    let G:=multiTrimmedGraph hd A q R Y.Y a k
    let Cb:=multiTrimmedGraph hd A q R Y.Y b k
    let J:=M.H (D.ψ b)
    have hMove:J '' G=Cb:=actual_multi_trimmed_motion hd ha.1 M (fun u hu=>hMark u hu b hb)
      (fun u hu t ht=>hRay u hu t ht b hb) k (hDepth k (by dsimp[n];omega) b hb)
    let F:ℂ→ℂ:=fun t=>(M.H (D.ψ t)).symm (orbitPoint d t t m)
    have hFc:ContinuousOn F (U n):=M.cont_symm.comp
      (D.ψd.continuousOn.prodMk ((continuous_orbitPoint_joint d m).comp (continuous_id.prodMk continuous_id)).continuousOn)
      (fun t ht=>⟨D.ψb.mapsTo ht,mem_univ _⟩)
    have hFsub:F '' U n⊆Gᶜ:=by
      rintro _ ⟨t,ht,rfl⟩ hG
      have hDyn:orbitPoint d t t m∈multiPulledGraph hd A q R Y.Y t k:=by
        have hh: (M.H (D.ψ t)) (F t)∈multiPulledGraph hd A q R Y.Y t k:=
          hDepth k (by dsimp[n];omega) t ht ▸ mem_image_of_mem _ hG.1
        simpa [F] using hh
      have hDiag:t∈multiPulledGraph hd A q R Y.Y t n:=by
        change orbitPoint d t t n∈multiInitialGraph hd A q R Y.Y t
        change orbitPoint d t (orbitPoint d t t m) k∈multiInitialGraph hd A q R Y.Y t at hDyn
        dsimp [n]
        rwa [Nat.add_comm m k,orbitPoint_add]
      exact actual_multistar_pulled_graph_avoidance hd hq E hE hQ hF hR Y.periodic Y.land le_rfl ht hDiag
    have hTube:J.symm '' ball (Y.Y u₀ b) ρ⊆Gᶜ:=by
      rintro _ ⟨w,hw,rfl⟩ h
      have hh:J (J.symm w)∈Cb:=hMove ▸ mem_image_of_mem J h
      exact hbGap w hw (by simpa using hh)
    have hTb:IsPreconnected (J.symm '' ball (Y.Y u₀ b) ρ):=(convex_ball _ _).isPreconnected.image _ J.symm.continuous.continuousOn
    have hxTube:x∈J.symm '' ball (Y.Y u₀ b) ρ:=by
      refine ⟨Y.Y u₀ b,mem_ball_self hρ,?_⟩
      change (M.H (D.ψ b)).symm (Y.Y u₀ b)=x
      rw [←hMark u₀ hu₀ b hb,Homeomorph.symm_apply_apply]
    have hbTube:F b∈J.symm '' ball (Y.Y u₀ b) ρ:=⟨orbitPoint d b b m,hbBall,rfl⟩
    have hFb:F b∈connectedComponentIn Gᶜ x:=hTb.subset_connectedComponentIn hxTube hTube hbTube
    have hImageConn:IsPreconnected (F '' U n):=isPreconnected_connectedComponentIn.image _ hFc
    have hFa:F a∈connectedComponentIn Gᶜ (F b):=
      hImageConn.subset_connectedComponentIn (mem_image_of_mem _ hb) hFsub (mem_image_of_mem _ (hGeom n).1)
    rw [←connectedComponentIn_eq hFb] at hFa
    have hBase:F a=orbitPoint d a a m:=by dsimp [F];rw [D.ψ0];exact (M.H 0).symm_apply_eq.mpr (M.start _).symm
    rw [hBase] at hFa
    exact (connectedComponentIn_mono x (actual_multi_trim_complement_subset_cluster hd hq ha rfl (fun u hu=>Y.land u hu a (hGeom 0).1) hR k)) hFa
  have hStarI:=actual_cluster_intersection_singleton hd hq ha hVertex hR hNo
  have hEq:orbitPoint d a a m=x:=by
    have h:orbitPoint d a a m∈⋂k:ℕ,closure (clusterStar hd a q R k x):=
      mem_iInter.2 fun k=>subset_closure (hStars k)
    rw [hStarI] at h
    exact mem_singleton_iff.1 h
  have hPre:orbitPoint d a (orbitPoint d a x 0) q=orbitPoint d a x 0:=by
    simpa only [orbitPoint_zero] using (vertex_periodic hd hq ha.1 hVertex).2
  have hCrit:criticalOrbit d a (m+1)=orbitPoint d a a m:=by
    change orbitPoint d a 0 (m+1)=_
    rw [orbitPoint_add,orbitPoint_succ,orbitPoint_zero,zero_pow (show d≠0 by omega),zero_add]
  exact critical_orbit_cannot_meet_preperiodic ha (m:=0) (n:=q) hq hPre (m+1) (hCrit.trans hEq)

end GeneralMultibrot.ActualMultiStarInteriorExhaustion
