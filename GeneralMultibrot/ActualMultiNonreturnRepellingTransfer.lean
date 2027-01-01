/- Genuine dynamical nonreturn transfers through the actual all-depth
parameter graph motion, then rules out all nonrepelling cycles using
the true finite-puzzle Schwarz theorem. No use of global MLC. -/
module
public import GeneralMultibrot.ActualMultiNonrepellingPuzzleReturn
public import GeneralMultibrot.ActualMultiStarTransportPieces
public import GeneralMultibrot.ActualMultiStarInteriorExhaustion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualNonrepellingPuzzleReturn GeneralMultibrot.ActualNonreturnValueBranches
open GeneralMultibrot.ActualParameterPuzzleNest GeneralMultibrot.ActualParameterInitialGraph
open GeneralMultibrot.ActualParameterPulledMotion GeneralMultibrot.ActualParameterTransportPieces
open GeneralMultibrot.ActualParameterPulledGraphAvoidance GeneralMultibrot.ActualParameterPuzzleInitialMarks
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualPrimitiveNestCutAvoidance GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.Slod
open GeneralMultibrot.ActualMultiStarPulledMotion GeneralMultibrot.ActualMultiStarMarks
open GeneralMultibrot.ActualMultiStarGraph GeneralMultibrot.ActualMultiStarGraphAvoidance
open GeneralMultibrot.ActualDividingPeriodicPhases GeneralMultibrot.ActualMultiStarTransportPieces
open GeneralMultibrot.ActualMultiStarGeometry GeneralMultibrot.ActualMultiNonreturnValueBranches GeneralMultibrot.ActualMultiStarEscape
open GeneralMultibrot.ActualMultiNonrepellingPuzzleReturn GeneralMultibrot.ActualMultiStarTrimmedGraph
namespace GeneralMultibrot.ActualMultiNonreturnRepellingTransfer
set_option maxHeartbeats 2800000

/-- Same-source true all-depth parameter membership and a genuine
nonreturn at a imply all periodic cycles at c are repelling. -/
theorem actual_multi_nonreturn_parameter_cycles_repelling {d q N:ℕ}(hd:2 ≤ d)(hq:0 < q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a:ℂ}(ha:a∈RepellingInfinite d){R:ℝ}(hR:0 < R)
    (hNo:∀ i : ℕ,0 < i → criticalOrbit d a i∉multiPiece hd a q R N 0)
    {c:ℂ}(hcM:c∈multibrotSet d)
    (hAll:∀n:ℕ,c∈parameterPiece E (dividingPhases d hd a q) (R/(d:ℝ)) a n):
    ∀z:ℂ,∀p:ℕ,PeriodicPointOfPeriod d c z p → 1<‖cycleMultiplier d c z p‖:=by
  let A:=dividingPhases d hd a q
  let U:=fun n:ℕ=>parameterPiece E A (R/(d:ℝ)) a n
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let n₀:=N+1
  have hF:MapsTo (fun z:ℂ=>z^d) A A:=dividing_forward hd hq ha
  have hQ:A⊆eventualPhaseSet d 0 q:=fun _ hu=>hu.1
  have hUnit:∀u∈A,‖u‖=1:=fun u hu=>hu.1.1
  have hAF:A.Finite:=(eventualPhaseSet_finite hd hq).subset hQ
  have hGeom(n:ℕ):a∈U n∧IsOpen (U n):=by
    have h:=actual_parameterPiece_geometry hd hq E hE hQ (by positivity:0 < R/(d:ℝ)) ha n
    exact ⟨h.1,h.2.1⟩
  have hMono:Antitone U:=actual_parameterPiece_antitone hd E hF (by positivity) a
  obtain ⟨Y,hMotion⟩:=actual_multistar_pulled_motion hd hq E hE ha hQ hF hR
  have hLanding(u:ℂ)(hu:u∈A):Tendsto (DynamicalRays.rayPt χ c u) (𝓝[>]0) (𝓝 (Y.Y u c)):=by
    have he:actualPeriodicRay d χ c u q=DynamicalRays.rayPt χ c u:=funext (base_periodic_ray_eq hd hcM u)
    have h:=Y.land u hu c (hAll 0)
    change Tendsto (actualPeriodicRay d χ c u q) (𝓝[>]0) (𝓝 (Y.Y u c)) at h
    rwa [he] at h
  let W:=piece hd c A R n₀ 0
  have hNoC:∀ i : ℕ,0 < i → criticalOrbit d c i∉W:=by
    intro i hi hRet
    let k:=i-1
    let n:=n₀+k
    have hk:k+1=i:=by dsimp[k];omega
    have hn:N ≤ n:=by dsimp[n,n₀];omega
    obtain ⟨D,M,hGraph,_,_,_,_⟩:=hMotion n
    let B:=puzzleRegion hd a (pulledPhases d n₀ A) (R/(d:ℝ)^n₀)
    let V:=puzzleRegion hd c (pulledPhases d n₀ A) (R/(d:ℝ)^n₀)
    let F₀:ℂ→ℂ:=fun t=>(M.H (D.ψ t)).symm 0
    let J:=M.H (D.ψ c)
    have hGC:multiPulledGraph hd A q R Y.Y c n₀=Vᶜ:=actual_multi_pulled_graph_base_eq hd hcM hQ (fun u hu=>Y.land u hu c (hAll 0)) n₀
    have hGA:multiPulledGraph hd A q R Y.Y a n₀=Bᶜ:=actual_multi_pulled_graph_base_eq hd ha.1 hQ (fun u hu=>Y.land u hu a (hGeom 0).1) n₀
    have hGraph':∀t∈U n,M.H (D.ψ t) '' Bᶜ=multiPulledGraph hd A q R Y.Y t n₀:=by
      intro t ht
      rw [←hGA]
      exact hGraph n₀ (by dsimp[n];omega) t ht
    have hFc:ContinuousOn F₀ (U n):=M.cont_symm.comp (D.ψd.continuousOn.prodMk continuousOn_const)
      (fun t ht=>⟨D.ψb.mapsTo ht,mem_univ _⟩)
    have hFsub:F₀ '' U n⊆B:=by
      rintro _ ⟨t,ht,rfl⟩
      by_contra hOut
      have hImg:(M.H (D.ψ t)) (F₀ t)∈multiPulledGraph hd A q R Y.Y t n₀:=hGraph' t ht ▸ mem_image_of_mem _ hOut
      change (M.H (D.ψ t)) ((M.H (D.ψ t)).symm 0)∈_ at hImg
      rw [Homeomorph.apply_symm_apply] at hImg
      have hCrit:t∈multiPulledGraph hd A q R Y.Y t N:=by
        change ((criticalIter d t)^[N]) t∈multiInitialGraph hd A q R Y.Y t
        change ((criticalIter d t)^[N+1]) 0∈multiInitialGraph hd A q R Y.Y t at hImg
        rwa [iterate_succ_apply,PolynomialCovering.criticalIter_zero (by omega:0 < d)] at hImg
      exact actual_multistar_pulled_graph_avoidance hd hq E hE hQ hF hR Y.periodic Y.land hn ht hCrit
    have hF0:F₀ a=0:=by dsimp[F₀];rw [D.ψ0];exact (M.H 0).symm_apply_eq.mpr (M.start 0).symm
    have hBase:0∈F₀ '' U n:=hF0 ▸ mem_image_of_mem _ (hGeom n).1
    have hZ:F₀ c∈multiPiece hd a q R n₀ 0:=
      (isPreconnected_connectedComponentIn.image _ hFc).subset_connectedComponentIn hBase hFsub (mem_image_of_mem _ (hAll n))
    have hVal:transportValue (d:=d) D M k c∈multiOrbitPiece hd a q R n₀ i:=by
      have hMap:=actual_multistar_transport_component hd hq E hE ha hQ hF hR Y.periodic Y.land D M n₀ k subset_rfl
        (fun t ht=>hGraph n₀ (by dsimp[n];omega) t ht)
      simpa only [hk] using hMap (hAll n)
    have hPhys:criticalOrbit d c i=((criticalIter d c)^[k]) c:=by
      rw [←hk]
      change orbitPoint d c 0 (k+1)=orbitPoint d c c k
      rw [orbitPoint_add,orbitPoint_succ,orbitPoint_zero,zero_pow (show d≠0 by omega),zero_add]
    have hJW:J.symm '' W⊆B:=by
      rintro _ ⟨w,hw,rfl⟩
      by_contra hOut
      have hImg:J (J.symm w)∈multiPulledGraph hd A q R Y.Y c n₀:=hGraph' c (hAll n) ▸ mem_image_of_mem _ hOut
      rw [hGC,Homeomorph.apply_symm_apply] at hImg
      exact hImg (connectedComponentIn_subset _ _ hw)
    have h0W:0∈W:=mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_,hRet⟩)
    have hZim:F₀ c∈J.symm '' W:=⟨0,h0W,rfl⟩
    have hVim:transportValue (d:=d) D M k c∈J.symm '' W:=⟨criticalOrbit d c i,hRet,by simp [J,transportValue,hPhys]⟩
    have hPre:IsPreconnected (J.symm '' W):=isPreconnected_connectedComponentIn.image _ J.symm.continuous.continuousOn
    have hIn:transportValue (d:=d) D M k c∈multiPiece hd a q R n₀ 0:=by
      have h:=hPre.subset_connectedComponentIn hZim hJW hVim
      change transportValue (d:=d) D M k c∈connectedComponentIn B 0
      change F₀ c∈connectedComponentIn B 0 at hZ
      rw [connectedComponentIn_eq hZ] -- orient by base component
      exact h
    have hOrbitEq:multiOrbitPiece hd a q R n₀ i=multiPiece hd a q R n₀ 0:=by
      change connectedComponentIn B (criticalOrbit d a i)=connectedComponentIn B 0
      calc
        _=connectedComponentIn B (transportValue (d:=d) D M k c):=connectedComponentIn_eq hVal
        _=_:=(connectedComponentIn_eq hIn).symm
    have hca:criticalOrbit d a i∈multiPiece hd a q R n₀ 0:=hOrbitEq ▸ multiOrbitPiece_mem hd hq ha hR n₀ i
    exact hNo i hi (multiPiece_antitone hd hq ha hR (by dsimp[n₀];omega) hca)
  intro z p hz
  by_contra! hNon
  exact hNoC p hz.1 (actual_multi_nonrepelling_cycle_critical_return hd hcM hAF hUnit hF hLanding (fun u hu=>Y.periodic u hu c (hAll 0)) (fun u hu=>Y.repelling u hu c (hAll 0)) hR hz hNon n₀)

end GeneralMultibrot.ActualMultiNonreturnRepellingTransfer
