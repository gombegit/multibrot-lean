/- Actual nonreturning parameter puzzle exhaustion: true sparse
critical-value pullback rings, one simple diagonal zero at a
high ray, connected dynamical ring, true parameter frontier
exclusion, then the actual metric QC ring-sum contradiction. -/
module
public import GeneralMultibrot.ActualParameterMotionRingAssembly
public import GeneralMultibrot.ActualParameterDiagonalCount
public import GeneralMultibrot.ActualMultiParameterHighSample
public import GeneralMultibrot.ActualNestedJordanRingConnected
public import GeneralMultibrot.ActualJordanPuzzleHighRay
public import GeneralMultibrot.ActualMultiNonreturnSparseTimes
public import GeneralMultibrot.ActualMultiNonreturnCriticalValueShrink
public import GeneralMultibrot.ActualMultiStarGraphFrontier
public import GeneralMultibrot.ActualMultiPuzzleJordan
public import GeneralMultibrot.ActualMultiStarPulledMotion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualNonreturnValueBranches
open GeneralMultibrot.ActualRepellingFixedStar GeneralMultibrot.ActualRelativeFirstKingdom
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualParameterPuzzleNest GeneralMultibrot.ActualParameterPulledMotion
open GeneralMultibrot.ActualParameterTransportPieces GeneralMultibrot.ActualParameterInitialGraph
open GeneralMultibrot.ActualParameterGraphFrontier GeneralMultibrot.ActualParameterDiagonalCount
open GeneralMultibrot.ActualMovingZeroCount
open GeneralMultibrot.ActualNestedJordanRingConnected GeneralMultibrot.ActualJordanPuzzleHighRay
open GeneralMultibrot.ActualGenericPuzzleJordan GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualParameterMotionRingAssembly GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualParameterPuzzleGeometry GeneralMultibrot.ActualNonreturnStrictRings GeneralMultibrot.ActualCommonYoccozItinerary GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualMultiStarPulledMotion GeneralMultibrot.ActualMultiStarMarks
open GeneralMultibrot.ActualMultiStarGraph GeneralMultibrot.ActualMultiStarGraphFrontier
open GeneralMultibrot.ActualMultiStarTransportPieces GeneralMultibrot.ActualMultiParameterHighSample
open GeneralMultibrot.ActualMultiNonreturnValueBranches GeneralMultibrot.ActualMultiNonreturnSparseTimes
open GeneralMultibrot.ActualMultiPuzzleJordan GeneralMultibrot.ActualMultiStarEscape
open GeneralMultibrot.ActualMultiStarGeometry GeneralMultibrot.ActualDividingPeriodicPhases
namespace GeneralMultibrot.ActualMultiNonreturnParameterRingRigidity
set_option maxHeartbeats 2600000

theorem actual_multi_nonreturn_exhausted_parameter_nest_subsingleton {d q N:ℕ}(hd:2 ≤ d)(hq:0 < q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a:ℂ}(ha:a∈RepellingInfinite d){R:ℝ}(hR:0 < R)
    (hNo:∀ i : ℕ, 0 < i → criticalOrbit d a i∉multiPiece hd a q R N 0)
    :
    let A:=dividingPhases d hd a q
    let U:=fun n:ℕ=>parameterPiece E A (R/(d:ℝ)) a n
    let F:=⋂n:ℕ,closure (U n)
    IsPreconnected F→(∀n,F⊆U n)→F.Subsingleton:=by
  intro A U F hFc hFU
  have hR':0 < R/(d:ℝ):=by positivity
  have hFwd:MapsTo (fun z:ℂ=>z^d) A A:=dividing_forward hd hq ha
  have hQ:A⊆eventualPhaseSet d 0 q:=fun _ hu=>hu.1
  have hMono:Antitone U:=actual_parameterPiece_antitone hd E hFwd hR' a
  have hGeom(n:ℕ):a∈U n∧ IsOpen (U n)∧ IsSimplyConnected (U n)∧ IsCompact (closure (U n)):=by
    have h:=actual_parameterPiece_geometry hd hq E hE hQ hR' ha n
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  have hBound(n:ℕ):IsBounded (U n):=(hGeom n).2.2.2.isBounded.subset subset_closure
  obtain ⟨r,hr,j₀,hCl,k,hkr,hStep,hVisit,hBij,hImage,hAvoid⟩:=
    actual_multi_nonreturn_sparse_degree_one_times hd hq ha hR hNo
  let j:=N+r
  let O:=multiOrbitPiece hd a q R N j₀
  let W:=multiOrbitPiece hd a q R j j₀
  let K:=closure W
  have hKO:K⊆O:=hCl
  have hOo:IsOpen O:=multiOrbitPiece_open hd hq ha R N j₀
  have hOb:IsBounded O:=multiOrbitPiece_bounded hd hq ha R N j₀
  have hWo:IsOpen W:=multiOrbitPiece_open hd hq ha R j j₀
  have hKc:IsCompact K:=(multiOrbitPiece_bounded hd hq ha R j j₀).isCompact_closure
  have hWJ:TauCeti.IsJordanDomain W:=
    actual_multi_puzzle_jordan hd hq ha (by positivity) j (multi_critical_orbit_mem_region hd hq ha hR j j₀)
  have hOJ:TauCeti.IsJordanDomain O:=
    actual_multi_puzzle_jordan hd hq ha (by positivity) N (multi_critical_orbit_mem_region hd hq ha hR N j₀)
  have hRing:IsPreconnected (O\K):=actual_nested_Jordan_ring_preconnected hOo
    isPreconnected_connectedComponentIn hWJ hKO
  obtain ⟨n₀,hClU⟩:=actual_parameter_nest_eventually_closure_inside hd hq E hE hQ hFwd hR' ha j (hFU j)
  let L:=closure (U n₀)
  have hLU:L⊆U j:=hClU n₀ le_rfl
  obtain ⟨Y,hMotion⟩:=actual_multistar_pulled_motion hd hq E hE ha hQ hFwd hR
  obtain ⟨D,M,hG,hComm,_,_,hHigh⟩:=hMotion j
  have hLcomp:IsCompact L:=(hGeom n₀).2.2.2
  obtain ⟨z₀,hz₀,hMax⟩:=hLcomp.exists_isMaxOn ⟨a,subset_closure (hGeom n₀).1⟩
    (f:=fun c=>‖D.ψ c‖) (D.ψd.continuousOn.mono hLU).norm
  have hzMax:‖D.ψ z₀‖ < 1:=mem_ball_zero_iff.1 (D.ψb.mapsTo (hLU hz₀))
  let ρ:ℝ:=(‖D.ψ z₀‖+1)/2
  have hρ:ρ < 1:=by dsimp [ρ];linarith
  have hρL:∀c∈L,‖D.ψ c‖ < ρ:=fun c hc=>(hMax hc).trans_lt (by dsimp [ρ];linarith)
  obtain ⟨B₀,hB₀⟩:=hLcomp.isBounded.subset_ball (0:ℂ)
  let B:=max (1:ℝ) B₀
  have hB0:0 < B:=one_pos.trans_le (le_max_left _ _)
  have hB:L⊆ball (0:ℂ) B:=hB₀.trans (ball_subset_ball (le_max_right _ _))
  have kMono:StrictMono k:=strictMono_nat_of_lt_succ fun i=>by have h:=hStep i;omega
  have kLarge(i:ℕ):i ≤ k i:=by
    induction i with
    | zero=>omega
    | succ i ih=>have h:=hStep i;omega
  let ℓ:=fun i:ℕ=>k (i+n₀)
  let V:=fun i:ℕ=>U (N+ℓ i)
  let p:=fun i:ℕ=>fun c:ℂ=>((criticalIter d c)^[ℓ i]) c
  let Z:=fun i=>transportValue (d:=d) D M (ℓ i)
  have hℓj(i:ℕ):j ≤ N+ℓ i:=by dsimp [j,ℓ];have h:=hkr (i+n₀);omega
  have hℓ0(i:ℕ):n₀ ≤ N+ℓ i:=by dsimp [ℓ];have h:=kLarge (i+n₀);omega
  have hVL(i:ℕ):closure (V i)⊆L:=closure_mono (hMono (hℓ0 i))
  have hVU(i:ℕ):closure (V i)⊆U j:=(hVL i).trans hLU
  have hp(i:ℕ):DifferentiableOn ℂ (p i) (U j):=by
    intro c hc
    have hPair:AnalyticAt ℂ (fun t:ℂ=>(t,t)) c:=analyticAt_id.prod analyticAt_id
    have hP:AnalyticAt ℂ (fun t:ℂ=>orbitPoint d t t (ℓ i)) c:=
      AnalyticAt.comp (g:=fun (w : ℂ × ℂ)=>orbitPoint d w.1 w.2 (ℓ i))
        (f:=fun t:ℂ=>(t,t)) (analyticAt_orbitPoint_joint d (ℓ i) (c,c)) hPair
    exact hP.differentiableAt.differentiableWithinAt
  have hGI(i:ℕ):MapsTo (Z i) (U (j+ℓ i)) W:=by
    have hMap:=actual_multistar_transport_component hd hq E hE ha hQ hFwd hR
      Y.periodic Y.land D M j (ℓ i) (hMono (Nat.le_add_right _ _)) (hG j (by omega))
    have he:multiOrbitPiece hd a q R j (ℓ i+1)=W:=
      (connectedComponentIn_eq (hVisit (i+n₀))).symm
    simpa only [Z,he] using hMap
  have hFront(i:ℕ)(c:ℂ)(hc:c∈frontier (V i)):Z i c∉O:=by
    have hcU:c∈U j:=hVU i (frontier_subset_closure hc)
    have hOwn:=actual_multistar_graph_frontier_inside hd hq E hE hQ hFwd hR Y.land hcU hc
    have hFwdGraph:p i c∈multiPulledGraph hd A q R Y.Y c N:=by
      change ((criticalIter d c)^[N]) (((criticalIter d c)^[ℓ i]) c)∈multiInitialGraph hd A q R Y.Y c
      rw [←iterate_add_apply]
      exact hOwn
    have hZg:Z i c∈multiPulledGraph hd A q R Y.Y a N:=by
      have hImg:=hG N (by dsimp [j];omega) c hcU
      obtain ⟨w,hw,he⟩:=hImg.symm ▸ hFwdGraph
      have hEq:w=Z i c:=by
        change w=(M.H (D.ψ c)).symm (p i c)
        rw [←he,Homeomorph.symm_apply_apply]
      exact hEq ▸ hw
    rw [actual_multi_pulled_graph_base_eq hd ha.1 hQ (fun u hu=>Y.land u hu a (hGeom 0).1) N] at hZg
    exact fun hcO=>hZg (connectedComponentIn_subset _ _ hcO)
  let χ:=fun (w : ℂ × ℂ) =>globalChi d hd w.1 w.2
  have hPhaseA:(pulledPhases d N A).Finite:=
    pulledPhases_finite hd (eventualPhaseSet_finite hd hq |>.subset hQ)
  obtain ⟨u,hu,hRay⟩:=actual_Jordan_puzzle_high_ray hd ha.1 hPhaseA
    (fun _ hv=>hv.1) (fun _ hv=>pulled_dividing_lands hd ha.1 N hv)
    (by positivity) hOJ
  let t:ℝ:=(R/(d:ℝ)^(N+1)+R/(d:ℝ)^N)/2
  have hGap:R/(d:ℝ)^(N+1) < R/(d:ℝ)^N:=by
    apply div_lt_div_of_pos_left hR (by positivity)
    rw [pow_succ]
    exact lt_mul_of_one_lt_right (by positivity) (by exact_mod_cast (show 1 < d by omega))
  have ht:R/(d:ℝ)^(N+1) < t:=by dsimp [t];linarith
  have htR:t < R/(d:ℝ)^N:=by dsimp [t];linarith
  let x₀:=rayPt χ a u t
  have hxO:x₀∈O:=hRay t (lt_trans (by positivity) ht) htR
  have hxK:x₀∉K:=by
    intro hx
    have hCap:K⊆{z|greenPotential d a z ≤ R/(d:ℝ)^j}:=
      closure_minimal (fun z hz=>(show greenPotential d a z < R/(d:ℝ)^j from
        (connectedComponentIn_subset _ _ hz).1).le)
        (isClosed_le ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const)
    have hxPot:=hCap hx
    change greenPotential d a (rayPt χ a u t) ≤ R/(d:ℝ)^j at hxPot
    rw [ray_green hd (globalChart d hd) ha.1 hu (lt_trans (by positivity) ht)] at hxPot
    exact (not_lt_of_ge hxPot) ((div_le_div_of_nonneg_left hR.le (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ d by omega)) (show N+1 ≤ j by dsimp [j];omega))).trans_lt ht)
  have hOne(i:ℕ)(x:ℂ)(hx:x∈O\K):One (diagonal D M (p i) x) (V i):=by
    obtain ⟨D',M',hG',hComm',_,_,hHigh'⟩:=hMotion (N+ℓ i)
    have hHighOne:=actual_multi_nonreturn_high_sample_one hd hq E hE ha hR hNo
      (show N ≤ j by dsimp [j];omega) (hℓj i) Y.periodic Y.land D M D' M'
      hComm hHigh (hG' (N+ℓ i) (by omega)) hComm' hHigh' hu ht
    have hFron:∀y∈O\K,∀c∈frontier (V i),diagonal D M (p i) y c≠0:=by
      intro y hy c hc he
      have hEq:p i c=M.H (D.ψ c) y:=sub_eq_zero.1 he
      have hZ:Z i c=y:=by
        change (M.H (D.ψ c)).symm (p i c)=y
        rw [hEq,Homeomorph.symm_apply_apply]
      exact hFront i c hc (hZ.symm ▸ hy.1)
    exact actual_diagonal_count_const (hGeom j).2.1 D M
      (hGeom (N+ℓ i)).2.1 (hGeom (N+ℓ i)).2.2.1 (hBound _) (hGeom (N+ℓ i)).1
      (hVU i) hRing (hp i) hFron ⟨hxO,hxK⟩ hHighOne hx
  have hDiverge:¬Summable (fun i:(univ:Set ℕ)=>(1:ℝ)/(1:ℕ)):=by
    haveI:Infinite (↑(univ:Set ℕ)):=Infinite.of_injective
      (fun n:ℕ=>(⟨n,mem_univ n⟩:↑(univ:Set ℕ)))
      (fun a b h=>congrArg Subtype.val h)
    simpa only [Nat.cast_one,div_one,summable_const_iff] using (one_ne_zero:(1:ℝ)≠0)
  apply actual_motion_ring_rigidity hFc (S:=univ) (N:=fun _=>1) hB0 hρ
    (hGeom j).2.1 hOo hOb hKc hKO M D.ψ p V D.ψd D.ψb.injOn D.ψb.image_eq
    (fun i _=>hp i) (fun i _=>(hGeom (N+ℓ i)).2.1)
    (fun i _=>(subset_closure.trans (hVL i)).trans hB)
    (fun i _=>hVU i) (fun i _ c hc=>hρL c (hVL i (subset_closure hc))) ?_
    (fun i _=>hFront i) ?_ ?_ ?_ hDiverge
  · intro i _ c hc hz
    have he:diagonal D M (p i) (Z i c) c=0:=by
      unfold ActualParameterDiagonalCount.diagonal
      change p i c-M.H (D.ψ c) ((M.H (D.ψ c)).symm (p i c))=0
      simp
    exact (hOne i _ hz).2 _ hc he
  · intro i _ c hc
    exact ⟨hFU _ hc,subset_closure (hGI i (hFU _ hc))⟩
  · intro i _ y hy hyK
    apply Set.encard_le_one_iff.2
    intro c c' hc hc'
    have h0(z:ℂ)(hz:Z i z=y):diagonal D M (p i) y z=0:=by
      unfold ActualParameterDiagonalCount.diagonal
      rw [←hz]
      change p i z-M.H (D.ψ z) ((M.H (D.ψ z)).symm (p i z))=0
      simp
    exact (hOne i y ⟨hy,hyK⟩).1 _ hc.1 _ hc'.1 (h0 _ hc.2) (h0 _ hc'.2)
  · intro i _ i' _ hi c hc
    have he:j+ℓ i ≤ N+ℓ i':=by
      dsimp [j,ℓ]
      have h:=hStep (i+n₀)
      have hM:=kMono.monotone (show i+n₀+1 ≤ i' + n₀ by omega)
      omega
    exact subset_closure (hGI i (hMono he hc))

end GeneralMultibrot.ActualMultiNonreturnParameterRingRigidity
