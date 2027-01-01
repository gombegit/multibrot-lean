/- A physical multi-star graph has infinitely many actual strict
orbit rings under absolute nonreturn. Degenerate pieces force an
orbit into a shrinking marked periodic cluster, and a finite union
of repelling cycles cannot be the limit of the infinite critical orbit. -/
module
public import GeneralMultibrot.ActualClusterStarShrinks
public import GeneralMultibrot.ActualNonreturnStrictRings
public import GeneralMultibrot.CanonicalActualSmallSameSideComplete
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualClusterStarShrinks GeneralMultibrot.ActualClusterStar
open GeneralMultibrot.ActualMultiStarGeometry GeneralMultibrot.ActualMultiStarEscape
open GeneralMultibrot.ActualDividingPeriodicPhases GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualPuzzleDomainMapping GeneralMultibrot.ActualPuzzleClosureRay
open GeneralMultibrot.ActualCriticalPairPuzzleItinerary GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualNonreturnStrictRings
open GeneralMultibrot.RepellingRayStability
namespace GeneralMultibrot.ActualMultiNonreturnStrictRings
set_option maxHeartbeats 3500000

theorem actual_degenerate_multi_ring_hits_cluster {d Q N k j:ℕ}(hd:2≤d)(hQ:0<Q)(hk:0<k)
    {c:ℂ}(hc:c∈RepellingInfinite d){R:ℝ}(hR:0<R)
    (hNo:¬closure (multiPiece hd c Q R (N+k) (criticalOrbit d c j))⊆multiPiece hd c Q R N (criticalOrbit d c j)):
    ∃b∈markedVertices d hd c Q,criticalOrbit d c (j+N)∈clusterStar hd c Q R k b:=by
  let A:=dividingPhases d hd c Q
  let U:=multiPiece hd c Q R (N+k) (criticalOrbit d c j)
  let V:=multiPiece hd c Q R N (criticalOrbit d c j)
  let W:=multiPiece hd c Q R k (criticalOrbit d c (j+N))
  let F:ℂ→ℂ:=(criticalIter d c)^[N]
  obtain ⟨z,hzU,hzV⟩:=not_subset.1 hNo
  have hUV:U⊆V:=multiPiece_antitone hd hQ hc hR (Nat.le_add_right _ _)
  have hzClV:z∈closure V:=closure_mono hUV hzU
  have hzGreen:greenPotential d c z≤R/(d:ℝ)^(N+k):=by
    apply closure_minimal (s:=U) (t:={w:ℂ|greenPotential d c w≤R/(d:ℝ)^(N+k)})
      ?_ (isClosed_le ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const) hzU
    intro w hw
    have hh:greenPotential d c w<R/(d:ℝ)^(N+k):=(connectedComponentIn_subset _ _ hw).1
    exact hh.le
  have hRlt:R/(d:ℝ)^(N+k)<R/(d:ℝ)^N:=by
    have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
    apply div_lt_div_of_pos_left hR (by positivity)
    rw [pow_add]
    exact lt_mul_of_one_lt_right (by positivity) (one_lt_pow₀ hdR hk.ne')
  let B:=multiRegion hd c Q R N
  have hBo:IsOpen B:=(multiRegion_open_bounded hd hQ hc.1 R N).1
  have hzCut:z∈completeRaySet hd c (pulledPhases d N A):=by
    by_contra hCut
    have hzB:z∈B:=⟨hzGreen.trans_lt hRlt,hCut⟩
    obtain ⟨w,hwz,hwV⟩:=mem_closure_iff.1 hzClV _ hBo.connectedComponentIn (mem_connectedComponentIn hzB)
    apply hzV
    change z∈connectedComponentIn B (criticalOrbit d c j)
    rw [connectedComponentIn_eq hwV,←connectedComponentIn_eq hwz]
    exact mem_connectedComponentIn hzB
  have hFC:Continuous F:=return_continuous d c N
  have hFW:F '' U=W:=by simpa only [F,U,W,Nat.add_comm N k] using multiOrbit_iterate_image hd hQ hc hR k N j
  have hFz:F z∈closure W:=by rw [←hFW];exact image_closure_subset_closure_image hFC (mem_image_of_mem F hzU)
  have hCut:F z∈completeRaySet hd c A:=by
    rw [←completeRaySet_preimage_exact hd hc.1 (A:=A) (fun _ hu=>hu.1.1) N] at hzCut
    exact hzCut
  obtain ⟨u,hu,hL⟩:=hCut
  have hu':=hu
  obtain ⟨_,b,hb,_⟩:=hu'
  have hbCl:b∈closure W:=by
    rcases hL with ⟨t,ht,he⟩|hLand
    · exact actual_puzzle_component_closure_ray_landing hd hc.1 (A:=pulledPhases d k A) (fun _ hv=>hv.1)
        (by positivity:0<R/(d:ℝ)^k) (criticalOrbit_in_filled_of_connected hd hc.1 (j+N)) hb.1 hb.2 ht (he.symm ▸ hFz)
    · have hEq:F z=b:=tendsto_nhds_unique hLand hb.2
      exact hEq ▸ hFz
  refine ⟨b,⟨u,hu,hb⟩,?_⟩
  exact multiStar_subset_clusterStar hd hQ hc ⟨u,hu,hb⟩ R k
    (multiStar_contains_incident_piece hd hQ hc (vertex_periodic hd hQ hc.1 ⟨u,hu,hb⟩) hR k hbCl
      (mem_connectedComponentIn (multi_critical_orbit_mem_region hd hQ hc hR k (j+N))))

/-- Absolute infinite critical orbit cannot asymptotically approach
the finite marked repelling Q-periodic set. -/
theorem actual_orbit_not_approaching_periodic_vertices {d Q:ℕ}(hd:2≤d)(hQ:0<Q){c:ℂ}(hc:c∈RepellingInfinite d):
    ¬∀ε:ℝ,0<ε→∀ᶠj:ℕ in atTop,∃b∈markedVertices d hd c Q,criticalOrbit d c j∈ball b ε:=by
  intro h
  let W:=markedVertices d hd c Q
  let F:= (criticalIter d c)^[Q]
  have hFin:=vertices_finite hd hQ c
  obtain ⟨s,hs,hSep⟩:=actual_finite_mark_separation hFin
  have hF:Continuous F:=return_continuous d c Q
  have hNear(b:ℂ)(hb:b∈W):∀ᶠδ:ℝ in 𝓝[>]0,∀z∈ball b δ,F z∈ball b (s/3):=by
    have hFix:F b=b:=(vertex_periodic hd hQ hc.1 hb).2
    have hB:ball b (s/3)∈𝓝 (F b):=by rw [hFix];exact ball_mem_nhds _ (by positivity)
    have hV:F ⁻¹' ball b (s/3)∈𝓝 b:=hF.continuousAt hB
    obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.1 hV
    filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ z hz
    exact hR (ball_subset_ball hδ.2.le hz)
  have hAll:∀ᶠδ:ℝ in 𝓝[>]0,∀b∈W,∀z∈ball b δ,F z∈ball b (s/3):=by
    have he:=(Finset.eventually_all hFin.toFinset).2 (fun b hb=>hNear b (hFin.mem_toFinset.1 hb))
    exact he.mono fun δ hδ b hb=>hδ b (hFin.mem_toFinset.2 hb)
  have hSmall:∀ᶠδ:ℝ in 𝓝[>] 0,δ∈Ioo 0 (s/3):=Ioo_mem_nhdsGT (by positivity)
  obtain ⟨δ,hδ,hδF⟩:=(hSmall.and hAll).exists
  obtain ⟨i,hi⟩:=eventually_atTop.1 (h δ hδ.1)
  obtain ⟨b,hb,hb0⟩:=hi i le_rfl
  have hStep(k:ℕ):F (criticalOrbit d c (i+Q*k))=criticalOrbit d c (i+Q*(k+1)):=by
    change (criticalIter d c)^[Q] ((criticalIter d c)^[i+Q*k] 0)=(criticalIter d c)^[i+Q*(k+1)] 0
    rw [←iterate_add_apply,show Q+(i+Q*k)=i+Q*(k+1) by ring]
  have hStay(k:ℕ):criticalOrbit d c (i+Q*k)∈ball b δ:=by
    induction k with
    | zero=>simpa using hb0
    | succ k ih=>
      have hB:=hδF b hb _ ih
      rw [hStep] at hB
      obtain ⟨y,hy,hyB⟩:=hi (i+Q*(k+1)) (Nat.le_add_right _ _)
      have he:y=b:=by
        by_contra hne
        have hh:=hSep y hy b hb hne
        have hD:=dist_triangle y (criticalOrbit d c (i+Q*(k+1))) b
        rw [dist_comm y (criticalOrbit d c (i+Q*(k+1)))] at hD
        linarith [mem_ball.1 hB,mem_ball.1 hyB,hδ.2]
      exact he ▸ hyB
  have hT:Tendsto (fun k:ℕ=>criticalOrbit d c (i+Q*k)) atTop (𝓝 b):=by
    apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨L,hL⟩:=eventually_atTop.1 (h (min ε (s/3)) (lt_min hε (by positivity)))
    refine ⟨L,?_⟩
    intro k hk
    have hIndex:L ≤ i+Q*k:=by
      have hh:=Nat.mul_le_mul_right k (show 1≤Q by omega)
      rw [one_mul] at hh
      omega
    obtain ⟨y,hy,hyB⟩:=hL _ hIndex
    have hB:=hStay k
    have he:y=b:=by
      by_contra hne
      have hh:=hSep y hy b hb hne
      have hD:=dist_triangle y (criticalOrbit d c (i+Q*k)) b
      rw [dist_comm y (criticalOrbit d c (i+Q*k))] at hD
      linarith [mem_ball.1 hB,mem_ball.1 hyB,hδ.2,min_le_right ε (s/3)]
    exact (mem_ball.1 (he ▸ hyB)).trans_le (min_le_left _ _)
  have hB:=vertex_periodic hd hQ hc.1 hb
  have hRep:=hc.2.1 b Q hB
  have hCont:Continuous (fun z:ℂ=>secant d c z b Q):=
    (continuous_secant_joint d Q).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hSec:∀ᶠz in 𝓝 b,1<‖secant d c z b Q‖:=hCont.norm.continuousAt.eventually
    (lt_mem_nhds (by change 1<‖secant d c b b Q‖;rwa [secant_diagonal]))
  obtain ⟨K,hK⟩:=eventually_atTop.1 (hT.eventually hSec)
  have hGrow(k:ℕ):‖criticalOrbit d c (i+Q*K)-b‖≤‖criticalOrbit d c (i+Q*(K+k))-b‖:=by
    induction k with
    | zero=>simp
    | succ k ih=>
      refine ih.trans ?_
      have hE:=secant_sub_identity d c (criticalOrbit d c (i+Q*(K+k))) b Q
      rw [hB.2,show orbitPoint d c (criticalOrbit d c (i+Q*(K+k))) Q=criticalOrbit d c (i+Q*(K+k+1)) from hStep (K+k)] at hE
      rw [show K+k.succ=K+k+1 by omega,hE,norm_mul]
      exact le_mul_of_one_le_right (norm_nonneg _) (hK (K+k) (Nat.le_add_right _ _)).le
  have hLimit:Tendsto (fun k:ℕ=>‖criticalOrbit d c (i+Q*(K+k))-b‖) atTop (𝓝 0):=by
    have h':=hT.comp (tendsto_add_atTop_nat K)
    simpa only [Function.comp_def,Nat.add_comm,sub_self,norm_zero] using (h'.sub_const b).norm
  have hNe:criticalOrbit d c (i+Q*K)≠b:=
    critical_orbit_cannot_meet_preperiodic hc (m:=0) (n:=Q) hQ (by simpa using hB.2) _
  exact not_le_of_gt (norm_pos_iff.2 (sub_ne_zero.2 hNe)) (ge_of_tendsto' hLimit hGrow)

theorem actual_infinitely_many_strict_multi_rings {d Q N:ℕ}(hd:2≤d)(hQ:0<Q){c:ℂ}
    (hc:c∈RepellingInfinite d){R:ℝ}(hR:0<R)
    (hNo:∀i:ℕ,0 < i → criticalOrbit d c i∉multiPiece hd c Q R N 0):
    ∃k:ℕ,0<k∧{j:ℕ|closure (multiPiece hd c Q R (N+k) (criticalOrbit d c j))⊆
      multiPiece hd c Q R N (criticalOrbit d c j)}.Infinite:=by
  by_contra hNoR
  have hFin(k:ℕ)(hk:0<k):{j:ℕ|closure (multiPiece hd c Q R (N+k) (criticalOrbit d c j))⊆
      multiPiece hd c Q R N (criticalOrbit d c j)}.Finite:=by
    by_contra hInf;exact hNoR ⟨k,hk,hInf⟩
  apply actual_orbit_not_approaching_periodic_vertices hd hQ hc
  intro ε hε
  have hW:=vertices_finite hd hQ c
  have hNear(b:ℂ)(hb:b∈markedVertices d hd c Q):∀ᶠk:ℕ in atTop,closure (clusterStar hd c Q R k b)⊆ball b ε:=by
    obtain ⟨L,hL⟩:=actual_clusterStar_shrinks hd hQ hc hb hR hNo (ball_mem_nhds b hε)
    exact (eventually_ge_atTop L).mono (fun k hk=>hL k hk)
  have hAll:∀ᶠk:ℕ in atTop,∀b∈markedVertices d hd c Q,closure (clusterStar hd c Q R k b)⊆ball b ε:=by
    have he:=(Finset.eventually_all hW.toFinset).2 (fun b hb=>hNear b (hW.mem_toFinset.1 hb))
    exact he.mono fun k hk b hb=>hk b (hW.mem_toFinset.2 hb)
  obtain ⟨k,hk,hStar⟩:=((eventually_gt_atTop 0).and hAll).exists
  obtain ⟨B,hB⟩:=(hFin k hk).bddAbove
  filter_upwards [eventually_gt_atTop (B+N)] with i hi
  let j:=i-N
  have hj:j+N=i:=by dsimp [j];omega
  have hjB:B<j:=by dsimp [j];omega
  have hNeg:¬closure (multiPiece hd c Q R (N+k) (criticalOrbit d c j))⊆multiPiece hd c Q R N (criticalOrbit d c j):=
    fun h=>not_le_of_gt hjB (hB h)
  obtain ⟨b,hb,hbS⟩:=actual_degenerate_multi_ring_hits_cluster hd hQ hk hc hR hNeg
  rw [hj] at hbS
  exact ⟨b,hb,hStar b hb (subset_closure hbS)⟩

end GeneralMultibrot.ActualMultiNonreturnStrictRings
