/- True strictly nested dynamical rings recur infinitely often in the
nonreturning model. Non-shielded a priori rings would send the actual
critical orbit into the shrinking repelling fixed stars, impossible
for an infinite injective orbit. -/
module
public import GeneralMultibrot.ActualFixedStarShrinks
public import GeneralMultibrot.ActualPuzzleClosureRay
public import GeneralMultibrot.RepellingRayStability
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualCommonYoccozItinerary GeneralMultibrot.ActualRelativeFirstKingdom GeneralMultibrot.ActualCriticalPairPuzzleItinerary
open GeneralMultibrot.ActualNonreturnValueBranches GeneralMultibrot.ActualRepellingFixedStar
open GeneralMultibrot.ActualFixedStarShrinks GeneralMultibrot.ActualPuzzleClosureRay
open GeneralMultibrot.RepellingRayStability GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.ActualNonreturnStrictRings
set_option maxHeartbeats 1700000

lemma orbitPiece_antitone {d:ℕ}(hd:2≤d){c b:ℂ}(hc:c∈RepellingInfinite d)
    (hb:ExactPeriodicPoint d c b 1){R:ℝ}(hR:0 < R)(j:ℕ):
    Antitone (fun n:ℕ=>orbitPiece hd c b R n j):=by
  have hFwd:=actual_fixed_portrait_forward hd hc.1 hb.periodic.2
  apply antitone_nat_of_succ_le
  intro n
  exact connectedComponentIn_mono _ (actual_depth_puzzle_region_nested hd c hFwd hR n)

lemma actual_orbitPiece_iterate_image {d:ℕ}(hd:2≤d){c b:ℂ}(hc:c∈RepellingInfinite d)
    (hb:ExactPeriodicPoint d c b 1){R:ℝ}(hR:0 < R)(n k:ℕ):
    ∀j:ℕ,((criticalIter d c)^[k]) '' orbitPiece hd c b R (n+k) j=orbitPiece hd c b R n (j+k):=by
  induction k with
  | zero=>intro j; simp only [iterate_zero,image_id,Nat.add_zero]
  | succ k ih=>
    intro j
    rw [iterate_succ,image_comp,show n+k.succ=n+k+1 by omega,(orbitPiece_step hd hc hb hR (n+k) j).1,ih (j+1)]
    rw [show j+1+k=j+k.succ by omega]

/-- If a genuine physical deeper orbit piece is not strictly compact
inside its ancestor, its actual image after the ancestor depth is
inside the corresponding fixed star. -/
theorem actual_degenerate_orbit_ring_hits_star {d N k j:ℕ}(hd:2≤d)(hk:0 < k){c b:ℂ}
    (hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1){R:ℝ}(hR:0 < R)
    (hNo:¬closure (orbitPiece hd c b R (N+k) j)⊆orbitPiece hd c b R N j):
    criticalOrbit d c (j+N)∈fixedStar hd c b R k:=by
  let Θ:=actualLandedPhases d hd c b
  let U:=orbitPiece hd c b R (N+k) j
  let V:=orbitPiece hd c b R N j
  let W:=orbitPiece hd c b R k (j+N)
  let F:ℂ→ℂ:=(criticalIter d c)^[N]
  obtain ⟨z,hzU,hzV⟩:=not_subset.1 hNo
  have hUV:U⊆V:=orbitPiece_antitone hd hc hb hR j (by omega)
  have hzClV:z∈closure V:=closure_mono hUV hzU
  have hzGreen:greenPotential d c z≤R/(d:ℝ)^(N+k):=by
    apply closure_minimal (s:=U) (t:={w:ℂ|greenPotential d c w≤R/(d:ℝ)^(N+k)})
      ?_ (isClosed_le ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const) hzU
    intro w hw
    have h:greenPotential d c w<R/(d:ℝ)^(N+k):=(connectedComponentIn_subset _ _ hw).1
    exact h.le
  have hRlt:R/(d:ℝ)^(N+k)<R/(d:ℝ)^N:=by
    have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
    apply div_lt_div_of_pos_left hR (by positivity)
    rw [pow_add]
    exact lt_mul_of_one_lt_right (by positivity) (one_lt_pow₀ hdR hk.ne')
  let B:=puzzleRegion hd c (pulledPhases d N Θ) (R/(d:ℝ)^N)
  have hFin:(pulledPhases d N Θ).Finite:=pulledPhases_finite hd (actual_fixed_full_portrait_finite hd hc hb)
  have hL:∀u∈pulledPhases d N Θ,∃w:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 w):=
    fun u hu=>pulled_initial_portrait_lands hd hc.1 hu
  have hBo:IsOpen B:=(actual_puzzle_region_open_bounded hd hc.1 hFin (fun _ hu=>hu.1) hL (R/(d:ℝ)^N)).1
  have hzCut:z∈completeRaySet hd c (pulledPhases d N Θ):=by
    by_contra hCut
    have hzB:z∈B:=⟨hzGreen.trans_lt hRlt,hCut⟩
    obtain ⟨w,hwz,hwV⟩:=mem_closure_iff.1 hzClV _ hBo.connectedComponentIn (mem_connectedComponentIn hzB)
    apply hzV
    change z∈V
    rw [show V=connectedComponentIn B w from connectedComponentIn_eq hwV,←connectedComponentIn_eq hwz]
    exact mem_connectedComponentIn hzB
  have hFC:Continuous F:=(show Differentiable ℂ F from iterate_holo d c N).continuous
  have hFW:F '' U=W:=by simpa only [F,U,W,Nat.add_comm N k] using actual_orbitPiece_iterate_image hd hc hb hR k N j
  have hFz:F z∈closure W:=by rw [←hFW]; exact image_closure_subset_closure_image hFC (mem_image_of_mem F hzU)
  have hCut:F z∈completeRaySet hd c Θ:=by
    rw [←completeRaySet_preimage_exact hd hc.1 (A:=Θ) (fun _ hu=>hu.1) N] at hzCut
    exact hzCut
  have hbCl:b∈closure W:=by
    obtain ⟨u,hu,⟨t,ht,he⟩|hL⟩:=hCut
    · have hOrbit:=criticalOrbit_in_filled_of_connected hd hc.1 (j+N)
      exact actual_puzzle_component_closure_ray_landing hd hc.1 (A:=pulledPhases d k Θ) (fun _ hv=>hv.1)
        (by positivity:0<R/(d:ℝ)^k) hOrbit hu.1 hu.2 ht (he.symm ▸ hFz)
    · have hEq:F z=b:=tendsto_nhds_unique hL hu.2
      exact hEq ▸ hFz
  exact fixedStar_contains_incident_piece hd hc hb hR k hbCl (orbitPiece_mem hd hc hb hR k (j+N))

/-- An infinite critical orbit cannot converge to a repelling fixed
point: the actual polynomial secant has a uniform expansion >1 near it. -/
theorem actual_critical_orbit_not_tendsto_repelling_fixed {d:ℕ}(hd:2≤d){c b:ℂ}
    (hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1):
    ¬Tendsto (criticalOrbit d c) atTop (𝓝 b):=by
  intro hT
  have hRep:=hc.2.1 b 1 hb.periodic
  have hCont:Continuous (fun z:ℂ=>secant d c z b 1):=
    (continuous_secant_joint d 1).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hNear:∀ᶠz in 𝓝 b,1<‖secant d c z b 1‖:=hCont.norm.continuousAt.eventually (lt_mem_nhds (by change 1<‖secant d c b b 1‖; rwa [secant_diagonal]))
  obtain ⟨N,hN⟩:=eventually_atTop.1 (hT.eventually hNear)
  have hGrow:∀k:ℕ,‖criticalOrbit d c N-b‖≤‖criticalOrbit d c (N+k)-b‖:=by
    intro k
    induction k with
    | zero=>simp
    | succ k ih=>
      refine ih.trans ?_
      have hE:=secant_sub_identity d c (criticalOrbit d c (N+k)) b 1
      rw [show orbitPoint d c b 1=b from hb.periodic.2] at hE
      have he:orbitPoint d c (criticalOrbit d c (N+k)) 1=criticalOrbit d c (N+k+1):=by
        simp only [orbitPoint,iterate_one,criticalOrbit_succ,criticalIter]
      have hE':criticalOrbit d c (N+k+1)-b=(criticalOrbit d c (N+k)-b)*secant d c (criticalOrbit d c (N+k)) b 1:=he ▸ hE
      rw [show N+k.succ=N+k+1 by omega,hE',norm_mul]
      exact le_mul_of_one_le_right (norm_nonneg _) (hN (N+k) (by omega)).le
  have hLimit:Tendsto (fun k:ℕ=>‖criticalOrbit d c (N+k)-b‖) atTop (𝓝 0):=by
    have h:=hT.comp (tendsto_add_atTop_nat N)
    simpa only [Function.comp_def,Nat.add_comm,sub_self,norm_zero] using h.sub_const b |>.norm
  have hNonzero:criticalOrbit d c N≠b:=by
    intro he
    have hEq:criticalOrbit d c (N+1)=criticalOrbit d c N:=by
      rw [criticalOrbit_succ,he]
      simpa only [orbitPoint,iterate_one,criticalIter] using hb.periodic.2
    have :=hc.2.2 hEq
    omega
  exact not_le_of_gt (norm_pos_iff.2 (sub_ne_zero.2 hNonzero)) (ge_of_tendsto' hLimit hGrow)

/-- There are infinitely many actual strict rings at some fixed
positive thickness, as soon as the critical value misses one star. -/
theorem actual_infinitely_many_strict_orbit_rings {d N:ℕ}(hd:2≤d){c b:ℂ}(hc:c∈RepellingInfinite d)
    (hb:ExactPeriodicPoint d c b 1){R:ℝ}(hR:0 < R)(s:ℕ)(hEscape:c∉fixedStar hd c b R s):
    ∃k:ℕ,0 < k∧{j:ℕ|closure (orbitPiece hd c b R (N+k) j)⊆orbitPiece hd c b R N j}.Infinite:=by
  by_contra hNo
  have hFin(k:ℕ)(hk:0 < k):{j:ℕ|closure (orbitPiece hd c b R (N+k) j)⊆orbitPiece hd c b R N j}.Finite:=by
    by_contra hInf
    exact hNo ⟨k,hk,hInf⟩
  apply actual_critical_orbit_not_tendsto_repelling_fixed hd hc hb
  refine tendsto_def.2 fun O hO=>?_
  obtain ⟨M,hM⟩:=actual_fixedStar_shrinks hd hc hb hR s hEscape hO
  let k:=max M 1
  have hk:0<k:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK:closure (fixedStar hd c b R k)⊆O:=hM k (le_max_left _ _)
  obtain ⟨B,hB⟩:=(hFin k hk).bddAbove
  filter_upwards [eventually_gt_atTop (B+N)] with i hi
  let j:=i-N
  have hj:j+N=i:=by dsimp [j];omega
  have hjB:B<j:=by dsimp [j];omega
  have hNeg:¬closure (orbitPiece hd c b R (N+k) j)⊆orbitPiece hd c b R N j:=
    fun h=>not_le_of_gt hjB (hB h)
  have hStar:=actual_degenerate_orbit_ring_hits_star hd hk hc hb hR hNeg
  rw [hj] at hStar
  exact hK (subset_closure hStar)

end GeneralMultibrot.ActualNonreturnStrictRings
