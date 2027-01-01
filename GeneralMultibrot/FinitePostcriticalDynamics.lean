module

public import GeneralMultibrot.ActualLandingPhasePeriod
public import GeneralMultibrot.LittleCycleDensity
public import GeneralMultibrot.PlanarTopologyFacts

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.LittleCycleNoLimit GeneralMultibrot.LittleCycleDensity
open GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.RepellingAccessibility GeneralMultibrot.RepellingRayStability

namespace GeneralMultibrot.FinitePostcriticalDynamics

set_option maxHeartbeats 1000000

/-- The plane complement of any finite physical set is preconnected.
This is an actual finite induction from planar Janiszewski and the
proved singleton complement theorem. -/
theorem finite_compl_preconnected {B : Set ℂ} (hB : B.Finite) :
    IsPreconnected Bᶜ := by
  induction B,hB using Set.Finite.induction_on with
  | empty=>simpa using (isPreconnected_univ : IsPreconnected (Set.univ : Set ℂ))
  | @insert a B ha hB ih=>
    rw [show insert a B={a}∪B from singleton_union]
    apply GeneralMultibrot.PlanarTopologyFacts.janiszewski_first _ _
      isCompact_singleton hB.isCompact
      (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) a).isPreconnected ih
    exact (subsingleton_singleton.anti inter_subset_left).isPreconnected

/-- Any orbit of a filled disk approaches its finite postcritical set.
The neighborhood result follows from actual boundedness and the checked
no-limit theorem, not from an a priori hyperbolic metric. -/
theorem eventually_near_finite_postcritical {d : ℕ} (hd : 2 ≤ d) {c z : ℂ}
    {B : Set ℂ} (hB : B.Finite) (hpost : ∀ i,1 ≤ i  →  criticalOrbit d c i ∈ B)
    {r : ℝ} (hr : 0 < r) (hf : ball z r ⊆ filledJuliaSet d c)
    {U : Set ℂ} (hU : IsOpen U) (hBU : B ⊆ U) :
    ∀ᶠ k : ℕ in atTop,(criticalIter d c)^[k] z ∈ U := by
  by_contra h
  have hh : ∃ᶠ k : ℕ in atTop,(criticalIter d c)^[k] z ∉ U := by
    simpa only [not_eventually] using h
  let R := 1+‖c‖
  have hR := iterate_filled_norm_bound d hd (hf (mem_ball_self hr))
  have hK : IsCompact (closedBall (0:ℂ) R∩Uᶜ) :=
    (isCompact_closedBall 0 R).inter_right hU.isClosed_compl
  obtain ⟨x,hx,hcl⟩ := hK.exists_mapClusterPt_of_frequently (l:=atTop)
      (f:=fun k : ℕ=>(criticalIter d c)^[k] z)
      (hh.mono fun k hk=>⟨mem_closedBall_zero_iff.2 (hR k),hk⟩)
  exact no_limit_outside_postcritical hd hB.isCompact (finite_compl_preconnected hB) hpost hr hf
    (fun hxB=>hx.2 (hBU hxB)) hcl

/-- A finite postcritical configuration which eventually enters a
repelling cycle contains no interior Fatou disk. This applies to actual
Misiurewicz parameters, and uses only actual finite-orbit dynamics. -/
theorem no_interior_finite_repelling_postcritical {d : ℕ} (hd : 2 ≤ d)
    {c : ℂ} {B : Set ℂ} (hB : B.Finite)
    (hpost : ∀ i,1 ≤ i  →  criticalOrbit d c i ∈ B)
    (hBforward : ∀ b ∈ B,∀ i,orbitPoint d c b i ∈ B)
    (hBrep : ∀ b ∈ B,∃ m p : ℕ,0 < p ∧
      orbitPoint d c (orbitPoint d c b m) p=orbitPoint d c b m ∧
      1 < ‖cycleMultiplier d c (orbitPoint d c b m) p‖) :
    interior (filledJuliaSet d c)=∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨r,hr,hf'⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  have hf : ball z r ⊆ filledJuliaSet d c := hf'.trans interior_subset
  let R := 1+‖c‖
  have hR := iterate_filled_norm_bound d hd (hf (mem_ball_self hr))
  obtain ⟨b,hb,hcl⟩ := (isCompact_closedBall (0:ℂ) R).exists_mapClusterPt_of_frequently (l:=atTop)
    (f:=fun k : ℕ=>(criticalIter d c)^[k] z)
    (Frequently.of_forall fun k=>mem_closedBall_zero_iff.2 (hR k))
  have hBb : b ∈ B := by
    by_contra h
    exact no_limit_outside_postcritical hd hB.isCompact (finite_compl_preconnected hB) hpost hr hf h hcl
  obtain ⟨m,p,hp,hfix,hrep⟩ := hBrep b hBb
  let w := orbitPoint d c b m
  have hwB : w ∈ B := hBforward b hBb m
  have hwJ := repelling_point_frontier hd hp hfix hrep
  have hwNot : w ∉ interior (filledJuliaSet d c) := hwJ.2
  have hconstant : (criticalIter d c)^[p] w=w := hfix
  have hm1 : cycleMultiplier d c w p ≠ 1 := by
    intro h
    rw [h,norm_one] at hrep
    exact lt_irrefl _ hrep
  obtain ⟨ψ,hψ0,hψ,hψfix⟩ := exists_analytic_periodic_branch hfix hm1
  obtain ⟨L,hL,η,hη,δ,hδ,hExp⟩ :=
    uniform_repelling_expansion hrep hψ.continuousAt hψ0 hψfix
  have hexp : ∀ v ∈ closedBall w δ,L*‖v-w‖ ≤ ‖orbitPoint d c v p-w‖ := by
    intro v hv
    have h := hExp c (mem_ball_self hη) v (by rwa [hψ0])
    simpa [hψ0] using h
  let B' := B \ {w}
  have hB' : B'.Finite := hB.subset sdiff_subset
  have hwB' : w ∉ B' := by simp [B']
  obtain ⟨s,hs,hsB⟩ := Metric.mem_nhds_iff.1 (hB'.isClosed.isOpen_compl.mem_nhds hwB')
  have hF : Continuous (fun v : ℂ=>orbitPoint d c v p) :=
    (continuous_orbitPoint_joint d p).comp (continuous_const.prodMk continuous_id)
  have hFnear : ∀ᶠ v in 𝓝 w,orbitPoint d c v p ∈ ball w (s/2) := by
    have h := hF.continuousAt (x:=w) |>.tendsto
    rw [hfix] at h
    exact h.eventually (ball_mem_nhds _ (half_pos hs))
  obtain ⟨e,he,heB⟩ := Metric.mem_nhds_iff.1 hFnear
  let a := min δ (min e (s/4))/2
  have ha : 0 < a := by dsimp [a]; positivity
  have haδ : a ≤ δ := by dsimp [a]; linarith [min_le_left δ (min e (s/4))]
  have hae : a < e := by dsimp [a]; linarith [(min_le_right δ (min e (s/4))).trans (min_le_left e (s/4))]
  have has : a < s/4 := by dsimp [a]; linarith [(min_le_right δ (min e (s/4))).trans (min_le_right e (s/4))]
  let U : Set ℂ := ⋃ v ∈ B,ball v a
  have hU : IsOpen U := isOpen_iUnion fun v=>isOpen_iUnion fun _=>isOpen_ball
  have hBU : B ⊆ U := by intro v hv; exact mem_iUnion.2 ⟨v,mem_iUnion.2 ⟨hv,mem_ball_self ha⟩⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_near_finite_postcritical hd hB hpost hr hf hU hBU)
  have hmcont : Continuous (fun v : ℂ=>orbitPoint d c v m) :=
    (continuous_orbitPoint_joint d m).comp (continuous_const.prodMk continuous_id)
  have hclw := hcl.continuousAt_comp hmcont.continuousAt
  have hfw := hclw.frequently (ball_mem_nhds w ha)
  obtain ⟨j,hj,hjw⟩ := frequently_atTop.1 hfw N
  let Z := (criticalIter d c)^[m+j] z
  have hZ : Z ∈ ball w a := by
    change orbitPoint d c ((criticalIter d c)^[j] z) m ∈ ball w a at hjw
    simpa [Z,orbitPoint,iterate_add_apply] using hjw
  have hZint := (iterate_interior_iff hd c (m+j) z).2 hz
  have hZne : Z ≠ w := fun e=>hwNot (e ▸ hZint)
  have hstay : ∀ k : ℕ,((criticalIter d c)^[p])^[k] Z ∈ ball w a := by
    intro k
    induction k with
    | zero=>simpa using hZ
    | succ k ih=>
      let v := ((criticalIter d c)^[p])^[k] Z
      have hv : v ∈ ball w a := ih
      have hFv : orbitPoint d c v p ∈ ball w (s/2) := heB (ball_subset_ball hae.le hv)
      have hu : orbitPoint d c v p ∈ U := by
        change (criticalIter d c)^[p] (((criticalIter d c)^[p])^[k] ((criticalIter d c)^[m+j] z)) ∈ U
        rw [← Function.iterate_mul,← iterate_add_apply,← iterate_add_apply]
        exact hN _ (by omega)
      obtain ⟨v',hv'⟩ := mem_iUnion.1 hu
      obtain ⟨hv'B,hv'ball⟩ := mem_iUnion.1 hv'
      have hvw : v'=w := by
        by_contra hne
        have hb' : v' ∈ B' := ⟨hv'B,hne⟩
        have hdist := dist_triangle v' (orbitPoint d c v p) w
        have h1 := mem_ball.1 hFv
        have h2 := mem_ball.1 hv'ball
        rw [dist_comm _ v'] at h2
        have hx : v' ∈ ball w s := mem_ball.2 (by linarith)
        exact hsB hx hb'
      rw [iterate_succ_apply']
      change orbitPoint d c v p ∈ ball w a
      simpa [hvw] using hv'ball
  have hpow : ∀ k : ℕ,L^k*‖Z-w‖ ≤ ‖((criticalIter d c)^[p])^[k] Z-w‖ := by
    intro k
    induction k with
    | zero=>simp
    | succ k ih=>
      rw [iterate_succ_apply']
      have he' := hexp _ (ball_subset_closedBall (ball_subset_ball haδ (hstay k)))
      calc
        _=L*(L^k*‖Z-w‖) := by rw [pow_succ]; ring
        _ ≤ L*‖((criticalIter d c)^[p])^[k] Z-w‖ := mul_le_mul_of_nonneg_left ih (zero_lt_one.trans hL).le
        _ ≤ _ := he'
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (a/‖Z-w‖) hL
  have hn : 0 < ‖Z-w‖ := norm_pos_iff.2 (sub_ne_zero.2 hZne)
  rw [div_lt_iff₀ hn] at hk
  exact not_lt_of_ge ((hpow k).trans (mem_ball_iff_norm.1 (hstay k)).le) hk

end GeneralMultibrot.FinitePostcriticalDynamics
