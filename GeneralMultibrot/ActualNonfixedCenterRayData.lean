/- True periodic ray data for every nonfixed physical center pair.
This is the genuine general-degree replacement of the quadratic
shortcut nonzero phase => nonfixed periodic point. -/
module
public import GeneralMultibrot.UnboundedNonfixedPairs
public import GeneralMultibrot.UnboundedActualCenterWind
public import GeneralMultibrot.CenterContactClassification
public import GeneralMultibrot.ActualFiniteLandingPortrait
public import GeneralMultibrot.RepellingAccessFinish
public import GeneralMultibrot.UnboundedActualSideAngleApprox
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.UnboundedNonfixedPairs GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.CenterContactClassification GeneralMultibrot.RepellingAccessibility GeneralMultibrot.ActualFiniteLandingPortrait
open GeneralMultibrot.UnboundedActualSideAngleApprox
open GeneralMultibrot.CenterDynamicalLC GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.UnboundedActualPairUndo
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 2300000

lemma actual_center_phase_unit_boundary {d p:ℕ}(hd:2≤d){c:ℂ}(hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c){j:ℕ}(hj:j<p){v:ℂ}(hv:‖v‖=1):
    G.H j v∈frontier (fatouComponent d c (orbitPoint d c 0 j)) ∧
      G.H j v∈frontier (filledJuliaSet d c):=by
  obtain ⟨B,hB⟩:=G.chart j hj.le
  let U:=fatouComponent d c (orbitPoint d c 0 j)
  have hUo:IsOpen U:=fatouComponent_isOpen _ _ _
  have hcv:G.H j v∈closure U:=by rw [hB];exact B.bijClosed.mapsTo (mem_closedBall_zero_iff.2 hv.le)
  have hnv:G.H j v∉U:=by
    intro h
    obtain ⟨w,hw,he⟩:=B.bijInner.surjOn h
    have hE:B.H w=B.H v:=he.trans (congrFun hB v)
    have hWV:=B.bijClosed.injOn (ball_subset_closedBall hw) (mem_closedBall_zero_iff.2 hv.le) hE
    exact (ne_of_lt (mem_ball_zero_iff.1 hw)) (by rw [hWV,hv])
  have hFront:G.H j v∈frontier U:=⟨hcv,by rwa [hUo.interior_eq]⟩
  have hK:G.H j v∈filledJuliaSet d c:=closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) (isClosed_filledJuliaSet hd c) hcv
  have hN:G.H j v∉interior (filledJuliaSet d c):=TauCeti.frontier_connectedComponentIn_subset_compl isOpen_interior (orbitPoint d c 0 j) hFront
  refine ⟨hFront,?_⟩
  exact ⟨subset_closure hK,hN⟩

theorem actual_nonfixed_pair_ray_data {d p:ℕ}(hd:2≤d){c:ℂ}(hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c){j:ℕ}(hj:j<p){α θ:ℝ}
    (hPair:Pair d p hd c G j α θ)(hNF:NF d α):
    let x:=G.H j (phaseAngle α)
    x∈frontier (fatouComponent d c (orbitPoint d c 0 j)) ∧
      (criticalIter d c)^[p] x≠x∧
      (phaseAngle θ)^(d^p)≠phaseAngle θ∧
      ∃ m:ℕ,0<m∧(phaseAngle θ)^(d^m)=phaseAngle θ ∧ (criticalIter d c)^[m] x=x:=by
  intro x
  have hν:=norm_phaseAngle α
  obtain ⟨hFront,hJ⟩:=actual_center_phase_unit_boundary hd hc G hj hν
  have hn:=hc.periodic.1
  obtain ⟨B,hB⟩:=G.chart j hj.le
  have hNFx:(criticalIter d c)^[p] x≠x:=by
    intro he
    have h:=actual_phase_power_return hd hc G hj 1 hν.le
    rw [one_mul,pow_one] at h
    have hEq:G.H j ((phaseAngle α)^d)=G.H j (phaseAngle α):=h.symm.trans he
    apply hNF
    apply B.bijClosed.injOn (mem_closedBall_zero_iff.2 (by rw [norm_pow,hν,one_pow])) (mem_closedBall_zero_iff.2 hν.le)
    simpa only [hB] using hEq
  have hMc: c∈multibrotSet d:=(center_finite_interiority hd hc).2.2
  have hNFθ:(phaseAngle θ)^(d^p)≠phaseAngle θ:=by
    intro he
    have hL:=image_ray_lands hd (globalChart d hd) hMc (norm_phaseAngle θ) p hPair.lands
    rw [he] at hL
    exact hNFx (tendsto_nhds_unique hL hPair.lands)
  obtain ⟨r,hr,hPer⟩:=hPair.periodic
  have hPhysPer:(criticalIter d c)^[r*p] x=x:=by
    rw [actual_phase_power_return hd hc G hj r hν.le,hPer]
  have hPP:PeriodicPointOfPeriod d c x (r*p):=⟨Nat.mul_pos hr hn,hPhysPer⟩
  let g:=minimalPeriod (criticalIter d c) x
  have hg:ExactPeriodicPoint d c x g:=periodicPoint_minimalPeriod hPP
  have hrep:=center_periodic_julia_repelling hd hc hJ hg
  obtain ⟨v,hv,⟨m,hm,hvm⟩,hvl⟩:=repelling_periodic_ray_accessible hd hg.1 (globalChart d hd) hMc hg.periodic.2 hrep
  have hPerθ:=periodic_anchor_forces_every_landing_phase hd hMc hg
    (norm_pos_iff.mp (zero_lt_one.trans hrep)) hm hv (norm_phaseAngle θ) hvl hPair.lands hvm
  have hPhysM:(criticalIter d c)^[m] x=x:=by
    have hL:=image_ray_lands hd (globalChart d hd) hMc (norm_phaseAngle θ) m hPair.lands
    rw [hPerθ] at hL
    exact (tendsto_nhds_unique hL hPair.lands)
  exact ⟨hFront,hNFx,hNFθ,m,hm,hPerθ,hPhysM⟩


/-- A true periodic non-return-fixed boundary landing yields the
correct marked periodic internal direction in any actual chart. -/
theorem actual_boundary_nonfixed_pair {d p m:ℕ}(hd:2≤d)(hm:0<m){c x:ℂ}
    (hc:IsCenter d c p)(G:MarkedPhaseFamily d p c){j:ℕ}(hj:j<p)
    (hx:x∈frontier (fatouComponent d c (orbitPoint d c 0 j)))
    (hPer:(criticalIter d c)^[m] x=x)(hNFx:(criticalIter d c)^[p] x≠x)
    {θ:ℝ}(hθ:θ∈landingAngles d hd c x):
    ∃ α∈Ioo (-(1/2):ℝ) (1/2),x=G.H j (phaseAngle α) ∧ Pair d p hd c G j α θ ∧ NF d α:=by
  obtain ⟨B,hB⟩:=G.chart j hj.le
  obtain ⟨v,hv,hxv⟩:=B.bijClosed.surjOn hx.1
  have hV:‖v‖=1:=by
    have h:=mem_closedBall_zero_iff.1 hv
    by_contra! hne
    have hi:v∈ball 0 1:=mem_ball_zero_iff.2 (lt_of_le_of_ne h hne)
    have hu:=B.bijInner.mapsTo hi
    rw [hxv] at hu
    have hUo:IsOpen (fatouComponent d c (orbitPoint d c 0 j)):=fatouComponent_isOpen _ _ _
    exact hx.2 (by rwa [hUo.interior_eq])
  have hX:x=G.H j v:=by rw [hB,hxv]
  have hnf:v^d≠v:=by
    intro he
    have ht:=actual_phase_power_return hd hc G hj 1 hV.le
    rw [one_mul,pow_one,he,←hX] at ht
    exact hNFx ht
  have hM:(criticalIter d c)^[m*p] x=x:=by
    rw [iterate_mul]
    exact (show IsFixedPt ((criticalIter d c)^[m]) x from hPer).iterate p
  have hpv:v^(d^m)=v:=by
    have ht:=actual_phase_power_return hd hc G hj m hV.le
    rw [←hX,hM,hX,hB] at ht
    exact B.bijClosed.injOn (mem_closedBall_zero_iff.2 (by rw [norm_pow,hV,one_pow])) hv ht.symm
  have hne:v≠-1:=by
    intro he
    rcases Nat.even_or_odd d with hEven|hOdd
    · have hEm:Even (d^m):=Nat.even_pow.2 ⟨hEven,hm.ne'⟩
      rw [he,hEm.neg_one_pow] at hpv
      norm_num at hpv
    · exact hnf (by rw [he,hOdd.neg_one_pow])
  obtain ⟨α,ha,hb,hα⟩:=angle_centered hV
  have ha':-(1/2:ℝ)<α:=lt_of_le_of_ne ha fun he=>hne (by rw [←hα,←he,phaseAngle_neg_half])
  refine ⟨α,⟨ha',hb⟩,by rw [hα,hX],?_,?_⟩
  · refine ⟨?_,⟨m,hm,by rwa [hα]⟩,?_⟩
    · intro he
      have h:v=1:=hα.symm.trans he
      exact hnf (by rw [h,one_pow])
    · rwa [hα,←hX]
  · unfold NF
    rwa [hα]

end GeneralMultibrot.ActualMotionQuasisymmetry
