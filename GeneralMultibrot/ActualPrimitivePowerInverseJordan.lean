/- A unicritical polynomial step has Jordan inverse components over
a Jordan target with the critical value off its boundary. Construct
literal compact disk parametrizations by a continuous logarithm on
the CLOSED unit disk, using the Carathéodory chart and (if ramified)
its analytic divided difference. No global MRMT. SOURCE ONLY. -/
module
public import GeneralMultibrot.UnboundedJordanIndex
public import GeneralMultibrot.ActualAKLSPowerTopologicalLift
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
public import GeneralMultibrot.TauCeti.Analysis.Complex.PlaneSeparation.Inside
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.UnboundedPLYNetLoop (exists_log_disk)
open scoped Classical
namespace GeneralMultibrot.ActualPrimitivePowerInverseJordan
set_option maxHeartbeats 6000000

/-- A literal compact disk chart, injective on its entire compact
domain, gives a Jordan domain even without holomorphy. -/
theorem jordan_image_disk {Q:ℂ→ℂ}
    (hQ:ContinuousOn Q (closedBall 0 1))(hI:InjOn Q (closedBall 0 1)):
    TauCeti.IsJordanDomain (Q '' ball 0 1)∧frontier (Q '' ball 0 1)=Q '' sphere 0 1:=by
  let V:=Q '' ball (0:ℂ) 1
  have hO:IsOpen V:=isOpen_ball.image_of_continuousOn_of_injOn (E:=ℂ) (F:=ℂ)
    (hQ.mono ball_subset_closedBall) (hI.mono ball_subset_closedBall) rfl
  have hCl:closure V=Q '' closedBall 0 1:=by
    have hh:ContinuousOn Q (closure (ball (0:ℂ) 1)):=by
      rwa[closure_ball _ one_ne_zero]
    have hh' := TauCeti.image_closure_eq_closure_image isBounded_ball hh (fun _ _=>rfl)
    rw[closure_ball _ one_ne_zero] at hh'
    exact hh'.symm
  have hFr:frontier V=Q '' sphere 0 1:=by
    rw[hO.frontier_eq,hCl]
    ext z
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,hnu⟩
      refine ⟨u,mem_sphere_zero_iff_norm.2 ?_,rfl⟩
      have hu':‖u‖≤1:=mem_closedBall_zero_iff.1 hu
      exact le_antisymm hu' (le_of_not_gt fun hlt=>hnu ⟨u,mem_ball_zero_iff.2 hlt,rfl⟩)
    · rintro ⟨u,hu,rfl⟩
      refine ⟨⟨u,sphere_subset_closedBall hu,rfl⟩,?_⟩
      rintro ⟨v,hv,he⟩
      have hEq:=hI (ball_subset_closedBall hv) (sphere_subset_closedBall hu) he
      exact (not_lt_of_ge (mem_sphere_zero_iff_norm.1 hu).ge) (hEq ▸ mem_ball_zero_iff.1 hv)
  have hVb:Bornology.IsBounded V:=by
    exact ((isCompact_closedBall (0:ℂ) 1).image_of_continuousOn hQ).isBounded.subset (image_mono ball_subset_closedBall)
  have hVc:IsConnected V:=((convex_ball _ _).isConnected (nonempty_ball.2 one_pos)).image Q (hQ.mono ball_subset_closedBall)
  exact ⟨⟨hO,hVc,hVb,hFr.symm ▸
    (TauCeti.isJordanCurve_sphere (0:ℂ) one_pos).image (hQ.mono sphere_subset_closedBall) (hI.mono sphere_subset_closedBall)⟩,hFr⟩

/-- Continuous dth root of a nowhere zero function on the CLOSED disk.
Exactly the same branch is used at the interior and boundary. -/
theorem actual_disk_root {d:ℕ}(hd:0<d){g:ℂ→ℂ}
    (hC:ContinuousOn g (closedBall 0 1))(hN:∀z∈closedBall (0:ℂ) 1,g z≠0):
    ∃r:ℂ→ℂ,ContinuousOn r (closedBall 0 1)∧
      (∀z,r z≠0)∧∀z∈closedBall (0:ℂ) 1,(r z)^d=g z:=by
  obtain ⟨L,hL,hEq⟩:=exists_log_disk hC (w:=0) (fun z hz=>hN z (mem_closedBall_zero_iff.2 hz))
  let r:ℂ→ℂ:=fun z=>exp (L z/(d:ℂ))
  refine ⟨r,continuous_exp.comp_continuousOn (hL.div_const _),fun z=>exp_ne_zero _,?_⟩
  intro z hz
  change exp (L z/(d:ℂ))^d=g z
  rw[←Complex.exp_nat_mul]
  have hd0:(d:ℂ)≠0:=by exact_mod_cast (Nat.ne_of_gt hd)
  rw[show (d:ℂ)*(L z/(d:ℂ))=L z from by field_simp[hd0]]
  simpa using hEq z (mem_closedBall_zero_iff.1 hz)

/-- A closed Riemann parametrization of the actual target disk at a
chosen point. The sphere maps exactly to the actual frontier. -/
theorem actual_target_closed_chart {U:Set ℂ}(hU:TauCeti.IsJordanDomain U)
    {b:ℂ}(hb:b∈U):
    ∃G:ℂ→ℂ,ContinuousOn G (closedBall 0 1)∧DifferentiableOn ℂ G (ball 0 1)∧
      InjOn G (closedBall 0 1)∧G 0=b∧G '' ball 0 1=U∧
      G '' sphere 0 1=frontier U∧G '' closedBall 0 1=closure U:=by
  have hInt:TauCeti.filledHull (frontier U)\frontier U=U:=
    (hU.isJordanCurve_frontier.eq_filledHull_sdiff_of_isOpen_of_isBounded hU.isOpen hU.isBounded).symm
  obtain ⟨G,hGc,hGd,hGb,hGbdy,hG0,e,he⟩:=
    hU.isJordanCurve_frontier.exists_homeomorph_closedBall_filledHull (hInt.symm ▸ hb)
  have hGi:InjOn G (closedBall (0:ℂ) 1):=by
    intro u hu v hv hh
    have hh':e ⟨u,hu⟩=e ⟨v,hv⟩:=Subtype.ext (by rw[he,he];exact hh)
    exact congrArg Subtype.val (e.injective hh')
  have hGU:G '' ball 0 1=U:=hGb.image_eq.trans hInt
  have hCl:ContinuousOn G (closure (ball (0:ℂ) 1)):=by rwa[closure_ball _ one_ne_zero]
  have hGCl:=TauCeti.image_closure_eq_closure_image isBounded_ball hCl (fun _ _=>rfl)
  rw[closure_ball _ one_ne_zero,hGU] at hGCl
  exact ⟨G,hGc,hGd,hGi,hG0,hGU,hGbdy.image_eq,hGCl⟩

/-- A nonzero point in a compact disk chart factors through dslope,
including the zero where its value is the nonzero conformity
derivative. This is the genuine factor, not an a priori root. -/
theorem actual_divided_nonzero {G:ℂ→ℂ}
    (hC:ContinuousOn G (closedBall 0 1))(hD:DifferentiableOn ℂ G (ball 0 1))
    (hI:InjOn G (closedBall 0 1)):
    ContinuousOn (dslope G 0) (closedBall 0 1)∧
      (∀z∈closedBall (0:ℂ) 1,dslope G 0 z≠0)∧
      ∀z,G z-G 0=z*dslope G 0 z:=by
  have h00:(0:ℂ)∈closedBall 0 1:=mem_closedBall_self zero_le_one
  refine ⟨?_,?_,?_⟩
  · intro u hu
    rcases eq_or_ne u 0 with rfl|h
    · exact (continuousAt_dslope_same.2 (hD.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos)))).continuousWithinAt
    · exact ((continuousWithinAt_dslope_of_ne h).2 (hC u hu))
  · intro u hu h
    rcases eq_or_ne u 0 with rfl|hne
    · rw[dslope_same] at h
      exact GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hD
        (hI.mono ball_subset_closedBall) (mem_ball_self one_pos) h
    · rw[dslope_of_ne _ hne,slope_def_field,div_eq_zero_iff] at h
      rcases h with h|h
      · exact hne (hI hu h00 (sub_eq_zero.1 h))
      · exact hne (by simpa using h)
  · intro u
    have hh:=sub_smul_dslope G 0 u
    rw[sub_zero,smul_eq_mul] at hh
    exact hh.symm

lemma pow_mem_closed_unit {d:ℕ}{z:ℂ}(hz:z∈closedBall (0:ℂ) 1):
    z^d∈closedBall (0:ℂ) 1:=by
  rw[mem_closedBall_zero_iff,norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hz)
lemma pow_mem_open_unit {d:ℕ}(hd:0<d){z:ℂ}(hz:z∈ball (0:ℂ) 1):
    z^d∈ball (0:ℂ) 1:=by
  rw[mem_ball_zero_iff,norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz) (Nat.ne_of_gt hd)
lemma of_pow_mem_open_unit {d:ℕ}{z:ℂ}(hz:z^d∈ball (0:ℂ) 1):
    z∈ball (0:ℂ) 1:=by
  rw[mem_ball_zero_iff,norm_pow] at hz
  exact mem_ball_zero_iff.2 (lt_of_not_ge fun h=>not_lt_of_ge (one_le_pow₀ h) hz)

/-- At an interior critical value there is precisely ONE entire
inverse Jordan domain. All d branches close in this single actual
compact disk parametrization. -/
theorem actual_power_inverse_jordan_ramified {d:ℕ}(hd:0<d){c:ℂ}{U:Set ℂ}
    (hU:TauCeti.IsJordanDomain U)(hc:c∈U):
    TauCeti.IsJordanDomain ((fun z:ℂ=>z^d+c)⁻¹'U):=by
  obtain ⟨G,hGc,hGd,hGi,hG0,hGU,hGs,hGCl⟩:=actual_target_closed_chart hU hc
  obtain ⟨hC,hN,hFac⟩:=actual_divided_nonzero hGc hGd hGi
  obtain ⟨r,hr,hr0,hR⟩:=actual_disk_root hd hC hN
  let Q:ℂ→ℂ:=fun z=>z*r (z^d)
  have hQc:ContinuousOn Q (closedBall 0 1):=
    continuousOn_id.mul (hr.comp (continuousOn_id.pow d) (fun z hz=>pow_mem_closed_unit hz))
  have hQ(z:ℂ)(hz:z∈closedBall (0:ℂ) 1):Q z^d+c=G (z^d):=by
    change (z*r (z^d))^d+c=G (z^d)
    rw[mul_pow,hR _ (pow_mem_closed_unit hz),←hFac,hG0,sub_add_cancel]
  have hQi:InjOn Q (closedBall (0:ℂ) 1):=by
    intro u hu v hv he
    have hp:u^d=v^d:=hGi (pow_mem_closed_unit hu) (pow_mem_closed_unit hv)
      (by rw[←hQ u hu,←hQ v hv,he])
    change u*r (u^d)=v*r (v^d) at he
    rw[hp] at he
    exact mul_right_cancel₀ (hr0 _) he
  have hIm:Q '' ball 0 1=(fun z:ℂ=>z^d+c)⁻¹'U:=by
    ext x;constructor
    · rintro ⟨z,hz,rfl⟩
      change Q z^d+c∈U
      rw[hQ _ (ball_subset_closedBall hz),←hGU]
      exact mem_image_of_mem _ (pow_mem_open_unit hd hz)
    · intro hx
      change x^d+c∈U at hx
      rw[←hGU] at hx
      obtain ⟨u,hu,hux⟩:=hx
      let v:=x/(r u)
      have hvp:v^d=u:=by
        have he:x^d=u*(r u)^d:=by rw[hR _ (ball_subset_closedBall hu),←hFac,hG0,hux,add_sub_cancel_right]
        dsimp[v];rw[div_pow,he,mul_div_cancel_right₀ _ (pow_ne_zero _ (hr0 _))]
      have hv:v∈ball (0:ℂ) 1:=of_pow_mem_open_unit (hvp.symm ▸ hu)
      refine ⟨v,hv,?_⟩
      change (x/r u)*r (v^d)=x
      rw[hvp,div_mul_cancel₀ _ (hr0 _)]
  exact hIm ▸ (jordan_image_disk hQc hQi).1

/-- Off the closed target, every selected inverse point gives one
actual unramified compact disk chart; its boundary lies OUTSIDE the
full inverse open target. Thus no missing branch can contaminate
the connected component calculation. -/
theorem actual_power_inverse_jordan_unramified {d:ℕ}(hd:0<d){c:ℂ}{U:Set ℂ}
    (hU:TauCeti.IsJordanDomain U)(hc:c∉closure U)
    (x:ℂ)(hx:x^d+c∈U):
    TauCeti.IsJordanDomain (connectedComponentIn ((fun z:ℂ=>z^d+c)⁻¹'U) x):=by
  obtain ⟨G,hGc,hGd,hGi,hG0,hGU,hGs,hGCl⟩:=actual_target_closed_chart hU hx
  have hN:∀z∈closedBall (0:ℂ) 1,G z-c≠0:=by
    intro z hz he
    apply hc
    rw[←sub_eq_zero.1 he,←hGCl]
    exact mem_image_of_mem _ hz
  obtain ⟨r,hr,hr0,hR⟩:=actual_disk_root hd (g:=fun z:ℂ=>G z-c) (hGc.sub continuousOn_const) hN
  let ξ:=x/r 0
  have hξ:ξ^d=1:=by
    have h0:(r 0)^d=x^d:=by
      rw[hR _ (mem_closedBall_self zero_le_one),hG0,add_sub_cancel_right]
    dsimp[ξ];rw[div_pow,←h0,div_self (pow_ne_zero _ (hr0 _))]
  have hξ0:ξ≠0:=by
    intro he
    exact (zero_ne_one : (0:ℂ) ≠ 1) (by simpa only [he,zero_pow (Nat.ne_of_gt hd)] using hξ)
  let Q:ℂ→ℂ:=fun z=>ξ*r z
  have hQc:ContinuousOn Q (closedBall 0 1):=continuousOn_const.mul hr
  have hQ(z:ℂ)(hz:z∈closedBall (0:ℂ) 1):Q z^d+c=G z:=by
    change (ξ*r z)^d+c=G z
    rw[mul_pow,hξ,one_mul,hR z hz,sub_add_cancel]
  have hQi:InjOn Q (closedBall (0:ℂ) 1):=by
    intro u hu v hv he
    apply hGi hu hv
    rw[←hQ u hu,←hQ v hv,he]
  have hxQ:Q 0=x:=by
    change (x/r 0)*r 0=x
    exact div_mul_cancel₀ _ (hr0 _)
  obtain ⟨hJ,hFr⟩:=jordan_image_disk hQc hQi
  let W:=Q '' ball (0:ℂ) 1
  let V:=(fun z:ℂ=>z^d+c)⁻¹'U
  have hWV:W⊆V:=by
    rintro z ⟨v,hv,rfl⟩
    change Q v^d+c∈U
    rw[hQ _ (ball_subset_closedBall hv),←hGU]
    exact mem_image_of_mem _ hv
  have hxW:x∈W:=⟨0,mem_ball_self one_pos,hxQ⟩
  have hFrV:Disjoint (frontier W) V:=by
    rw[hFr]
    apply disjoint_left.2
    rintro _ ⟨z,hz,rfl⟩ hz'
    change Q z^d+c∈U at hz'
    rw[hQ _ (sphere_subset_closedBall hz)] at hz'
    have hB:G z∈frontier U:=hGs ▸ mem_image_of_mem _ hz
    rw[hU.isOpen.frontier_eq] at hB
    exact hB.2 hz'
  have hCov:V⊆W∪(closure W)ᶜ:=by
    intro z hz
    by_cases h:z∈W
    · exact Or.inl h
    · right
      intro hCl
      have hFront:z∈frontier W:=hJ.isOpen.frontier_eq.symm ▸ ⟨hCl,h⟩
      exact disjoint_left.1 hFrV hFront hz
  have hSep:(connectedComponentIn V x)∩(W∩(closure W)ᶜ)=∅:=by
    ext z;simp only[mem_inter_iff,mem_compl_iff,mem_empty_iff_false,iff_false]
    rintro ⟨_,hz,hn⟩
    exact hn (subset_closure hz)
  have hCC:connectedComponentIn V x⊆W:=by
    have he:=isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_connectedComponentIn (F:=V) (x:=x))
      W (closure W)ᶜ hJ.isOpen isClosed_closure.isOpen_compl
      ((connectedComponentIn_subset V x).trans hCov) hSep
    rcases he with h|h
    · exact h
    · exact False.elim ((h (mem_connectedComponentIn (hWV hxW))) (subset_closure hxW))
  have hCW:W⊆connectedComponentIn V x:=hJ.isConnected.isPreconnected.subset_connectedComponentIn hxW hWV
  exact (hCC.antisymm hCW).symm ▸ hJ

theorem actual_power_inverse_jordan_component {d:ℕ}(hd:0<d){c:ℂ}{U:Set ℂ}
    (hU:TauCeti.IsJordanDomain U)(hc:c∉frontier U)(x:ℂ)(hx:x^d+c∈U):
    TauCeti.IsJordanDomain (connectedComponentIn ((fun z:ℂ=>z^d+c)⁻¹'U) x):=by
  by_cases h:c∈U
  · have hJ:=actual_power_inverse_jordan_ramified hd hU h
    exact (hJ.isConnected.isPreconnected.subset_connectedComponentIn hx subset_rfl).antisymm
      (connectedComponentIn_subset _ _) ▸ hJ
  · have hCl:c∉closure U:=fun he=>hc (hU.isOpen.frontier_eq.symm ▸ ⟨he,h⟩)
    exact actual_power_inverse_jordan_unramified hd hU hCl x hx
end GeneralMultibrot.ActualPrimitivePowerInverseJordan
