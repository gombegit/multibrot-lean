/- Exact center equipotential conformal-radius recurrence, using true
positive Green sublevels and the actual d-power internal return.
The decay factor is d, independent of the period. -/
module
public import GeneralMultibrot.UnboundedEquipotentialRiemann
public import GeneralMultibrot.UnboundedRadiusDelaySchwarz
public import GeneralMultibrot.CenterInternalFixedMarks
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.UnboundedRadiusDelaySchwarz
open GeneralMultibrot.UnboundedEquipotentialRiemann GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.CenterPhaseJordan GeneralMultibrot.CenterInternalFixedMarks
open GeneralMultibrot.CenterContactDynamics
namespace GeneralMultibrot.UnboundedActualRadiusDelayStep
set_option maxHeartbeats 2300000

lemma DiskCoordinates.inverse_derivative_norm {U:Set ℂ} {z:ℂ} (hU:IsOpen U) (hz:z∈U)
    (A:DiskCoordinates U z):‖deriv A.ψ z‖=1/‖deriv A.φ 0‖:=by
  have hφ:HasDerivAt A.φ (deriv A.φ 0) 0:=(A.φd.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have hψ:HasDerivAt A.ψ (deriv A.ψ z) (A.φ 0):=A.φ0.symm ▸ (A.ψd.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hh:=hψ.comp 0 hφ
  have he:(fun w=>A.ψ (A.φ w))=ᶠ[𝓝 (0:ℂ)] id:=(isOpen_ball.eventually_mem (mem_ball_self one_pos)).mono A.right
  have hprod:deriv A.ψ z * deriv A.φ 0=1:=hh.unique ((hasDerivAt_id _).congr_of_eventuallyEq he)
  have hn:=congrArg norm hprod
  rw [norm_mul,norm_one] at hn
  have hne:‖deriv A.φ 0‖≠0:=fun he=>by rw [he,mul_zero] at hn;norm_num at hn
  exact (eq_div_iff hne).2 hn

/-- Actual full p-return gives the exact decay of the logarithmic
radius excess between Green levels t and t/d^p. -/
theorem actual_center_radius_delay_step {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c) {j:ℕ} (hj:j<p) {t:ℝ} (ht:0<t)
    (A₀:DiskCoordinates {z:ℂ|greenPotential d c z<t} (orbitPoint d c 0 j))
    (A₁:DiskCoordinates {z:ℂ|greenPotential d c z<t/(d:ℝ)^p} (orbitPoint d c 0 j)):
    let r:=‖deriv (G.H j) 0‖
    let r₀:=‖deriv A₀.φ 0‖
    let r₁:=‖deriv A₁.φ 0‖
    0<r∧0<r₀∧0<r₁∧0≤Real.log (r₀/r)∧0≤Real.log (r₁/r)∧
      (d:ℝ)*Real.log (r₁/r)≤Real.log (r₀/r):=by
  dsimp only
  let z:=orbitPoint d c 0 j
  let F:=criticalIter d c
  let U₀:={w:ℂ|greenPotential d c w<t}
  let U₁:={w:ℂ|greenPotential d c w<t/(d:ℝ)^p}
  let D:=ball (0:ℂ) 1
  let q:=G.H j
  have hp:0<p:=hc.1
  have hdR:0<(d:ℝ):=by positivity
  have hlevel:0<t/(d:ℝ)^p:=by positivity
  obtain ⟨Q,hQ⟩:=G.chart j hj.le
  have hqD:DifferentiableOn ℂ q D:=by change DifferentiableOn ℂ (G.H j) _;rw [hQ];exact Q.holo
  have hq0:q 0=z:=by change G.H j 0=_;rw [hQ,Q.base];rfl
  have hqI:InjOn q D:=by change InjOn (G.H j) _;rw [hQ];exact Q.bijInner.injOn
  have hqK:∀w∈D,q w∈filledJuliaSet d c:=by
    intro w hw
    change G.H j w∈_
    rw [hQ]
    exact interior_subset ((connectedComponentIn_subset _ _) (Q.bijInner.mapsTo hw))
  have hqG:∀w∈D,greenPotential d c (q w)=0:=fun w hw=>greenPotential_zero_of_mem_filled hd (hqK w hw)
  have hqU₀:MapsTo q D U₀:=fun w hw=>by change greenPotential d c (q w)<t;rw [hqG w hw];exact ht
  have hqU₁:MapsTo q D U₁:=fun w hw=>by change greenPotential d c (q w)<t/(d:ℝ)^p;rw [hqG w hw];exact hlevel
  have hzK:z∈filledJuliaSet d c:=by rw [←hq0];exact hqK 0 (mem_ball_self one_pos)
  have hz0:greenPotential d c z=0:=greenPotential_zero_of_mem_filled hd hzK
  have hzU₀:z∈U₀:=by change greenPotential d c z<t;rw [hz0];exact ht
  have hzU₁:z∈U₁:=by change greenPotential d c z<t/(d:ℝ)^p;rw [hz0];exact hlevel
  have hU₀o:IsOpen U₀:=(actual_green_sublevel_properties hd hc.mem_multibrotSet ht).1
  have hU₁o:IsOpen U₁:=(actual_green_sublevel_properties hd hc.mem_multibrotSet hlevel).1
  have hFU:MapsTo F^[p] U₁ U₀:=by
    intro w hw
    change greenPotential d c ((criticalIter d c)^[p] w)<t
    rw [greenPotential_iterate d hd]
    have hh:greenPotential d c w<t/(d:ℝ)^p:=hw
    rw [lt_div_iff₀ (by positivity)] at hh
    simpa [mul_comm] using hh
  let g₀:=fun w=>A₀.ψ (q w)
  let g₁:=fun w=>A₁.ψ (q w)
  let R:=fun w=>A₀.ψ (F^[p] (A₁.φ w))
  have hg₀:DifferentiableOn ℂ g₀ D:=A₀.ψd.comp hqD hqU₀
  have hg₁:DifferentiableOn ℂ g₁ D:=A₁.ψd.comp hqD hqU₁
  have hg₀M:MapsTo g₀ D D:=fun w hw=>A₀.ψb.mapsTo (hqU₀ hw)
  have hg₁M:MapsTo g₁ D D:=fun w hw=>A₁.ψb.mapsTo (hqU₁ hw)
  have hg₀0:g₀ 0=0:=by dsimp [g₀];rw [hq0];exact A₀.ψ0
  have hg₁0:g₁ 0=0:=by dsimp [g₁];rw [hq0];exact A₁.ψ0
  have hR:DifferentiableOn ℂ R D:=
    A₀.ψd.comp ((differentiable_iterate d c p).differentiableOn.comp A₁.φd (mapsTo_univ _ _))
      (fun w hw=>hFU (A₁.φb.mapsTo hw))
  have hRM:MapsTo R D D:=fun w hw=>A₀.ψb.mapsTo (hFU (A₁.φb.mapsTo hw))
  have hqd:HasDerivAt q (deriv q 0) 0:=(hqD.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have hψ₀:HasDerivAt A₀.ψ (deriv A₀.ψ z) (q 0):=hq0.symm ▸ (A₀.ψd.differentiableAt (hU₀o.mem_nhds hzU₀)).hasDerivAt
  have hψ₁:HasDerivAt A₁.ψ (deriv A₁.ψ z) (q 0):=hq0.symm ▸ (A₁.ψd.differentiableAt (hU₁o.mem_nhds hzU₁)).hasDerivAt
  have hg₀d:HasDerivAt g₀ (deriv A₀.ψ z*deriv q 0) 0:=hψ₀.comp 0 hqd
  have hg₁d:HasDerivAt g₁ (deriv A₁.ψ z*deriv q 0) 0:=hψ₁.comp 0 hqd
  have hqne:deriv q 0≠0:=GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hqD hqI (mem_ball_self one_pos)
  have hψ₁ne:deriv A₁.ψ z≠0:=GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn hU₁o A₁.ψd A₁.ψb.injOn hzU₁
  have hComp:∀ᶠ w in 𝓝 (0:ℂ),R (g₁ w)=g₀ (w^d):=by
    filter_upwards [isOpen_ball.eventually_mem (mem_ball_self (x:=(0:ℂ)) one_pos)] with w hw
    change A₀.ψ (F^[p] (A₁.φ (A₁.ψ (q w))))=A₀.ψ (q (w^d))
    rw [A₁.left _ (hqU₁ hw)]
    exact congrArg A₀.ψ (actual_marked_phase_return hp G j hj w (ball_subset_closedBall hw))
  have hGap:=disk_return_derivatives (by omega:0<d) hg₀d hg₀0 (hg₁.analyticAt (ball_mem_nhds _ one_pos)) hg₁d hg₁0
    (mul_ne_zero hψ₁ne hqne) hR hRM hComp
  rw [norm_mul,norm_mul,DiskCoordinates.inverse_derivative_norm hU₀o hzU₀ A₀,DiskCoordinates.inverse_derivative_norm hU₁o hzU₁ A₁,
    one_div_mul_eq_div,one_div_mul_eq_div] at hGap
  have hr:0<‖deriv q 0‖:=norm_pos_iff.2 hqne
  have hr₀:0<‖deriv A₀.φ 0‖:=norm_pos_iff.2 (GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn isOpen_ball A₀.φd A₀.φb.injOn (mem_ball_self one_pos))
  have hr₁:0<‖deriv A₁.φ 0‖:=norm_pos_iff.2 (GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn isOpen_ball A₁.φd A₁.φb.injOn (mem_ball_self one_pos))
  have hBound₀:‖deriv g₀ 0‖≤1:=by
    have hh:=Complex.norm_deriv_le_div_of_mapsTo_ball (R₂:=1) hg₀ (fun w hw=>by rw [hg₀0];exact ball_subset_closedBall (hg₀M hw)) one_pos
    rwa [div_one] at hh
  have hBound₁:‖deriv g₁ 0‖≤1:=by
    have hh:=Complex.norm_deriv_le_div_of_mapsTo_ball (R₂:=1) hg₁ (fun w hw=>by rw [hg₁0];exact ball_subset_closedBall (hg₁M hw)) one_pos
    rwa [div_one] at hh
  rw [hg₀d.deriv,norm_mul,DiskCoordinates.inverse_derivative_norm hU₀o hzU₀ A₀,one_div_mul_eq_div,div_le_one hr₀] at hBound₀
  rw [hg₁d.deriv,norm_mul,DiskCoordinates.inverse_derivative_norm hU₁o hzU₁ A₁,one_div_mul_eq_div,div_le_one hr₁] at hBound₁
  exact ⟨hr,hr₀,hr₁,Real.log_nonneg ((one_le_div hr).2 hBound₀),Real.log_nonneg ((one_le_div hr).2 hBound₁),
    logarithmic_radius_step (by omega) hr hr₀ hr₁ hGap⟩

end GeneralMultibrot.UnboundedActualRadiusDelayStep
