/-
Private GeneralMultibrot research development.
Uniform true small-disk univalence and nonlinear second derivative
obstruction for the actual forward phase returns.
-/
module
public import GeneralMultibrot.UnboundedLargeIsolationResidues
public import GeneralMultibrot.UnboundedNearNeutralExtraction

@[expose] public section
noncomputable section
open Set Filter Function Topology Metric Complex
namespace GeneralMultibrot.UnboundedLargeIsolationForwardReturn
open GeneralMultibrot.Levin UnboundedLargeIsolationReturn UnboundedLargeIsolationModel
open UnboundedChartDistortion UnboundedNearNeutralExtraction

theorem isoReturn_analytic {d p i : ℕ} {c z : ℂ}
    (hD : isolationSlope d c z i≠0) (w : ℂ) : AnalyticAt ℂ (isoReturn d c z p i) w := by
  have hs : (isoUnit d c z i:ℂ)≠0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hD)
  unfold isoReturn
  exact (((analyticAt_orbitPoint_joint d p (c,orbitPoint d c z (i+1)+(isoUnit d c z i:ℂ)*w)).comp_of_eq
    (analyticAt_const.prod (analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_id))) rfl).fun_sub
    analyticAt_const).fun_div analyticAt_const hs

theorem isoReturn_zero {d p i : ℕ} {c z : ℂ} (hp : PeriodicPointOfPeriod d c z p) :
    isoReturn d c z p i 0=0 := by
  unfold isoReturn
  rw [mul_zero,add_zero,(hp.iterate (i+1)).2,sub_self,zero_div]

theorem isoReturn_deriv_zero {d p i : ℕ} {c z : ℂ}
    (hp : PeriodicPointOfPeriod d c z p) (hD : isolationSlope d c z i≠0) :
    deriv (isoReturn d c z p i) 0=cycleMultiplier d c z p := by
  have hs : (isoUnit d c z i:ℂ)≠0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hD)
  have hh := (((hasDerivAt_orbitPoint d c (orbitPoint d c z (i+1)) p).comp_of_eq 0
    (((hasDerivAt_id 0).const_mul (isoUnit d c z i:ℂ)).const_add (orbitPoint d c z (i+1))) (by simp)).sub_const
      (orbitPoint d c z (i+1))).div_const (isoUnit d c z i:ℂ)
  rw [cycleMultiplier_periodic_shift hp] at hh
  have he : deriv (fun x : ℂ=>(orbitPoint d c (orbitPoint d c z (i+1)+(isoUnit d c z i:ℂ)*x) p-
      orbitPoint d c z (i+1))/(isoUnit d c z i:ℂ)) 0=cycleMultiplier d c z p := by
    simpa only [Function.comp_def,id_eq,mul_one,mul_div_cancel_right₀ _ hs] using hh.deriv
  exact he

/-- Uniform genuine phase-return injectivity on a small normalized
disk, with constants depending only on the true degree. This is
based on the actual return bounded via the degree-d power model;
it is not an abstract assumption of analytic inverse charts. -/
theorem actual_isolation_forward_univalence {d : ℕ} (hd : 2≤d) :
    ∃ δ T₀ B : ℝ,0<δ ∧ 0<T₀ ∧ 0<B ∧
      ∀ (p : ℕ) (c z : ℂ) (hp : ExactPeriodicPoint d c z p),z≠0→
      (1/2:ℝ)≤‖cycleMultiplier d c z p‖→‖cycleMultiplier d c z p‖≤2→
      ∀ T : ℝ,T₀≤T→
      InjOn (fun w : ℂ=>orbitPoint d c w (p-1))
        (ball (orbitPoint d c z 1) (T*‖z‖^d)) →
      ∀ i≤p-1,InjOn (isoReturn d c z p i) (ball (0:ℂ) δ) ∧
        ∀ w∈ball (0:ℂ) δ,‖isoReturn d c z p i w‖≤B := by
  obtain ⟨A,T₁,hA,hT₁,hModel⟩ := actual_isolation_return_model hd (show 0<(1:ℝ) from one_pos)
  let B : ℝ := (2:ℝ)^d+2
  have hB : 0<B := by unfold B;positivity
  let δ : ℝ := min (1/4) (1/(128*B))
  have hδ : 0<δ := by unfold δ;positivity
  let T₀ := max T₁ A
  have hT₀ : 0<T₀ := hT₁.trans_le (le_max_left _ _)
  refine ⟨δ,T₀,B,hδ,hT₀,hB,?_⟩
  intro p c z hp hz hlo hup T hT hInj i hi
  obtain ⟨hD,hApprox⟩ := hModel p c z hp hz hup T ((le_max_left _ _).trans hT) hInj i hi
  have hTp : 0<T := hT₀.trans_le hT
  have hAT : A/T≤1 := (div_le_one hTp).2 ((le_max_right _ _).trans hT)
  let R := isoReturn d c z p i
  have ha : ∀ w,AnalyticAt ℂ R w := isoReturn_analytic hD
  have hμ := isoReturn_deriv_zero (i:=i) hp.periodic hD
  have hBnd : ∀ w∈ball (0:ℂ) 1,‖R w-0‖≤B*1 := by
    intro w hw
    let Q := powerReturnModel d (criticalPhase z) (isoOmega d c z p) (isoPhase d c z i)
    have hβ := criticalPhase_norm hz
    have hθ := isoPhase_norm hD
    have hω : ‖isoOmega d c z p‖≤1 := by
      rw [isoOmega_norm hd hz]
      exact (div_le_one (Nat.cast_pos.2 (by omega))).2 (hup.trans (by exact_mod_cast hd))
    have hw1 := (mem_ball_zero_iff.1 hw).le
    have hIn : ‖criticalPhase z+isoOmega d c z p*(w/isoPhase d c z i)‖≤2 := by
      apply (norm_add_le _ _).trans
      rw [hβ,norm_mul,norm_div,hθ,div_one]
      nlinarith [mul_le_of_le_one_left (norm_nonneg w) hω]
    have hQ : ‖Q w‖≤(2:ℝ)^d+1 := by
      unfold Q powerReturnModel
      rw [norm_mul,hθ,one_mul]
      exact (norm_sub_le _ _).trans (by rw [norm_pow,norm_pow,hβ,one_pow];gcongr)
    have hh := norm_sub_norm_le (R w) (Q w)
    have hA' := hApprox w hw1
    rw [sub_zero,mul_one]
    change ‖R w-Q w‖≤A/T at hA'
    unfold B
    linarith
  have hA1 : AnalyticOnNhd ℂ R (ball (0:ℂ) 1) := fun w _=>ha w
  have hD1 : ∀ w∈ball (0:ℂ) (1/2),‖deriv R w-0‖≤4*B*1 := by
    intro w hw
    rw [sub_zero]
    have hh := analytic_derivative_bound_on_subdisk (by norm_num : (0:ℝ)<1)
      (by norm_num : (0:ℝ)≤1) hB.le hA1 hBnd (w:=w) (by
        rw [sub_zero];exact (mem_ball_zero_iff.1 hw).le)
    simpa using hh
  have hA2 := (hA1.deriv_of_isOpen isOpen_ball).mono (ball_subset_ball (by norm_num : (1/2:ℝ)≤1))
  have hD2 : ∀ w∈closedBall (0:ℂ) (1/4),‖deriv (deriv R) w‖≤32*B := by
    intro w hw
    have hh := analytic_derivative_bound_on_subdisk (by norm_num : (0:ℝ)<1/2)
      (by norm_num : (0:ℝ)≤1) (by positivity : 0≤4*B) hA2 hD1 (w:=w) (by
        rw [sub_zero];have h := mem_closedBall_zero_iff.1 hw;linarith)
    linarith
  have hDiffD : ∀ w∈closedBall (0:ℂ) (1/4),DifferentiableAt ℂ (deriv R) w :=
    fun w hw=>(hA2 w (closedBall_subset_ball (by norm_num) hw)).differentiableAt
  have hClose : ∀ w∈closedBall (0:ℂ) δ,‖deriv R w-cycleMultiplier d c z p‖≤1/4 := by
    intro w hw
    have hδ4 : δ≤1/4 := min_le_left _ _
    have hh := (convex_closedBall (0:ℂ) (1/4)).norm_image_sub_le_of_norm_deriv_le hDiffD hD2
      (mem_closedBall_self (by norm_num)) (closedBall_subset_closedBall hδ4 hw)
    rw [sub_zero,hμ] at hh
    have hδB : δ≤1/(128*B) := min_le_right _ _
    refine hh.trans ?_
    have hN := (mem_closedBall_zero_iff.1 hw).trans hδB
    have hmul := mul_le_mul_of_nonneg_left hN (show 0≤32*B by positivity)
    calc
      _≤32*B*(1/(128*B)) := hmul
      _=_ := by field_simp;norm_num
  let g := fun w : ℂ=>R w-cycleMultiplier d c z p*w
  have hgd : ∀ w,HasDerivAt g (deriv R w-cycleMultiplier d c z p) w := by
    intro w
    have hh := (ha w).differentiableAt.hasDerivAt.sub ((hasDerivAt_id w).const_mul (cycleMultiplier d c z p))
    have he : R-(fun y : ℂ=>cycleMultiplier d c z p*y)=g := rfl
    change HasDerivAt (R-(fun y : ℂ=>cycleMultiplier d c z p*y)) (deriv R w-cycleMultiplier d c z p*1) w at hh
    rw [he,mul_one] at hh
    exact hh
  have hglip : ∀ x∈closedBall (0:ℂ) δ,∀ y∈closedBall (0:ℂ) δ,
      ‖g y-g x‖≤(1/4:ℝ)*‖y-x‖ :=
    by
      intro x hx y hy
      exact (convex_closedBall (0:ℂ) δ).norm_image_sub_le_of_norm_deriv_le
        (fun w _=>(hgd w).differentiableAt) (fun w hw=>by rw [(hgd w).deriv];exact hClose w hw) hx hy
  refine ⟨?_,?_⟩
  · intro x hx y hy he
    change R x=R y at he
    have hh := hglip x (ball_subset_closedBall hx) y (ball_subset_closedBall hy)
    have hμNorm : ‖cycleMultiplier d c z p‖*‖y-x‖≤(1/4:ℝ)*‖y-x‖ := by
      unfold g at hh
      rw [←he,show R x-cycleMultiplier d c z p*y-(R x-cycleMultiplier d c z p*x)=
        -(cycleMultiplier d c z p*(y-x)) by ring,norm_neg,norm_mul] at hh
      exact hh
    have hle := mul_le_mul_of_nonneg_right hlo (norm_nonneg (y-x))
    have hzero : ‖y-x‖=0 := by linarith [norm_nonneg (y-x)]
    exact (sub_eq_zero.1 (norm_eq_zero.1 hzero)).symm
  · intro w hw
    have hh := hBnd w (ball_subset_ball (show δ≤1 from (min_le_left _ _).trans (by norm_num)) hw)
    simpa using hh

/-- Local uniform convergence to the identity forces each genuine
second derivative to tend to zero. This contradicts the actual
large-isolation lower bound without requiring any abstract
normal-family compactness of the power model. -/
theorem idAt_impossible_of_second_lower {ι : Type*} {𝒰 : Ultrafilter ι}
    (K : ι→ℂ→ℂ) (hKa : ∀ n w,AnalyticAt ℂ (K n) w)
    {k : ℝ} (hk : 0<k) (hlow : ∀ᶠ n in 𝒰,k≤‖deriv (deriv (K n)) 0‖)
    (hId : IdAt (𝒰 : Filter ι) K 0) : False := by
  obtain ⟨r,hr,hId⟩ := hId
  let ε := k*r^2/64
  have hε : 0<ε := by unfold ε;positivity
  obtain ⟨n,hBnd,hLow⟩ := ((hId ε hε).and hlow).exists
  let g := fun w : ℂ=>K n w-w
  have hg : AnalyticOnNhd ℂ g (ball (0:ℂ) r) := fun w _=>(hKa n w).fun_sub analyticAt_id
  have hB : ∀ w∈ball (0:ℂ) r,‖g w-0‖≤ε*1 := by
    intro w hw
    rw [sub_zero,mul_one];exact hBnd w hw
  have hd : ∀ w∈ball (0:ℂ) (r/2),‖deriv g w-0‖≤(4*ε/r)*1 := by
    intro w hw
    rw [sub_zero]
    exact analytic_derivative_bound_on_subdisk hr (by norm_num) hε.le hg hB (w:=w) (by
      rw [sub_zero];exact (mem_ball_zero_iff.1 hw).le)
  have hda := (hg.deriv_of_isOpen isOpen_ball).mono (ball_subset_ball (by linarith : r/2≤r))
  have hh := analytic_derivative_bound_on_subdisk (half_pos hr) (show 0≤(1:ℝ) by norm_num)
    (by positivity : 0≤4*ε/r) hda hd (w:=(0:ℂ)) (by rw [sub_self,norm_zero];positivity)
  have hE : deriv g=fun w=>deriv (K n) w-1 := by
    funext w
    exact ((hKa n w).differentiableAt.hasDerivAt.sub (hasDerivAt_id w)).deriv
  have hDzero : deriv (deriv g) 0=deriv (deriv (K n)) 0 := by
    rw [hE]
    exact ((hKa n 0).deriv.differentiableAt.hasDerivAt.sub_const 1).deriv
  rw [hDzero] at hh
  have hhalf : (4*(4*ε/r)/(r/2))*1=k/2 := by unfold ε;field_simp;ring
  rw [hhalf] at hh
  linarith

end GeneralMultibrot.UnboundedLargeIsolationForwardReturn
