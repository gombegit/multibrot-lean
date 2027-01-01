/-
Private GeneralMultibrot research development.
Actual negative child-side and high-imaginary parent-side in the
marked reciprocal logarithm chart. The latter is stronger than
an exterior strip inequality and is needed for the terminal
segment of the sibling-ray crosscut.
-/
module
public import GeneralMultibrot.UnboundedParentChildStrip

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedParentSide
open UnboundedParameterChart UnboundedParentChildStrip UnboundedParentLocalInverse
set_option maxHeartbeats 1400000

/-- Actual side tests from the already constructed parent logarithm.
No information about the target little copy is needed. -/
theorem uniform_marked_parameter_sides_from_log {d : ℕ} (hd : 2≤d)
    {η C s : ℝ} (hη : 0<η) (hC : 0<C) (hs : 0<s) :
    ∃ r B : ℝ,0<r ∧ 0<B ∧
      ∀ (p k : ℕ) (cPar cChild : ℂ)
      (APar : HyperbolicMultiplierChart d p cPar) (AChild : HyperbolicMultiplierChart d (p*k) cChild)
      (Ψ P I Z : ℂ→ℂ),
      EqOn Ψ APar.ψ (ball 0 1) →
      EqOn (fun w : ℂ=>P (w^(d-1))) AChild.ψ (ball 1 s∩ball 0 1) →
      AnalyticOnNhd ℂ Z (ball (1:ℂ) η) →
      Z 1=0 → deriv Z 1= -1 →
      (∀ μ∈ball (1:ℂ) η,
        Ψ (I (P μ))=P μ ∧
        ‖Z μ‖≤C*‖μ-1‖ ∧
        (Z μ).re=((d-1:ℕ):ℝ)*(k:ℝ)^2*Real.log ‖I (P μ)‖) →
      (∀ w∈ball (0:ℂ) r,w.re<0→
        P (Complex.exp w)∈connectedComponentIn (hyperbolicLocus d) cChild) ∧
      (∀ w∈ball (0:ℂ) r,w≠0→B<(T w).im→
        P (Complex.exp w)∈connectedComponentIn (hyperbolicLocus d) cPar) := by
  let E := fun w : ℂ=>Complex.exp (w/((d-1:ℕ):ℂ))
  have hE0 : E 0=1 := by simp [E]
  have hE : Continuous E := by unfold E;fun_prop
  have hExp0 : Complex.exp 0=1 := Complex.exp_zero
  have hNear : ∀ᶠ w in 𝓝 (0:ℂ),Complex.exp w∈ball (1:ℂ) η ∧ E w∈ball (1:ℂ) s :=
    (Complex.continuous_exp.continuousAt.eventually (hExp0.symm ▸ ball_mem_nhds 1 hη)).and
      (hE.continuousAt.eventually (hE0.symm ▸ ball_mem_nhds 1 hs))
  obtain ⟨r,hr,hnear⟩ := Metric.eventually_nhds_iff_ball.1 hNear
  let B := 2*Real.pi*((C*η+r)/r^2)
  have hB : 0<B := by dsimp [B];positivity
  have hD : ((d-1:ℕ):ℂ)≠0 := Nat.cast_ne_zero.2 (by omega)
  have hDR : 0<((d-1:ℕ):ℝ) := Nat.cast_pos.2 (by omega)
  refine ⟨r,B,hr,hB,?_⟩
  intro p k cPar cChild APar AChild Ψ P I Z hΨEq hPEq hZ hZ0 hZd hZB
  constructor
  · intro w hw hn
    have hEn : ‖E w‖<1 := by
      unfold E
      rw [exponential_root_norm hd]
      exact Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos hn hDR)
    have hEw : E w∈ball (0:ℂ) 1 := mem_ball_zero_iff.2 hEn
    have he := hPEq ⟨(hnear w hw).2,hEw⟩
    have hpow : (E w)^(d-1)=Complex.exp w := by
      unfold E
      rw [← Complex.exp_nat_mul]
      congr 1
      exact mul_div_cancel₀ _ hD
    change P ((E w)^(d-1))=AChild.ψ (E w) at he
    rw [hpow] at he
    exact he ▸ AChild.ψ_maps hEw
  · intro w hw hw0 hT
    let W := Z ∘ Complex.exp
    have hWa : AnalyticOnNhd ℂ W (ball (0:ℂ) r) := fun v hv=>
      (hZ (Complex.exp v) (hnear v hv).1).comp analyticAt_id.cexp
    have hW0 : W 0=0 := by dsimp [W];rw [Complex.exp_zero,hZ0]
    have hWder : deriv W 0= -1 := by
      have hz : HasDerivAt Z (deriv Z 1) (Complex.exp 0) := by
        rw [Complex.exp_zero];exact (hZ 1 (mem_ball_self hη)).differentiableAt.hasDerivAt
      have hh := (hz.comp 0 (Complex.hasDerivAt_exp 0)).deriv
      simpa [W,hZd] using hh
    have hWbound : ∀ v∈ball (0:ℂ) r,‖W v‖≤C*η := fun v hv=>
      ((hZB (Complex.exp v) (hnear v hv).1).2.1).trans
        (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 (hnear v hv).1).le hC.le)
    have hrem := holomorphic_quadratic_remainder hr hWa.differentiableOn hW0 hWder hWbound hw
    have hWre : (W w).re+w.re≤((C*η+r)/r^2)*‖w‖^2 := by
      have hh := Complex.abs_re_le_norm (W w+w)
      rw [Complex.add_re] at hh
      exact (le_abs_self _).trans (hh.trans hrem)
    rw [T_im hw0] at hT
    have hden : 0<‖w‖^2 := pow_pos (norm_pos_iff.2 hw0) _
    have hT' := (lt_div_iff₀ hden).1 hT
    dsimp [B] at hT'
    have hwRe : ((C*η+r)/r^2)*‖w‖^2<w.re := by
      apply lt_of_mul_lt_mul_left (a:=2*Real.pi)
      · nlinarith only [hT']
      · positivity
    have hNegative : (Z (Complex.exp w)).re<0 := by change (W w).re<0;linarith
    have h := hZB (Complex.exp w) (hnear w hw).1
    have hI : I (P (Complex.exp w))∈ball (0:ℂ) 1 := by
      apply mem_ball_zero_iff.2
      by_contra! hn
      rw [h.2.2] at hNegative
      exact (not_lt_of_ge (mul_nonneg (mul_nonneg hDR.le (sq_nonneg _)) (Real.log_nonneg hn))) hNegative
    have he := hΨEq hI
    rw [h.1] at he
    exact he ▸ APar.ψ_maps hI


open UnboundedGlobalCollar in
/-- Both actual component sides at each genuine satellite root,
uniform in all periods/rotations. The analytic chart data are
exposed for use by the rectangle crossing construction. -/
theorem actual_uniform_satellite_parameter_sides {d : ℕ} (hd : 2≤d)
    (hAnn : UniformAnnularNoncriticality d) :
    ∃ r B R t M : ℝ,0<r ∧ 0<B ∧ 0<R ∧ 0<t ∧ 0<M ∧
      ∀ p k : ℕ,2≤k →∀ cPar cChild : ℂ,
      cPar∈attractingPeriodLocus d p→cChild∈attractingPeriodLocus d (p*k) →
      ∀ (APar : HyperbolicMultiplierChart d p cPar) (AChild : HyperbolicMultiplierChart d (p*k) cChild),
      ∀ (FPar FChild : ℂ→ℂ),
      ContinuousOn FPar (closedBall (0:ℂ) 1) → EqOn FPar APar.ψ (ball 0 1) →
      ContinuousOn FChild (closedBall (0:ℂ) 1) → EqOn FChild AChild.ψ (ball 0 1) →
      ∀ ζ : ℂ,‖ζ‖=1→IsPrimitiveRoot (ζ^(d-1)) k→FChild 1=FPar ζ→
      ∃ P : ℂ→ℂ,AnalyticOnNhd ℂ P (ball 1 R) ∧ P 1=FChild 1 ∧
        EqOn (fun w : ℂ=>P (w^(d-1))) AChild.ψ
          (ball 1 (min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1))))∩ball 0 1) ∧
        InjOn P (closedBall 1 t) ∧
        (∀ w∈closedBall (1:ℂ) t,‖deriv P w‖≤M*‖deriv AChild.ψ 0‖) ∧
        (∀ w∈ball (0:ℂ) r,w.re<0→P (Complex.exp w)∈connectedComponentIn (hyperbolicLocus d) cChild) ∧
        (∀ w∈ball (0:ℂ) r,w≠0→B<(T w).im→P (Complex.exp w)∈connectedComponentIn (hyperbolicLocus d) cPar) := by
  have hm : 0<d-1 := by omega
  obtain ⟨ε,D,hε,hD,hGlobal⟩ := actual_uniform_global_component_collar_regular
    UnboundedPunctureCharts.actual_cuspUniformization UnboundedPuncturedHalfplaneArea.actual_GaussBonnet hd hAnn
  let N := max 1 (4*D/ε)
  obtain ⟨δ,l0,hδ,hl0,hInv⟩ := uniform_attachment_local_inverse hm hε (le_max_left 1 (4*D/ε))
  obtain ⟨R,l,M,t,hR,hl,hM,ht,htR,hRoot⟩ := UnboundedRootUnconditional.actual_uniform_satellite_root_chart hd
  let s := min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1)))
  have hs : 0<s := by dsimp [s];have h : 0<((d-1:ℕ):ℝ) := Nat.cast_pos.2 hm;positivity
  obtain ⟨η,C,hη,hC,hηt,hTransfer⟩ := uniform_parent_log_transfer hm hδ hl hM ht
  obtain ⟨r,B,hr,hB,hSides⟩ := uniform_marked_parameter_sides_from_log hd hη hC hs
  refine ⟨r,B,R,t,M,hr,hB,hR,ht,hM,?_⟩
  intro p k hk cPar cChild hcPar hcChild APar AChild FPar FChild hFPar hEqPar hFChild hEqChild ζ hζ hξ hAttach
  have hξ1 : ζ^(d-1)≠1 := by
    intro he
    have hv := hξ.dvd_of_pow_eq_one 1 (by rw [he,one_pow])
    exact (by omega : ¬ k≤1) (Nat.le_of_dvd one_pos hv)
  obtain ⟨z,hz,hmz,_⟩ := boundary_tracked_nonparabolic_point hd hcPar APar hFPar hEqPar hζ hξ1
  have hμ : IsPrimitiveRoot (cycleMultiplier d (FPar ζ) z p) k := hmz.symm ▸ hξ
  obtain ⟨Ψ,hΨ,hΨEq,hΨB,hΨDer,hΨDiam,hΨZero⟩ := hGlobal p cPar hcPar APar
  have hΨζ : ζ∈ball (0:ℂ) (1+ε) := mem_ball_zero_iff.2 (hζ.trans_lt (by linarith))
  have hΨA := hΨ ζ hΨζ
  have hΨD0eq : deriv Ψ 0=deriv APar.ψ 0 := by
    have he : Ψ=ᶠ[𝓝 (0:ℂ)] APar.ψ := (isOpen_ball.eventually_mem (mem_ball_self one_pos)).mono hΨEq
    exact he.deriv_eq
  have hΨD0 : deriv Ψ 0≠0 := by rw [hΨD0eq];exact APar.ψ_deriv_ne 0 (mem_ball_self one_pos)
  have hDb : ∀ w∈closedBall (0:ℂ) (1+ε/2),‖deriv Ψ w‖≤N*‖deriv Ψ 0‖ := by
    intro w hw
    rw [hΨD0eq]
    exact (hΨDer w (mem_closedBall_zero_iff.1 hw)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  obtain ⟨hLow,I,hI,hI0,hIback,hIleft⟩ :=
    hInv Ψ hΨ hΨD0 hDb hΨZero k hk ζ hζ hξ
  have hΨdn : deriv Ψ ζ≠0 := fun h=>
    hξ1 (hΨZero ζ hΨζ h).1
  obtain ⟨P,hP,hP0,hPEq,hPMarks,hPDer,hPSec,hPInj⟩ := hRoot p k hk (FPar ζ) z hz hμ
    cChild hcChild AChild FChild hFChild hEqChild hAttach
  have hP1A := hP 1 (mem_ball_self hR)
  obtain ⟨hΨ0,hPRoot,hSat⟩ := actual_satellite_chart_deriv_relation hd hk hcPar hcChild APar AChild
    hFPar hEqPar hFChild hEqChild hζ hξ hAttach hΨA hε hs
    (hΨEq.mono inter_subset_right) hP1A hPEq
  let S := ‖deriv AChild.ψ 0‖
  have hS : 0<S := norm_pos_iff.2 (AChild.ψ_deriv_ne 0 (mem_ball_self one_pos))
  have hP_t : AnalyticOnNhd ℂ P (ball (1:ℂ) t) := hP.mono (ball_subset_ball (by linarith))
  have hLip : ∀ μ∈closedBall (1:ℂ) t,‖P μ-P 1‖≤M*S*‖μ-1‖ := fun μ hμ=>
    (hPSec μ hμ 1 (mem_closedBall_self ht.le)).2
  have hL : l*S≤‖deriv P 1‖ := (hPDer 1 (by simp;positivity)).1
  obtain ⟨Z,hZ,hZ0,hZd,hZB⟩ := hTransfer k hk ζ hζ Ψ P I S hS hΨA hΨdn
    (hP0.trans hΨ0.symm) hP_t hLip hL hSat hI hI0
    (fun a ha=>⟨(hIback a ha).1,(hIback a ha).2.2⟩) hIleft
  refine ⟨P,hP,hPRoot,hPEq,hPInj,?_,?_⟩
  · intro w hw
    exact (hPDer w ((mem_closedBall_iff_norm.1 hw).trans htR)).2
  · exact hSides p k cPar cChild APar AChild Ψ P I Z hΨEq hPEq hZ hZ0 hZd
      (fun μ hμ=>⟨(hZB μ hμ).1,(hZB μ hμ).2.2⟩)

end GeneralMultibrot.UnboundedParentSide
