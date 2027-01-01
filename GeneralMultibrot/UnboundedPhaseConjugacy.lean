/-
Private GeneralMultibrot research development.
Limit conjugacy from the actual Blaschke return and holomorphic moving
source charts. The compact convergence of source charts and directed
return maps is an explicit analytic input from their geometry.
-/
module

public import GeneralMultibrot.UnboundedPhaseChart
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

noncomputable section

namespace GeneralMultibrot.UnboundedPhaseConjugacy

open Filter Topology
open GeneralMultibrot.UnboundedPhaseChart

/-- Convergence of genuinely moving normalized chart differences. No
bound on a finite difference is assumed; it is obtained using holomorphic
locally uniform derivative convergence and a straight-segment estimate. -/
theorem moving_normalized_chart_difference {ι : Type*} {p : Filter ι} [p.NeBot]
    {Φj : ι→ℂ→ℂ} {Φ : ℂ→ℂ} {z L : ℂ} {w a : ι→ℂ}
    (hz : z∈unitDisk) (hΦj : ∀ᶠ j in p, DifferentiableOn ℂ (Φj j) unitDisk)
    (hΦconv : TendstoLocallyUniformlyOn Φj Φ p unitDisk)
    (hw : Tendsto w p (𝓝 z)) (ha : ∀ᶠ j in p, a j≠0)
    (hL : Tendsto (fun j => (w j-z)/a j) p (𝓝 L)) :
    Tendsto (fun j => (Φj j (w j)-Φj j z)/a j) p (𝓝 (deriv Φ z*L)) := by
  have hU : IsOpen unitDisk := Metric.isOpen_ball
  have hΦ : DifferentiableOn ℂ Φ unitDisk := hΦconv.differentiableOn hΦj hU
  have hder := hΦconv.deriv hΦj hU
  have hzN : ‖z‖<1 := by simpa [unitDisk,Metric.mem_ball,dist_zero_right] using hz
  let c := deriv Φ z
  let M := ‖L‖+1
  have hM : 0<M := by unfold M; positivity
  have hB : ∀ᶠ j in p, ‖(w j-z)/a j‖<M := hL.norm.eventually_lt tendsto_const_nhds (by unfold M; linarith)
  have hres : Tendsto (fun j => (Φj j (w j)-Φj j z)/a j-c*((w j-z)/a j)) p (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    let η := ε/(4*M)
    have hη : 0<η := by unfold η; positivity
    have hc := ((hΦ.analyticOnNhd hU).deriv z hz).continuousAt
    obtain ⟨δ,hδ,Hδ⟩ := Metric.continuousAt_iff.mp hc η hη
    let r := min (δ/2) ((1-‖z‖)/2)
    have hr : 0<r := by unfold r; positivity
    have hrδ : r<δ := by unfold r; linarith [min_le_left (δ/2) ((1-‖z‖)/2)]
    have hrU : r≤(1-‖z‖)/2 := min_le_right _ _
    let K := Metric.closedBall z r
    have hK : IsCompact K := isCompact_closedBall _ _
    have hzK : z∈K := Metric.mem_closedBall_self hr.le
    have hKU : K⊆unitDisk := by
      intro y hy
      have hdist : ‖y-z‖≤r := by simpa [K,Metric.mem_closedBall,dist_eq_norm] using hy
      have hN : ‖y‖≤‖y-z‖+‖z‖ := by simpa using norm_add_le (y-z) z
      exact Metric.mem_ball.2 (by rw [dist_zero_right]; linarith)
    have hderK := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hder K hKU hK
    have hderε := Metric.tendstoUniformlyOn_iff.1 hderK η hη
    have hwK : ∀ᶠ j in p, w j∈K := by
      have hdist := Metric.tendsto_nhds.1 hw r hr
      filter_upwards [hdist] with j hj
      exact Metric.mem_closedBall.2 hj.le
    filter_upwards [ha,hΦj,hderε,hwK,hB] with j hja hjΦ hjD hjw hjB
    let G := fun x : ℂ => Φj j x-c*x
    have hGdiff : ∀ x∈K, DifferentiableAt ℂ G x := by
      intro x hx
      have h1 := hjΦ.differentiableAt (hU.mem_nhds (hKU hx))
      have h2 : DifferentiableAt ℂ (fun x : ℂ => c*x) x := by fun_prop
      exact h1.sub h2
    have hGder : ∀ x∈K, ‖deriv G x‖≤2*η := by
      intro x hx
      have hxa := hjΦ.differentiableAt (hU.mem_nhds (hKU hx))
      have h1 := hxa.hasDerivAt
      have h2 : HasDerivAt (fun x : ℂ => c*x) c x := by
        convert (hasDerivAt_id x).const_mul c using 1
        · rfl
        · simp
      have heq : deriv G x=deriv (Φj j) x-c := (h1.sub h2).deriv
      have hdx : dist x z≤r := Metric.mem_closedBall.1 hx
      have hΦD : ‖deriv Φ x-c‖<η := by
        have hh := Hδ (lt_of_le_of_lt hdx hrδ)
        simpa [c,dist_eq_norm] using hh
      have hΦjD : ‖deriv (Φj j) x-deriv Φ x‖<η := by
        have hh := hjD x hx
        rw [dist_comm,dist_eq_norm] at hh
        exact hh
      rw [heq]
      exact le_trans (norm_sub_le_norm_sub_add_norm_sub _ (deriv Φ x) _) (by linarith)
    have hmean := Convex.norm_image_sub_le_of_norm_deriv_le hGdiff hGder
      (convex_closedBall z r) hzK hjw
    have hmean' : ‖Φj j (w j)-Φj j z-c*(w j-z)‖≤2*η*‖w j-z‖ := by
      have heq : G (w j)-G z=Φj j (w j)-Φj j z-c*(w j-z) := by unfold G; ring
      rw [heq] at hmean
      exact hmean
    have heq : (Φj j (w j)-Φj j z)/a j-c*((w j-z)/a j)=
        (Φj j (w j)-Φj j z-c*(w j-z))/a j := by ring
    rw [dist_zero_right,heq,norm_div]
    have hapos : 0<‖a j‖ := norm_pos_iff.2 hja
    have hh : ‖Φj j (w j)-Φj j z-c*(w j-z)‖/‖a j‖≤2*η*(‖w j-z‖/‖a j‖) := by
      apply (div_le_iff₀ hapos).2
      have he : 2*η*(‖w j-z‖/‖a j‖)*‖a j‖=2*η*‖w j-z‖ := by field_simp
      rw [he]
      exact hmean'
    rw [norm_div] at hjB
    have hbudget : 2*η*M=ε/2 := by unfold η; field_simp; ring
    exact lt_of_le_of_lt hh (by nlinarith [mul_lt_mul_of_pos_left hjB (show 0<2*η by positivity),hbudget])
  have hprod : Tendsto (fun j => c*((w j-z)/a j)) p (𝓝 (c*L)) := tendsto_const_nhds.mul hL
  have H := hres.add hprod
  have H' : Tendsto (fun j => (Φj j (w j)-Φj j z)/a j) p (𝓝 (c*L)) := by
    simp only [zero_add] at H
    exact H.congr (fun j => sub_add_cancel _ _)
  exact H'

def returnStepScale (d : ℕ) (t : ℝ) : ℂ := ((deriv (UnboundedReturnModel.returnMap d t) 0-1 : ℝ):ℂ)

theorem actual_returnScale_tendsto_zero {ι : Type*} {p : Filter ι} {d : ℕ} (hd : 0<d)
    (t : ι→ℝ) (ht : ∀ᶠ j in p, 0≤t j ∧ t j<1)
    (hscale : Tendsto (fun j => (UnboundedReturnModel.sigma (t j))^2) p (𝓝 0)) :
    Tendsto (fun j => returnStepScale d (t j)) p (𝓝 0) := by
  have hΛ := (UnboundedReturnModel.neutralLambda_hasDerivAt_zero hd).continuousAt.tendsto.comp hscale
  rw [UnboundedReturnModel.neutralLambda_zero hd] at hΛ
  have hC := Complex.continuous_ofReal.continuousAt.tendsto.comp hΛ
  have hN := hC.neg
  simp only [Complex.ofReal_zero,neg_zero] at hN
  apply hN.congr'
  filter_upwards [ht] with j hj
  have he := UnboundedReturnModel.returnMap_multiplier_sigma hd hj.1 hj.2
  change -(UnboundedReturnModel.neutralLambda d ((UnboundedReturnModel.sigma (t j))^2):ℂ)=returnStepScale d (t j)
  unfold returnStepScale
  rw [← Complex.ofReal_neg,← he]
  congr 1
  ring

theorem actual_returnScale_eventually_ne {ι : Type*} {p : Filter ι} {d : ℕ} (hd : 2≤d)
    (t : ι→ℝ) (ht : ∀ᶠ j in p, 0≤t j ∧ t j<1)
    (hscale : Tendsto (fun j => (UnboundedReturnModel.sigma (t j))^2) p (𝓝 0)) :
    ∀ᶠ j in p, returnStepScale d (t j)≠0 := by
  obtain ⟨δ,hδ,H⟩ := UnboundedReturnModel.criticalQ_one_neutral_time hd 1 (by norm_num)
  have hsmall := hscale.eventually_lt tendsto_const_nhds hδ
  filter_upwards [ht,hsmall] with j hj hjδ
  have he := (H (t j) hj.1 hj.2 hjδ).1
  unfold returnStepScale
  exact Complex.ofReal_ne_zero.2 (by linarith)

theorem actual_return_field_tendsto {ι : Type*} {p : Filter ι} {d : ℕ} (hd : 2≤d)
    (t : ι→ℝ) (ht : ∀ᶠ j in p, 0≤t j ∧ t j<1)
    (hscale : Tendsto (fun j => (UnboundedReturnModel.sigma (t j))^2) p (𝓝 0))
    {z : ℂ} (hz : z∈unitDisk) :
    Tendsto (fun j => (UnboundedComplexTransfer.complexReturn d (t j:ℂ) z-z)/returnStepScale d (t j)) p (𝓝 (diskField z)) := by
  have hzN : ‖z‖<1 := by simpa [unitDisk,Metric.mem_ball,dist_zero_right] using hz
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ,hδ,H⟩ := UnboundedComplexTransfer.complexReturn_physical_uniform_limit hd (norm_nonneg z) hzN hε
  have hsmall := hscale.eventually_lt tendsto_const_nhds hδ
  filter_upwards [ht,hsmall] with j hj hjδ
  simpa [dist_eq_norm,returnStepScale,diskField] using H (t j) hj.1 hj.2 hjδ z (le_refl ‖z‖)

@[fun_prop] theorem directedField_continuous : Continuous directedField := by
  unfold directedField
  fun_prop

/-- The source limiting conjugacy equation follows from actual
degree-d Blaschke returns and compact directed-field convergence.
Neither the limiting equation nor a normalized disk slope is a
hypothesis. Source-chart compact convergence and the directed-map
normal-field theorem remain the explicit geometric inputs. -/
theorem actual_source_limit_conjugacy {ι : Type*} {p : Filter ι} [p.NeBot]
    {d : ℕ} (hd : 2≤d) (t : ι→ℝ)
    (ht : ∀ᶠ j in p, 0≤t j ∧ t j<1)
    (hscale : Tendsto (fun j => (UnboundedReturnModel.sigma (t j))^2) p (𝓝 0))
    (Φj Rj : ι→ℂ→ℂ) (Φ : ℂ→ℂ)
    (hΦj : ∀ᶠ j in p, DifferentiableOn ℂ (Φj j) unitDisk)
    (hΦconv : TendstoLocallyUniformlyOn Φj Φ p unitDisk)
    (hRfield : TendstoLocallyUniformlyOn
      (fun j x => (Rj j x-x)/returnStepScale d (t j)) directedField p Set.univ)
    (hconj : ∀ᶠ j in p, ∀ z∈unitDisk, UnboundedComplexTransfer.complexReturn d (t j:ℂ) z∈unitDisk →
      Rj j (Φj j z)=Φj j (UnboundedComplexTransfer.complexReturn d (t j:ℂ) z)) :
    AnalyticOnNhd ℂ Φ unitDisk ∧ ∀ z∈unitDisk, deriv Φ z*diskField z=directedField (Φ z) := by
  have hU : IsOpen unitDisk := Metric.isOpen_ball
  have hΦ : DifferentiableOn ℂ Φ unitDisk := hΦconv.differentiableOn hΦj hU
  refine ⟨hΦ.analyticOnNhd hU,?_⟩
  intro z hz
  let a := fun j => returnStepScale d (t j)
  let w := fun j => UnboundedComplexTransfer.complexReturn d (t j:ℂ) z
  have ha0 : Tendsto a p (𝓝 0) := actual_returnScale_tendsto_zero (by omega) t ht hscale
  have hane : ∀ᶠ j in p, a j≠0 := actual_returnScale_eventually_ne hd t ht hscale
  have hB : Tendsto (fun j => (w j-z)/a j) p (𝓝 (diskField z)) := actual_return_field_tendsto hd t ht hscale hz
  have hw : Tendsto w p (𝓝 z) := by
    have H := (hB.mul ha0).add (tendsto_const_nhds : Tendsto (fun _ : ι => z) p (𝓝 z))
    simp only [mul_zero,zero_add] at H
    apply H.congr'
    filter_upwards [hane] with j hj
    rw [div_mul_cancel₀ _ hj,sub_add_cancel]
  have hleft := moving_normalized_chart_difference hz hΦj hΦconv hw hane hB
  have hΦz := hΦconv.tendsto_at hz
  let K := Metric.closedBall (Φ z) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hK' : K⊆(Set.univ:Set ℂ) := Set.subset_univ _
  have hRu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).1 hRfield K hK' hK
  have hKevent : ∀ᶠ j in p, Φj j z∈K := by
    have he := Metric.tendsto_nhds.1 hΦz 1 one_pos
    filter_upwards [he] with j hj
    exact Metric.mem_closedBall.2 hj.le
  have hright : Tendsto (fun j => (Rj j (Φj j z)-Φj j z)/a j) p (𝓝 (directedField (Φ z))) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have h1 := Metric.tendstoUniformlyOn_iff.1 hRu (ε/2) (by positivity)
    have h2 := Metric.tendsto_nhds.1 (directedField_continuous.continuousAt.tendsto.comp hΦz) (ε/2) (by positivity)
    filter_upwards [h1,h2,hKevent] with j hj1 hj2 hjK
    have he := hj1 (Φj j z) hjK
    rw [dist_comm,dist_eq_norm] at he
    rw [dist_eq_norm] at hj2 ⊢
    change ‖(Rj j (Φj j z)-Φj j z)/a j-directedField (Φj j z)‖<ε/2 at he
    change ‖directedField (Φj j z)-directedField (Φ z)‖<ε/2 at hj2
    exact lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (directedField (Φj j z)) _)
      (by change ‖(Rj j (Φj j z)-Φj j z)/a j-directedField (Φj j z)‖+‖directedField (Φj j z)-directedField (Φ z)‖<ε; linarith)
  have hwU : ∀ᶠ j in p, w j∈unitDisk := hw.eventually (hU.mem_nhds hz)
  have heq : (fun j => (Φj j (w j)-Φj j z)/a j) =ᶠ[p] (fun j => (Rj j (Φj j z)-Φj j z)/a j) := by
    filter_upwards [hconj,hwU] with j hj hwj
    rw [hj z hz hwj]
  exact tendsto_nhds_unique (hleft.congr' heq) hright

theorem actual_source_limit_readout {ι : Type*} {p : Filter ι} [p.NeBot]
    {d : ℕ} (hd : 2≤d) (t : ι→ℝ)
    (ht : ∀ᶠ j in p, 0≤t j ∧ t j<1)
    (hscale : Tendsto (fun j => (UnboundedReturnModel.sigma (t j))^2) p (𝓝 0))
    (Φj Rj : ι→ℂ→ℂ) (Φ : ℂ→ℂ)
    (hΦj : ∀ᶠ j in p, DifferentiableOn ℂ (Φj j) unitDisk)
    (hΦconv : TendstoLocallyUniformlyOn Φj Φ p unitDisk)
    (hΦ0 : deriv Φ 0≠0)
    (hRfield : TendstoLocallyUniformlyOn
      (fun j x => (Rj j x-x)/returnStepScale d (t j)) directedField p Set.univ)
    (hconj : ∀ᶠ j in p, ∀ z∈unitDisk, UnboundedComplexTransfer.complexReturn d (t j:ℂ) z∈unitDisk →
      Rj j (Φj j z)=Φj j (UnboundedComplexTransfer.complexReturn d (t j:ℂ) z)) :
    ∃ C : ℝ, 0<C ∧ C≤1 ∧ ∀ z∈unitDisk, phaseReadout (Φ z)=(C:ℂ)*diskReadout z := by
  obtain ⟨hΦ,hEq⟩ := actual_source_limit_conjugacy hd t ht hscale Φj Rj Φ hΦj hΦconv hRfield hconj
  exact source_phase_constant_real_unit hΦ hEq hΦ0

end GeneralMultibrot.UnboundedPhaseConjugacy
