/- Genuine actual uniformly univalent inverse multiplier chart on
unit multiplier arcs separated from 1. Annular noncriticality is
explicit; all other geometric inputs are already checked. -/
module
public import GeneralMultibrot.UnboundedOffOneUniformInjectivity
public import GeneralMultibrot.UnboundedGlobalCollar
public import GeneralMultibrot.UnboundedRootUnconditional
public import GeneralMultibrot.UnboundedClampedCopy

@[expose] public section
noncomputable section
open Filter Topology Set Function Metric Complex
namespace GeneralMultibrot.UnboundedOffOneActualChart
open UnboundedMarkedMultiplierCover UnboundedChartDistortion UnboundedFiniteOrbitArea
open UnboundedOffOneUniformInjectivity UnboundedOffOneCollar UnboundedGlobalCollar
set_option maxHeartbeats 1500000

/-- Given the explicit annular noncriticality estimate, actual
unit-multiplier attachment charts separated from one by s have a
common inverse radius t, and uniformly comparable derivative at every
point of that disk relative to the physical parent center scale. -/
theorem actual_uniform_off_one_attachment_chart {d:ℕ} (hd:2≤d) {s:ℝ} (hs:0<s)
    (hAnn:UniformAnnularNoncriticality d) :
    ∃ t l M:ℝ,0<t ∧ 0<l ∧ 0<M ∧
      ∀ n : ℕ,∀ c : ℂ,c∈attractingPeriodLocus d n→∀ A : HyperbolicMultiplierChart d n c,
      ∀ F : ℂ→ℂ, ContinuousOn F (closedBall (0:ℂ) 1)→EqOn F A.ψ (ball 0 1)→
      ∀ ζ:ℂ,‖ζ‖=1→s≤‖ζ^(d-1)-1‖→
      ∃ P Z:ℂ→ℂ,AnalyticOnNhd ℂ P (ball (ζ^(d-1)) t) ∧
        P (ζ^(d-1))=F ζ ∧ AnalyticOnNhd ℂ Z (ball (ζ^(d-1)) t) ∧
        (∀ μ∈ball (ζ^(d-1)) t,ExactPeriodicPoint d (P μ) (Z μ) n ∧ cycleMultiplier d (P μ) (Z μ) n=μ) ∧
        (∀ μ∈closedBall (ζ^(d-1)) t,l*‖deriv A.ψ 0‖≤‖deriv P μ‖ ∧ ‖deriv P μ‖≤M*‖deriv A.ψ 0‖) ∧
        (∀ x∈closedBall (ζ^(d-1)) t,∀ y∈closedBall (ζ^(d-1)) t,
          l/2*‖deriv A.ψ 0‖*‖x-y‖≤‖P x-P y‖ ∧ ‖P x-P y‖≤M*‖deriv A.ψ 0‖*‖x-y‖) ∧
        InjOn P (closedBall (ζ^(d-1)) t) := by
  obtain ⟨η,hη,hGap⟩ := actual_uniform_repelling_center_gap
    UnboundedPunctureCharts.actual_cuspUniformization UnboundedPuncturedHalfplaneArea.actual_GaussBonnet
  obtain ⟨a,ha,hN⟩ := hAnn
  let E := Real.exp (Real.log (1+η)/3)
  have hE : 1<E := Real.one_lt_exp_iff.2 (div_pos (Real.log_pos (by linarith)) (by norm_num))
  let R := min a (min (s/2) (min (1/2:ℝ) (E-1)))
  have hR : 0<R := lt_min ha (lt_min (half_pos hs) (lt_min (by norm_num) (sub_pos.2 hE)))
  have hRa : R≤a := min_le_left _ _
  have hRs : R≤s/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hRsmall : R≤1/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRgap : 1+R≤E := by
    have h := (min_le_right a _).trans ((min_le_right (s/2) _).trans (min_le_right (1/2:ℝ) (E-1)))
    linarith
  let B : ℝ := ((d-1:ℕ):ℝ)*2^(d-1)
  have hB : 0<B := by unfold B;have h : 0<((d-1:ℕ):ℝ) := Nat.cast_pos.2 (by omega);positivity
  let δ := min (1/4:ℝ) (R/(8*B))
  let K := Real.exp (((2-δ)/δ)*(1-Real.log (1/4:ℝ)))
  let L := Real.exp (5*(1+Real.log K-Real.log (1/8:ℝ)))
  have hL : 0<L := Real.exp_pos _
  have hR4 : 0<R/4 := by positivity
  obtain ⟨l,M,t,hl,hM,ht,htR,hDist⟩ := uniform_unit_distortion_of_bounded hd hR4 hL
  have htR' : t<R := by linarith
  refine ⟨t,l,M,ht,hl,hM,?_⟩
  intro n c hc A F hF hEq ζ hζ hsep
  let ξ := ζ^(d-1)
  have hξ : ‖ξ‖=1 := by unfold ξ;rw [norm_pow,hζ,one_pow]
  have hn : 0<n := by obtain ⟨z,hz,_⟩:=hc;exact hz.1
  have hCenter : ∀ v : ℂ,ExactPeriodicPoint d (A.ψ 0) v n →
      1<‖cycleMultiplier d (A.ψ 0) v n‖→1+η≤‖cycleMultiplier d (A.ψ 0) v n‖ :=
    fun v hv h=>hGap d n hd (A.ψ 0) v (A.ψ_zero.symm ▸ A.center_exact) hv h
  have hAvoid : (1:ℂ)∉ball ξ R := by
    intro h1
    have hh := mem_ball_iff_norm.1 h1
    rw [norm_sub_rev] at hh
    change s≤‖ξ-1‖ at hsep
    linarith
  have hAnnIn : ball ξ R⊆{μ : ℂ | |‖μ‖-1|<a} := by
    intro μ hμ
    have h := abs_norm_sub_norm_le μ ξ
    rw [hξ] at h
    exact h.trans_lt ((mem_ball_iff_norm.1 hμ).trans_le hRa)
  have hcrit : ∀ v∈exactMarkedLocus d n (ball ξ R),∀ γ : ℂ→ℂ,
      γ v.1=v.2→AnalyticAt ℂ γ v.1 →
      (∀ᶠ a in 𝓝 v.1,orbitPoint d a (γ a) n=γ a) →
      deriv (fun a=>cycleMultiplier d a (γ a) n) v.1≠0 :=
    fun v hv=>hN n hn v ⟨hv.1,hAnnIn hv.2,(fun hmem=>hAvoid (hmem ▸ hv.2))⟩
  obtain ⟨P,Z,hP,hZ,hMarks,hNe,hMatch,hBound⟩ :=
    actual_off_one_component_chart hd hc A hη hR hRsmall hRgap hCenter hζ hAvoid hcrit
  let r := min (1/2:ℝ) (R/(4*B))
  have hr : 0<r := lt_min (by norm_num) (div_pos hR (by positivity))
  have he : (R/4)/B=R/(4*B) := by ring
  have hMatch' : EqOn (fun w : ℂ=>P (w^(d-1))) A.ψ
      (ball ζ (min (1/2:ℝ) ((R/4)/B))∩ball 0 1) := by rw [he];exact hMatch
  have hBnd : ∀ μ : ℂ,‖μ-ξ‖≤(R/4)/2→‖P μ-A.ψ 0‖≤L*‖deriv A.ψ 0‖ := by
    intro μ hμ
    exact (hBound μ (hμ.trans (by linarith))).trans_eq (mul_comm _ _)
  have h4R : ball ξ (R/4)⊆ball ξ R := ball_subset_ball (by linarith)
  obtain ⟨hDer,hSec,hInj⟩ := hDist n c A ζ ξ hζ rfl P (hP.mono h4R) hMatch' hBnd
    (fun w hw=>hNe w (h4R hw))
  -- Continuity at the physical attachment identifies P ξ with F ζ,
  -- independently of all branch-choice issues outside this chart.
  let Q := fun w:ℂ=>P (w^(d-1))
  have hQζ : ContinuousAt Q ζ := ((hP ξ (mem_ball_self hR)).comp_of_eq (analyticAt_id.fun_pow _) rfl).continuousAt
  have hζC : ζ∈closure (ball (0:ℂ) 1) := by
    rw [closure_ball _ (by norm_num : (1:ℝ)≠0)]
    exact mem_closedBall_zero_iff.2 hζ.le
  let j : Filter ℂ := 𝓝[ball (0:ℂ) 1] ζ
  have : j.NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζC
  have hQlim : Tendsto Q j (𝓝 (Q ζ)) := hQζ.tendsto.mono_left nhdsWithin_le_nhds
  have hFlim : Tendsto F j (𝓝 (F ζ)) := ((hF ζ (mem_closedBall_zero_iff.2 hζ.le)).mono ball_subset_closedBall).tendsto
  have hE : Q=ᶠ[j] F := by
    filter_upwards [(show ∀ᶠ w in 𝓝 ζ,w∈ball ζ r from ball_mem_nhds ζ hr).filter_mono (show j≤𝓝 ζ from nhdsWithin_le_nhds),
      (show ∀ᶠ w in j,w∈ball (0:ℂ) 1 from self_mem_nhdsWithin)] with w hwr hwb
    exact (hMatch ⟨hwr,hwb⟩).trans (hEq hwb).symm
  have hPξ : P ξ=F ζ := tendsto_nhds_unique (hQlim.congr' hE) hFlim
  refine ⟨P,Z,hP.mono (ball_subset_ball htR'.le),hPξ,hZ.mono (ball_subset_ball htR'.le),
    fun w hw=>hMarks w (ball_subset_ball htR'.le hw),?_,hSec,hInj⟩
  intro μ hμ
  exact hDer μ ((mem_closedBall_iff_norm.1 hμ).trans htR)

end GeneralMultibrot.UnboundedOffOneActualChart
