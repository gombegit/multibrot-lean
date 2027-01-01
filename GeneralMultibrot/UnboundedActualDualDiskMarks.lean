/- Genuine conformal-disk continuation of the marked child and old phase. -/
module
public import GeneralMultibrot.UnboundedActualDiskMarkGlue
public import GeneralMultibrot.UnboundedActualDiskCriticalMark
public import GeneralMultibrot.ActualVisitSatelliteData
public import GeneralMultibrot.UnboundedRealCollars
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedActualDualDiskMarks
open UnboundedCuspTheory (CuspDegree)
open UnboundedNearRoot UnboundedNearRoot.Cyc UnboundedActualCycLabels
open UnboundedActualDiskMarkGlue UnboundedActualDiskCriticalMark ActualVisitSatelliteData
open FatouComponentCover
variable [Deg : CuspDegree]
set_option maxHeartbeats 1900000

/-- Principal log of (1-µ) is analytic in the entire open multiplier disk. -/
def capTime (μ : ℂ) : ℂ := Complex.log (1-μ)+Real.pi*Complex.I
lemma capTime_slit {μ : ℂ} (hμ : ‖μ‖<1) : 1-μ∈Complex.slitPlane := by
  left
  have h := Complex.abs_re_le_norm μ
  rw [Complex.sub_re,Complex.one_re]
  linarith [(abs_lt.1 (h.trans_lt hμ)).2]
lemma capTime_exp {μ : ℂ} (hμ : ‖μ‖<1) : 1+Complex.exp (capTime μ)=μ := by
  unfold capTime
  have hne : (1:ℂ)-μ≠0 := by intro he;have he' := sub_eq_zero.1 he;rw [←he',norm_one] at hμ;exact lt_irrefl _ hμ
  rw [Complex.exp_add,Complex.exp_log hne,Complex.exp_pi_mul_I,mul_neg_one]
  ring
lemma capTime_lt {μ : ℂ} {ε : ℝ} (hε : 0<ε) (hμ : ‖μ‖<1) (hnear : ‖μ-1‖<ε) : (capTime μ).re<Real.log ε := by
  unfold capTime
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,mul_zero,zero_mul,sub_zero,add_zero,Complex.log_re]
  rw [norm_sub_rev]
  exact Real.log_lt_log (norm_pos_iff.2 (sub_ne_zero.2 (by intro he;rw [he,norm_one] at hμ;exact lt_irrefl _ hμ))) hnear
lemma capTime_analytic {μ : ℂ} (hμ : ‖μ‖<1) : AnalyticAt ℂ capTime μ := by
  have hh : AnalyticAt ℂ (fun μ : ℂ=>1-μ) μ := analyticAt_const.fun_sub analyticAt_id
  exact (hh.clog (capTime_slit hμ)).fun_add analyticAt_const

/-- Child and parent disk phases, with actual critical center chosen
and parent branch glued through the entire local interior cap. -/
theorem actual_dual_disk_marks {K ε : ℝ} (hε : 0<ε) (hε1 : ε≤1/2)
    (Y : Visits.Sat K (Real.log ε)) (V : Vert Y.toCyc) {p : ℕ} (hp : 0<p)
    {c : ℂ} (A : HyperbolicMultiplierChart Deg.d Y.n c)
    (hCont : ContinuousOn Y.ψ (ball 0 1)) (hImage : Y.ψ '' ball 0 1⊆A.ψ '' ball 0 1)
    {β : ℂ→ℂ} (hβ : AnalyticOnNhd ℂ β (ball 1 ε))
    (hβP : ∀ μ∈ball (1:ℂ) ε,ExactPeriodicPoint Deg.d (Y.ψ μ) (β μ) p)
    (hα0 : ∀ s : ℂ,s.re<Real.log ε→V.α 0 s=β (1+Complex.exp s)) :
    ∃ OW OB : ℂ→ℂ,AnalyticOnNhd ℂ OW (ball 0 1) ∧ AnalyticOnNhd ℂ OB (ball 0 1) ∧
      (∀ ζ∈ball (0:ℂ) 1,ExactPeriodicPoint Deg.d (A.ψ ζ) (OW ζ) Y.n) ∧
      (∀ ζ∈ball (0:ℂ) 1,ExactPeriodicPoint Deg.d (A.ψ ζ) (OB ζ) p) ∧ OW 0=0 ∧
      (∀ μ∈ball (1:ℂ) ε∩ball (0:ℂ) 1,OW (A.χ (Y.ψ μ))=Y.w 0 (capTime μ)) ∧
      (∀ μ∈ball (1:ℂ) ε∩ball (0:ℂ) 1,OB (A.χ (Y.ψ μ))=β μ) ∧
      ∀ s : ℂ,s.re<Real.log ε→‖1+Complex.exp s‖<1→OB (A.χ (Y.c s))=V.α 0 s := by
  let U := ball (1:ℂ) ε∩ball (0:ℂ) 1
  let μ₀ := (1:ℂ)-(ε/2:ℝ)
  have hu₀ : 0<1-ε/2 := by linarith
  have hu₁ : 1-ε/2<1 := by linarith
  have hμ₀ : μ₀∈U := by
    refine ⟨mem_ball_iff_norm.2 ?_,mem_ball_zero_iff.2 ?_⟩
    · unfold μ₀;rw [show (1:ℂ)-(ε/2:ℝ)-1=-(ε/2:ℝ) by ring,norm_neg,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      linarith
    · unfold μ₀
      rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg hu₀.le]
      exact hu₁
  let g := fun μ=>Y.w 0 (capTime μ)
  have hg : ContinuousOn g U := by
    intro μ hμ
    have hlt := capTime_lt hε (mem_ball_zero_iff.1 hμ.2) (mem_ball_iff_norm.1 hμ.1)
    exact ((Y.w_diff 0 _ hlt).continuousAt.comp (capTime_analytic (mem_ball_zero_iff.1 hμ.2)).continuousAt).continuousWithinAt
  have hgP : ∀ μ∈U,ExactPeriodicPoint Deg.d (Y.ψ μ) (g μ) Y.n := by
    intro μ hμ
    have hlt := capTime_lt hε (mem_ball_zero_iff.1 hμ.2) (mem_ball_iff_norm.1 hμ.1)
    have h := cyc_exact_period Y.toCyc hlt
    rw [Y.c_eq _ hlt,capTime_exp (mem_ball_zero_iff.1 hμ.2)] at h
    exact h
  obtain ⟨OW,hOW,hOWp,hOWg⟩ := actual_disk_mark_glued_to_cap Deg.hd A hε hCont hImage hg hgP hμ₀
  obtain ⟨OB,hOB,hOBp,hOBg⟩ := actual_disk_mark_glued_to_cap Deg.hd A hε hCont hImage
    (hβ.continuousOn.mono inter_subset_left) (fun μ hμ=>hβP μ hμ.1) hμ₀
  let ζ₀ := A.χ (Y.ψ μ₀)
  have hH₀ : Y.ψ μ₀∈connectedComponentIn (hyperbolicLocus Deg.d) c := by
    obtain ⟨ζ,hζ,hEq⟩ := hImage (mem_image_of_mem Y.ψ hμ₀.2)
    rw [←hEq]
    exact A.ψ_maps hζ
  have hζ₀ : ζ₀∈ball (0:ℂ) 1 := A.χ_maps hH₀
  have hζParam : A.ψ ζ₀=Y.ψ μ₀ := A.right_inverse hH₀
  have hs₀ : (capTime μ₀).re<Real.log ε := capTime_lt hε (mem_ball_zero_iff.1 hμ₀.2) (mem_ball_iff_norm.1 hμ₀.1)
  have hMu : ‖cycleMultiplier Deg.d (A.ψ ζ₀) (OW ζ₀) Y.n‖<1 := by
    rw [hζParam,hOWg μ₀ hμ₀]
    have hM := (Y.mult 0 (capTime μ₀) hs₀).deriv
    rw [UnboundedNearRoot.f,deriv_iterate_eq_cycleMultiplier,Y.c_eq _ hs₀,capTime_exp (mem_ball_zero_iff.1 hμ₀.2)] at hM
    change ‖cycleMultiplier Deg.d (Y.ψ μ₀) (Y.w 0 (capTime μ₀)) Y.n‖<1
    rw [hM]
    exact mem_ball_zero_iff.1 hμ₀.2
  have hTime : capTime μ₀=(Real.log (ε/2):ℂ)+Real.pi*Complex.I := by
    unfold capTime μ₀
    rw [show (1:ℂ)-(1-(ε/2:ℝ))=(ε/2:ℝ) by ring,←Complex.ofReal_log (by positivity)]
  have hCrit : OW ζ₀∈fatouComponent Deg.d (A.ψ ζ₀) 0 := by
    rw [hζParam,hOWg μ₀ hμ₀]
    have ht : Real.log (ε/2)<Real.log ε := Real.log_lt_log (by positivity) (by linarith)
    have ht0 : Real.log (ε/2)<0 := Real.log_neg (by positivity) (by linarith)
    have hh := Y.phase0 _ ht ht0
    rw [←hTime,Y.c_eq _ hs₀,capTime_exp (mem_ball_zero_iff.1 hμ₀.2)] at hh
    exact hh
  have hCrit' : (0:ℂ)∈fatouComponent Deg.d (A.ψ ζ₀) (OW ζ₀) := by
    change (0:ℂ)∈connectedComponentIn (interior (filledJuliaSet Deg.d (A.ψ ζ₀))) (OW ζ₀)
    rw [←connectedComponentIn_eq hCrit]
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨OW ζ₀,hCrit⟩)
  have hOW0 := actual_disk_critical_mark_zero Deg.hd A hOW hOWp hζ₀ hMu hCrit'
  refine ⟨OW,OB,hOW,hOB,hOWp,hOBp,hOW0,hOWg,hOBg,?_⟩
  intro s hs hs'
  have hμ : 1+Complex.exp s∈U := by
    refine ⟨mem_ball_iff_norm.2 ?_,mem_ball_zero_iff.2 hs'⟩
    rw [add_sub_cancel_left,norm_exp]
    exact (Real.exp_lt_exp.2 hs).trans_eq (Real.exp_log hε)
  rw [Y.c_eq s hs,hOBg _ hμ,hα0 s hs]

end GeneralMultibrot.UnboundedActualDualDiskMarks
