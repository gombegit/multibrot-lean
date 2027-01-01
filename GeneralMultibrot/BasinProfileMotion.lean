/- Locally uniform normalized internal charts give uniform moving
real profiles on every compact radial subinterval. -/
module
public import GeneralMultibrot.RadialMarkStability
public import GeneralMultibrot.RayNormalFamily

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedReturnModel GeneralMultibrot.RadialMarkStability
namespace GeneralMultibrot.BasinProfileMotion
set_option maxHeartbeats 1000000

lemma moving_rotated_radial_profiles {ι:Type*} {l:Filter ι} {ψ:ι→ℂ→ℂ} {ψ₀:ℂ→ℂ}
    {η:ι→ℂ} {η₀:ℂ}
    (hψ:TendstoLocallyUniformlyOn ψ ψ₀ l (ball 0 1))
    (hψ₀:ContinuousOn ψ₀ (ball 0 1))
    (hη:Tendsto η l (𝓝 η₀)) (hηUnit:∀ᶠ i in l,‖η i‖=1) (hη₀:‖η₀‖=1) :
    ∀ x₀ x₁:ℝ,-1<x₀→x₀≤x₁→x₁<0→
      ∀ ε>0,∀ᶠ i in l,∀ x∈Icc x₀ x₁,
        dist (ψ i (η i*(x:ℂ))) (ψ₀ (η₀*(x:ℂ)))<ε := by
  intro x₀ x₁ hx₀ hx₁ hx10 ε hε
  let K := closedBall (0:ℂ) (-x₀)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKsub : K⊆ball (0:ℂ) 1 := closedBall_subset_ball (by linarith)
  have hC := hK.uniformContinuousOn_of_continuous (hψ₀.mono hKsub)
  obtain ⟨δ,hδ,hδP⟩ := Metric.uniformContinuousOn_iff.mp hC (ε/2) (by positivity)
  have hUnif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hψ K hKsub hK
  have hδη := Metric.tendsto_nhds.mp hη δ hδ
  have hMem (ξ:ℂ) (hn:‖ξ‖=1) (x:ℝ) (hx:x∈Icc x₀ x₁) : ξ*(x:ℂ)∈K := by
    rw [show K=closedBall (0:ℂ) (-x₀) from rfl,mem_closedBall_zero_iff,norm_mul,hn,one_mul,norm_real,Real.norm_of_nonpos (hx.2.trans hx10.le)]
    linarith [hx.1]
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hUnif (ε/2) (by positivity),hδη,hηUnit] with i hi hηi hηiU
  intro x hx
  have hηz := hMem (η i) hηiU x hx
  have hηz₀ := hMem η₀ hη₀ x hx
  have hDist : dist (η i*(x:ℂ)) (η₀*(x:ℂ))<δ := by
    rw [dist_eq_norm,←sub_mul,norm_mul,norm_real,Real.norm_of_nonpos (hx.2.trans hx10.le)]
    have hh : -x≤1 := by linarith [hx.1]
    rw [dist_eq_norm] at hηi
    exact (mul_le_of_le_one_right (norm_nonneg _) hh).trans_lt hηi
  have h₁ := hi (η i*(x:ℂ)) hηz
  rw [dist_comm] at h₁
  have h₂ := hδP _ hηz _ hηz₀ hDist
  have h := dist_triangle (ψ i (η i*(x:ℂ))) (ψ₀ (η i*(x:ℂ))) (ψ₀ (η₀*(x:ℂ)))
  linarith

/-- The normalized real Blaschke return varies continuously with the
critical mark radius at every interior radius, including r=0. -/
theorem returnMap_continuousAt_radius {d:ℕ} (hd:0<d) {r x:ℝ}
    (hr:0≤r) (hr':r<1) (hx:x∈Icc (-1:ℝ) 0) :
    ContinuousAt (fun s:ℝ=>returnMap d s x) r := by
  have hden : 1-r*x≠0 := by
    have h := mul_nonpos_of_nonneg_of_nonpos hr hx.2
    linarith
  have hI : ContinuousAt (fun s:ℝ=>(mobius s x)^d) r := by
    apply ContinuousAt.pow
    unfold mobius
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hden
  have hy := mobius_negative_range hr hr' hx
  have hD : 1-r^d*(mobius r x)^d≠0 := by
    have hlt := critical_power_lt_one hd hr hr'
    have hpow : (mobius r x)^d≤1 := pow_le_one₀ hy.1 hy.2
    have hle := mul_le_of_le_one_right (pow_nonneg hr d) hpow
    linarith
  unfold returnMap
  change ContinuousAt (fun s:ℝ=>(s^d-(mobius s x)^d)/(1-s^d*(mobius s x)^d)) r
  exact ContinuousAt.div ((by fun_prop : ContinuousAt (fun s:ℝ=>s^d) r).sub hI)
    (continuousAt_const.sub ((by fun_prop : ContinuousAt (fun s:ℝ=>s^d) r).mul hI)) hD

end GeneralMultibrot.BasinProfileMotion
