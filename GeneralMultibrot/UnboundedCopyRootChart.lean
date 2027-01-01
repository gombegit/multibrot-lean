/- Actual degree-d local multiplier root chart and quantitative
composition through the global normalized hyperbolic collar.
This is the chart conversion used for the full child continuum,
including co-root sheets. It never assumes inverse injectivity of
the parameter projection on the collar. -/
module
public import GeneralMultibrot.PrecriticalFreeProfiles
public import GeneralMultibrot.UnboundedGlobalCollar
public import GeneralMultibrot.WholeCopy
public import GeneralMultibrot.TauCeti.Analysis.Convex.SimplyConnected

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.PrecriticalFreeProfiles
namespace GeneralMultibrot.UnboundedCopyRootChart
set_option maxHeartbeats 1000000

/-- The exact (d−1)-st root near a unit attachment multiplier,
with explicit uniform derivative bound independent of its phase. -/
theorem normalized_unit_multiplier_root {k:ℕ} (hk:0<k) {ξ ζ:ℂ}
    (hζ:‖ζ‖=1) (hPow:ζ^k=ξ) {R:ℝ} (hR:0<R) (hR2:R≤1/2) :
    ∃ Q:ℂ→ℂ,AnalyticOnNhd ℂ Q (ball ξ R) ∧ Q ξ=ζ ∧
      (∀ w∈ball ξ R,Q w^k=w) ∧
      (∀ w∈ball ξ R,1/2<‖Q w‖ ∧ ‖Q w‖<1+R) ∧
      (∀ w∈ball ξ R,‖deriv Q w‖≤(2:ℝ)^(k-1)) ∧
      (∀ᶠ w in 𝓝 ζ,Q (w^k)=w) := by
  have hξ : ‖ξ‖=1 := by rw [←hPow,norm_pow,hζ,one_pow]
  have hconv : Convex ℝ (ball ξ R) := convex_ball _ _
  have hD : IsSimplyConnected (ball ξ R) := hconv.isSimplyConnected ⟨ξ,mem_ball_self hR⟩
  have hW0 (w:ℂ) (hw:w∈ball ξ R) : w≠0 := by
    intro h
    rw [h,mem_ball_iff_norm,zero_sub,norm_neg,hξ] at hw
    linarith
  obtain ⟨Q,hQ,hQpow,hQξ⟩ := exists_holomorphic_root_normalized hk isOpen_ball hD
    (show DifferentiableOn ℂ (id:ℂ→ℂ) (ball ξ R) from differentiableOn_id)
    hW0 (mem_ball_self hR) hPow
  have hQa := hQ.analyticOnNhd isOpen_ball
  have hNorm (w:ℂ) (hw:w∈ball ξ R) : 1/2<‖Q w‖ ∧ ‖Q w‖<1+R := by
    have h := norm_sub_norm_le w ξ
    have h' := norm_sub_norm_le ξ w
    rw [norm_sub_rev,hξ] at h'
    have hwN := mem_ball_iff_norm.mp hw
    have hlo : (1/2:ℝ)<‖w‖ := by linarith
    have hhi : ‖w‖<1+R := by rw [hξ] at h;linarith
    have hpow : ‖Q w‖^k=‖w‖ := by rw [←norm_pow,hQpow _ hw,id_eq]
    constructor
    · by_contra! hbad
      have hlt1 : ‖Q w‖≤1 := hbad.trans (by norm_num)
      have hp : ‖Q w‖^k≤‖Q w‖ := by simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg (Q w)) hlt1 (show 1≤k from hk)
      rw [hpow] at hp
      linarith
    · by_contra! hbad
      have hgt1 : 1≤‖Q w‖ := by linarith
      have hp := le_self_pow₀ hgt1 hk.ne'
      rw [hpow] at hp
      linarith
  have hDer (w:ℂ) (hw:w∈ball ξ R) : ‖deriv Q w‖≤(2:ℝ)^(k-1) := by
    have hdQ := (hQ.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have h := (hdQ.pow k).congr_of_eventuallyEq
      ((show ∀ᶠ z in 𝓝 w,z∈ball ξ R from isOpen_ball.mem_nhds hw).mono fun z hz=>(hQpow z hz).symm)
    have he := h.unique (hasDerivAt_id' w)
    have hn := congrArg norm he
    rw [norm_mul,norm_mul,Complex.norm_natCast,norm_pow,norm_one] at hn
    have hLo : (1/2:ℝ)^(k-1)≤‖Q w‖^(k-1) := pow_le_pow_left₀ (by norm_num) (hNorm w hw).1.le _
    have hk' : (1:ℝ)≤k := by exact_mod_cast hk
    have hlow : (1/2:ℝ)^(k-1)*‖deriv Q w‖≤1 := by
      calc
        _≤‖Q w‖^(k-1)*‖deriv Q w‖ := mul_le_mul_of_nonneg_right hLo (norm_nonneg _)
        _≤(k:ℝ)*‖Q w‖^(k-1)*‖deriv Q w‖ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (pow_nonneg (norm_nonneg _) _) hk') (norm_nonneg _)
        _=1 := hn
    have hPos : 0<(1/2:ℝ)^(k-1) := by positivity
    have hdiv : ‖deriv Q w‖≤1/((1/2:ℝ)^(k-1)) := (le_div_iff₀ hPos).mpr (by simpa [mul_comm] using hlow)
    rw [one_div,←inv_pow] at hdiv
    simpa using hdiv
  have hInv : ∀ᶠ w in 𝓝 ζ,Q (w^k)=w := by
    let P : ℂ→ℂ := fun w=>w^k
    have hP : AnalyticAt ℂ P ζ := (analyticAt_id : AnalyticAt ℂ (id:ℂ→ℂ) ζ).pow k
    have hPder : deriv P ζ≠0 := by
      rw [show deriv P ζ=(k:ℂ)*ζ^(k-1) from (hasDerivAt_pow k ζ).deriv]
      exact mul_ne_zero (Nat.cast_ne_zero.2 hk.ne') (pow_ne_zero _ (norm_pos_iff.mp (hζ.symm ▸ one_pos)))
    let I := hP.hasStrictDerivAt.localInverse P (deriv P ζ) ζ hPder
    have hLeft : ∀ᶠ w in 𝓝 ζ,I (P w)=w := hP.hasStrictDerivAt.eventually_left_inverse hPder
    have hPto : Tendsto P (𝓝 ζ) (𝓝 ξ) := by rw [←hPow];exact hP.continuousAt.tendsto
    have hQPto : Tendsto (Q∘P) (𝓝 ζ) (𝓝 ζ) := by
      have h := (hQ.continuousOn.continuousAt (ball_mem_nhds _ hR)).tendsto.comp hPto
      rwa [hQξ] at h
    have hLeft' := hQPto.eventually hLeft
    filter_upwards [hLeft,hLeft',hPto.eventually (ball_mem_nhds _ hR)] with w hw hw' hwP
    have hp : P (Q (P w))=P w := by simpa only [P,id_eq] using hQpow _ hwP
    change I (P (Q (P w)))=Q (P w) at hw'
    rw [hp,hw] at hw'
    exact hw'.symm
  exact ⟨Q,hQa,hQξ,hQpow,hNorm,hDer,hInv⟩

/-- Compose the normalized multiplier root with the actual component
collar. The chain-rule bound is independent of parent period and unit
attachment phase; no co-root exclusion or projected chart injectivity
is needed. -/
theorem true_multiplier_collar_chart {k:ℕ} (hk:0<k) {ξ ζ:ℂ}
    (hζ:‖ζ‖=1) (hPow:ζ^k=ξ) {R ε B:ℝ} (hR:0<R) (hR2:R≤1/2)
    (hRε:R≤ε/2) {Ψ:ℂ→ℂ}
    (hΨ:AnalyticOnNhd ℂ Ψ (ball 0 (1+ε)))
    (hBound:∀ w:ℂ,‖w‖≤1+ε/2→‖deriv Ψ w‖≤B) :
    ∃ Q:ℂ→ℂ,AnalyticOnNhd ℂ Q (ball ξ R) ∧ Q ξ=Ψ ζ ∧
      (∀ w∈ball ξ R,‖deriv Q w‖≤B*(2:ℝ)^(k-1)) ∧
      (∀ᶠ w in 𝓝 ζ,Q (w^k)=Ψ w) := by
  obtain ⟨Z,hZ,hZξ,_,hNorm,hZDer,hInv⟩ := normalized_unit_multiplier_root hk hζ hPow hR hR2
  let Q := Ψ∘Z
  have hMap : MapsTo Z (ball ξ R) (ball 0 (1+ε)) := by
    intro w hw
    rw [mem_ball_zero_iff]
    have hh := (hNorm w hw).2
    linarith
  have hQa : AnalyticOnNhd ℂ Q (ball ξ R) := hΨ.comp hZ hMap
  have hB0 : 0≤B := (norm_nonneg _).trans (hBound 0 (by simp;linarith))
  refine ⟨Q,hQa,by simp [Q,hZξ],?_,?_⟩
  · intro w hw
    have hdΨ := (hΨ _ (hMap hw)).differentiableAt.hasDerivAt
    have hdZ := (hZ w hw).differentiableAt.hasDerivAt
    rw [(hdΨ.comp w hdZ).deriv,norm_mul]
    exact mul_le_mul (hBound _ (by linarith [(hNorm w hw).2])) (hZDer w hw) (norm_nonneg _) hB0
  · exact hInv.mono fun w hw=>by change Ψ (Z (w^k))=Ψ w;rw [hw]

end GeneralMultibrot.UnboundedCopyRootChart
