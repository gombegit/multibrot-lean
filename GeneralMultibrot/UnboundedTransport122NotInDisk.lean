/- Physical postcritical-mark exclusion in a genuine based disk, using
the actual lifted basin density inequality and the radial-band barrier.
Source Kurik Transport122 §5, pinned 1927e00d, Apache-2.0. The true
moving buffered-disk conditions remain explicit until Lem7.3 is closed. -/
module
public import GeneralMultibrot.UnboundedTransport122Basin
public import GeneralMultibrot.UnboundedTransport122Barrier
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedTransport122Defect
open GeneralMultibrot.UnboundedTransport122Barrier
open GeneralMultibrot.UnboundedTransport122Basin
open GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedPunctureCharts
namespace GeneralMultibrot.UnboundedTransport122NotInDisk
set_option maxHeartbeats 2200000

lemma cross_step {k:ℕ}(hk:0<k){A₀:ℝ}(hA₀:0<A₀){U:ℂ→ℂ}
    (hEq:∀ s∈Lh,-1≤s.re→64*(A₀/k)≤1-‖U s‖→
      k*(‖deriv U s‖*(-s.re))^2≤200000*(1-‖U s‖))
    {σ θ x β : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hx0 : 0 < x) (hx : 256 * A₀ ≤ x) (hβ : √(x / k) / 2 ≤ β) (hβ0 : 0 < β)
    (hdef : 1 - ‖U (-(σ : ℂ) + θ * I)‖ = β ^ 2) : ‖deriv U (-(σ : ℂ) + θ * I)‖ * σ < 2 * β * (224 / √k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hL : -(σ : ℂ) + θ * I ∈ Lh := by change (-(σ : ℂ) + θ * I).re < 0; simp; exact hσ0
  have hre : (-(σ : ℂ) + θ * I).re = -σ := by simp
  have hβ2 : √(x / k) ^ 2 = x / k := Real.sq_sqrt (by positivity)
  have h4 : x / k / 4 ≤ β ^ 2 := by
    calc x / k / 4 = (√(x / k) / 2) ^ 2 := by rw [div_pow, hβ2]; norm_num
      _ ≤ _ := by gcongr
  have h5 := hEq _ hL (by rw [hre]; linarith) (by
    rw [hdef]; refine le_trans ?_ h4
    have e1 : 64 * (A₀ / k) = 64 * A₀ / k := by ring
    have e2 : x / k / 4 = x / 4 / k := by ring
    rw [e1, e2]; gcongr; linarith)
  rw [hdef, hre, neg_neg] at h5
  have h6 : k * (224 / √k) ^ 2 = 224 ^ 2 := by rw [div_pow, Real.sq_sqrt hk0.le]; field_simp
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) (lt_of_mul_lt_mul_left (lt_of_le_of_lt h5 ?_) hk0.le)
  have e3 : k * (2 * β * (224 / √k)) ^ 2 = 4 * β ^ 2 * (k * (224 / √k) ^ 2) := by ring
  rw [e3, h6]; nlinarith [pow_pos hβ0 2]

/-- **Lemma 12.2 for one basin**: a point of internal modulus at most `m` is not in `ϖ(𝔻_a)` if `a ≥ C (1 + log (1/(1 - m)))²` and `a ≥ C A₀`. The crossing of the band
from `∂𝔻_a` to `∂𝔻_{a/4}` along the internal radius contradicts (12.3). -/
theorem not_in_disk {d k nm:ℕ}(hk:0<k){c:ℂ}{W:Set ℂ}{ϖ:ℂ→ℂ}
    (hW:IsOpen Wᶜ)(P:Univ Wᶜ ϖ){A₀:ℝ}(hA₀:0<A₀)
    (hinj:InjOn ϖ (ball 0 (1-A₀/k))) {Φ:ℂ→ℂ}
    (hΦd:DifferentiableOn ℂ Φ (ball 0 1))(hΦi:InjOn Φ (ball 0 1))
    (hΦ0:Φ 0∈W)(hΦW:∀b∈ball (0:ℂ) 1,b≠0→Φ b∉W)
    (hdyn:∀b∈ball (0:ℂ) 1,∀ b'∈ball (0:ℂ) 1,∀t,0<t→t<k→(criticalIter d c)^[t*nm] (Φ b)≠Φ b')
    (hEq:∀{U:ℂ→ℂ},BasinLift d k nm c ϖ Φ U→
      ∀s∈Lh,-1≤s.re→64*(A₀/k)≤1-‖U s‖→
        k*(‖deriv U s‖*(-s.re))^2≤200000*(1-‖U s‖))
    {b : ℂ} {m : ℝ} (hb : ‖b‖ ≤ m) (hm : m < 1) {x : ℝ} (hx : 200000000 * A₀ ≤ x) (hx2 : (448 * Real.log (1 / (1 - m))) ^ 2 ≤ x)
    {v : ℂ} (hv : v ∈ ball (0 : ℂ) (1 - x / k)) : ϖ v ≠ Φ b := by
  intro heq
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hA0 : 0 < A₀ := hA₀
  have hx0 : 0 < x := by linarith
  have hm0 : 0 ≤ m := (norm_nonneg b).trans hb
  have hv1 : ‖v‖ < 1 := by
    have h1 := mem_ball_zero_iff.1 hv
    have : 0 < x / k := by positivity
    linarith
  have hb1 : b ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by linarith)
  have hb0 : b ≠ 0 := fun h => P.maps (mem_ball_zero_iff.2 hv1) (by rw [heq, h]; exact hΦ0)
  -- the lift
  have hlog:log b∈Lh:=by
    change (log b).re<0
    rw [log_re]
    exact Real.log_neg (norm_pos_iff.2 hb0) (mem_ball_zero_iff.1 hb1)
  have hH:DifferentiableOn ℂ (fun s=>Φ (exp s)) Lh:=hΦd.comp (by fun_prop) fun s hs=>exp_mem hs
  obtain ⟨U,hUc,hUm,U3,U4⟩:=P.lift_convex hW isOpen_Lh (convex_halfSpace_re_lt _) hH
    (fun s hs=>hΦW _ (exp_mem hs) (exp_ne_zero s)) hlog hv1
    (by rw [exp_log hb0];exact heq)
  have U2:MapsTo U Lh (ball 0 1):=fun s hs=>mem_ball_zero_iff.2 (hUm s hs)
  have hUd:DifferentiableOn ℂ U Lh:=differentiableOn_of_lift isOpen_Lh hH hUc U3
    (fun s hs=>⟨_,P.deriv_ne _ (U2 hs),(P.diff.analyticAt (isOpen_ball.mem_nhds (U2 hs))).hasStrictDerivAt⟩)
  have BL:BasinLift d k nm c ϖ Φ U:=⟨hΦi,hUd,U2,U3,hdyn⟩
  have hdeep : ∀ s : ℂ, s.re ≤ -1 → 1 - ‖U s‖ < x / k / 4 := fun s hs => by
    refine (defect_deep P hΦd.continuousOn hΦ0 hUd U2 U3 (div_pos hA0 hk0) hinj hs).trans_lt ?_
    have h1 : ((5 : ℝ) / 2) ^ 19 * (A₀ / k) = (5 / 2) ^ 19 * A₀ / k := by ring
    have h2 : x / k / 4 = x / 4 / k := by ring
    rw [h1, h2]; gcongr; norm_num; linarith
  -- the path
  set θ := (log b).im with hθ
  set σ₀ := -(log b).re with hσ₀
  have hσ₀l : 1 - m ≤ σ₀ := by
    rw [hσ₀, log_re]
    have := Real.log_le_sub_one_of_pos (norm_pos_iff.2 hb0); linarith
  have hσ₀0 : 0 < σ₀ := by linarith
  have hstart : 1 - ‖U (-(σ₀ : ℂ) + θ * I)‖ > x / k := by
    have : -(σ₀ : ℂ) + θ * I = log b := by rw [hσ₀, hθ]; push_cast; rw [neg_neg]; exact re_add_im _
    rw [this, U4]; have := mem_ball_zero_iff.1 hv; linarith
  rcases le_or_gt 1 σ₀ with h1 | h1
  · have h2 := hdeep (-(σ₀ : ℂ) + θ * I) (by simp; exact h1)
    have : 0 < x / k := by positivity
    linarith
  set β₀ := √(x / k) with hβ₀
  have hβ₀0 : 0 < β₀ := Real.sqrt_pos.2 (by positivity)
  have hβ₀2 : β₀ ^ 2 = x / k := Real.sq_sqrt (by positivity)
  set M := 224 / √k with hM
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hM0 : 0 < M := by positivity
  have hlog : M * (-Real.log σ₀) ≤ β₀ / 2 := by
    have l2 : Real.log (1 - m) ≤ Real.log σ₀ := Real.log_le_log (by linarith) hσ₀l
    have l3 : Real.log (1 / (1 - m)) = -Real.log (1 - m) := by rw [one_div, Real.log_inv]
    have l4 : 448 * Real.log (1 / (1 - m)) ≤ √x := Real.le_sqrt_of_sq_le hx2
    have l5 : β₀ = √x / √k := by rw [hβ₀, Real.sqrt_div hx0.le]
    rw [l5, hM]
    have l6 : -Real.log σ₀ ≤ √x / 448 := by linarith
    calc 224 / √k * (-Real.log σ₀) ≤ 224 / √k * (√x / 448) := by gcongr
      _ = _ := by ring
  have hpL : ∀ σ : ℝ, 0 < σ → -(σ : ℂ) + θ * I ∈ Lh := fun σ hσ => by
    change (-(σ : ℂ) + θ * I).re < 0; simp; exact hσ
  have hend := barrier (g := fun σ : ℝ => U (-(σ : ℂ) + θ * I)) (g' := fun σ => -deriv U (-(σ : ℂ) + θ * I)) hσ₀0 h1 hβ₀0 hM0 hlog
    (fun σ hσ => path_deriv hUd (by linarith [hσ.1])) (by rw [hβ₀2]; linarith) fun σ hσ β hβ hdef => by
      have hσ0 : 0 < σ := by linarith [hσ.1]
      rw [norm_neg]
      exact cross_step hk hA₀ (hEq BL) hσ0 hσ.2 hx0 (by linarith) (by rw [← hβ₀]; exact hβ) (by linarith) hdef
  have h2 := hdeep (-((1 : ℝ) : ℂ) + θ * I) (by simp)
  have h4 : (β₀ / 2) ^ 2 = x / k / 4 := by rw [div_pow, hβ₀2]; norm_num
  rw [h4] at hend
  linarith

end GeneralMultibrot.UnboundedTransport122NotInDisk
