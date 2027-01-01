/- A coarse but sufficient universal boundary multiplier inequality
for actual univalent disk charts. No sharp distortion constant is
needed; exponent five suffices for the near-neutral cusp argument. -/
module
public import GeneralMultibrot.KoebeQuarter
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.KoebeQuarter

namespace GeneralMultibrot.BoundaryMarkKoebe
set_option maxHeartbeats 1000000

/-- Local disk scaling of the checked Bieberbach estimate. -/
theorem local_log_derivative_le {f : ℂ→ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hi : InjOn f (ball 0 1))
    {z : ℂ} (hz : z∈ball 0 1) :
    ‖deriv (deriv f) z / deriv f z‖≤4/(1-‖z‖) := by
  let r := 1-‖z‖
  have hr : 0<r := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  have hrC : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  let T := fun w : ℂ=>z+(r:ℂ)*w
  have hT : MapsTo T (ball 0 1) (ball 0 1) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw ⊢
    have h := norm_add_le z ((r:ℂ)*w)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le] at h
    exact h.trans_lt (by dsimp [r] at *; nlinarith)
  let g := f∘T
  have hg : DifferentiableOn ℂ g (ball 0 1) := hf.comp (by fun_prop) hT
  have hgi : InjOn g (ball 0 1) := by
    intro x hx y hy he
    have he' := hi (hT hx) (hT hy) he
    apply mul_left_cancel₀ hrC
    exact add_left_cancel he'
  have hTD (w : ℂ) : HasDerivAt T (r:ℂ) w := by
    simpa [T] using ((hasDerivAt_id w).const_mul (r:ℂ) |>.const_add z)
  have hG1 (w : ℂ) (hw : w∈ball 0 1) :
      HasDerivAt g (deriv f (T w)*(r:ℂ)) w := by
    exact ((hf.differentiableAt (isOpen_ball.mem_nhds (hT hw))).hasDerivAt).comp w
      (hTD w)
  have hG0 : deriv g 0=deriv f z*(r:ℂ) := by
    simpa [T] using (hG1 0 (mem_ball_self one_pos)).deriv
  have hG2 : deriv (deriv g) 0=deriv (deriv f) z*(r:ℂ)^2 := by
    have he : deriv g =ᶠ[𝓝 0] (fun w=>deriv f (T w)*(r:ℂ)) := by
      filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with w hw using (hG1 w hw).deriv
    have hd := ((hf.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hd0 : HasDerivAt (deriv f) (deriv (deriv f) z) (T 0) := by simpa [T] using hd
    have hD := (hd0.comp (0:ℂ) (hTD 0)).mul_const (r:ℂ)
    change HasDerivAt (fun w=>deriv f (T w)*(r:ℂ)) (deriv (deriv f) z*(r:ℂ)*(r:ℂ)) 0 at hD
    rw [he.deriv_eq,hD.deriv]
    ring
  have hb := second_coeff hg hgi
  simp only [hG2,hG0,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le] at hb
  have hne := ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hf hi hz
  have hDpos : 0<‖deriv f z‖ := norm_pos_iff.2 hne
  rw [norm_div,div_le_div_iff₀ hDpos hr]
  have h' : ‖deriv (deriv f) z‖*r≤4*‖deriv f z‖ := by
    apply (le_of_mul_le_mul_right ?_ hr)
    nlinarith
  exact h'

/-- Coarse real-radius distortion: lower derivative mass with
exponent four from the local log-derivative estimate. -/
theorem real_radius_deriv_lower {f : ℂ→ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hi : InjOn f (ball 0 1))
    {x : ℝ} (hx : -1<x) (hx0 : x≤0) :
    ‖deriv f 0‖*(1+x)^4≤‖deriv f (x:ℂ)‖ := by
  have hfn (z : ℂ) (hz : z∈ball 0 1) : deriv f z≠0 :=
    ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hf hi hz
  obtain ⟨l,hl0,hl,hle⟩ := exists_log (hf.deriv isOpen_ball) hfn
  let G : ℝ→ℝ := fun t=>(l (t:ℂ)).re-4*Real.log (1+t)
  have hBall (t : ℝ) (ht : t∈Icc x 0) : (t:ℂ)∈ball 0 1 := by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonpos ht.2]
    linarith [ht.1]
  have hG (t : ℝ) (ht : t∈Icc x 0) :
      HasDerivAt G ((deriv (deriv f) (t:ℂ)/deriv f (t:ℂ)).re-4/(1+t)) t := by
    have hpos : 0<1+t := by linarith [ht.1]
    have hhRe {F : ℝ→ℂ} {a : ℂ} {y : ℝ} (hF : HasDerivAt F a y) :
        HasDerivAt (fun x=> (F x).re) a.re y :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hF
    have hR := hhRe ((hl (t:ℂ) (hBall t ht)).comp_ofReal)
    have hLog := ((hasDerivAt_id t).const_add (1:ℝ)).log hpos.ne'
    have hh := hR.sub (hLog.const_mul 4)
    convert hh using 1
    · rfl
    · change _-4/(1+t)=_-4*(1/(1+t))
      ring
  have hGc : ContinuousOn G (Icc x 0) := fun t ht=>(hG _ ht).continuousAt.continuousWithinAt
  have hAnt : AntitoneOn G (Icc x 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc x 0) hGc
    · intro t ht
      exact (hG _ (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t∈Icc x 0 := interior_subset ht
      rw [(hG _ ht').deriv]
      have hh := local_log_derivative_le hf hi (hBall t ht')
      rw [Complex.norm_real,Real.norm_of_nonpos ht'.2,sub_neg_eq_add] at hh
      linarith [re_le_norm (deriv (deriv f) (t:ℂ)/deriv f (t:ℂ))]
  have hL : G 0≤G x := hAnt ⟨le_rfl,hx0⟩ ⟨hx0,le_rfl⟩ hx0
  have hG0 : G 0=0 := by simp [G,hl0]
  have hRe : 4*Real.log (1+x)≤(l (x:ℂ)).re := by rw [hG0] at hL; dsimp [G] at hL; linarith
  have hE := Real.exp_le_exp.mpr hRe
  have hEq₁ : Real.exp (4*Real.log (1+x))=(1+x)^4 := by
    have he := Real.exp_natCast_mul 4 (Real.log (1+x))
    rw [Real.exp_log (by linarith : 0<1+x)] at he
    exact_mod_cast he
  have hEq₂ : Real.exp (l (x:ℂ)).re=‖deriv f (x:ℂ)‖/‖deriv f 0‖ := by
    rw [← Complex.norm_exp,hle _ (hBall _ ⟨le_rfl,hx0⟩),norm_div]
  rw [hEq₁,hEq₂,le_div_iff₀ (norm_pos_iff.2 (hfn _ (mem_ball_self one_pos)))] at hE
  rwa [mul_comm] at hE

/-- Omitted finite boundary point has actual lower distance from the
real radius; universal power five, enough for multiplier convergence. -/
theorem omitted_boundary_radial_lower {f : ℂ→ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hi : InjOn f (ball 0 1))
    {z : ℂ} (hOut : z∉f '' ball 0 1) {x : ℝ} (hx : -1<x) (hx0 : x≤0) :
    (‖deriv f 0‖/4)*(1+x)^5≤‖f (x:ℂ)-z‖ := by
  have hr : 0<1+x := by linarith
  have hSub : ball (x:ℂ) (1+x)⊆ball (0:ℂ) 1 := by
    intro w hw
    rw [mem_ball_iff_norm] at hw
    rw [mem_ball_zero_iff]
    have h := norm_add_le (w-(x:ℂ)) (x:ℂ)
    rw [sub_add_cancel,Complex.norm_real,Real.norm_of_nonpos hx0] at h
    linarith
  have hK := quarter' hr (hf.mono hSub) (hi.mono hSub)
  have hD : (1+x)*‖deriv f (x:ℂ)‖/4≤‖z-f (x:ℂ)‖ := by
    by_contra! he
    exact hOut (image_mono hSub (hK (mem_ball_iff_norm.2 he)))
  rw [norm_sub_rev] at hD
  have hLower := real_radius_deriv_lower hf hi hx hx0
  calc
    (‖deriv f 0‖/4)*(1+x)^5=(1+x)*(‖deriv f 0‖*(1+x)^4)/4 := by ring
    _≤(1+x)*‖deriv f (x:ℂ)‖/4 := by gcongr
    _≤_ := hD

end GeneralMultibrot.BoundaryMarkKoebe
