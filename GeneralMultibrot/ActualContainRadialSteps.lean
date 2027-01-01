/- Private actual §12.3 disk navigation. Interior steps avoid the origin and stay in the genuine multiplier disk; one final disk near the fixed attachment phase. Exact logarithmic count with fixed positive initial radius. Adapted to general degree from Kurik MLC/LoopLength.lean and Transport123.lean (Apache-2.0, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296; ported/LICENSE-Kurik-Apache-2.0). -/
module
public import GeneralMultibrot.ActualMotionRadialPolynomial
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualContainRadialSteps
set_option maxHeartbeats 1200000

def grid (ρ ε:ℝ)(j:ℕ):ℝ:=min (1-ε/16) (1-(1-ρ)*(1-ρ/4)^j)

lemma grid_mono {ρ ε:ℝ}(hρ:0<ρ)(hρ1:ρ≤1/2)(j:ℕ):grid ρ ε j≤grid ρ ε (j+1):=by
  unfold grid
  apply min_le_min_left
  have hpow:0≤(1-ρ/4)^j:=pow_nonneg (by linarith) _
  rw [pow_succ]
  nlinarith [mul_nonneg (show 0≤1-ρ by linarith) (mul_nonneg hpow hρ.le)]

lemma grid_zero {ρ ε:ℝ}(hρ1:ρ≤1/2)(hε1:ε≤1):grid ρ ε 0=ρ:=by
  unfold grid
  rw [pow_zero,mul_one,show 1-(1-ρ)=ρ by ring,min_eq_right (by linarith)]

lemma grid_ge {ρ ε:ℝ}(hρ:0<ρ)(hρ1:ρ≤1/2)(hε1:ε≤1)(j:ℕ):ρ≤grid ρ ε j:=by
  induction j with
  | zero=>rw [grid_zero hρ1 hε1]
  | succ j ih=>exact ih.trans (grid_mono hρ hρ1 j)

lemma grid_lt {ρ ε:ℝ}(hε:0<ε)(j:ℕ):grid ρ ε j<1:=(min_le_left _ _).trans_lt (by linarith)

lemma grid_step {ρ ε:ℝ}(hρ:0<ρ)(hρ1:ρ≤1/2)(hε:0<ε)(j:ℕ):
    grid ρ ε (j+1)-grid ρ ε j≤ρ*(1-grid ρ ε j)/4:=by
  have hpow:0≤(1-ρ/4)^j:=pow_nonneg (by linarith) _
  by_cases hC:1-ε/16≤1-(1-ρ)*(1-ρ/4)^j
  · have he:grid ρ ε j=1-ε/16:=min_eq_left hC
    have hn:grid ρ ε (j+1)≤1-ε/16:=min_le_left _ _
    rw [he];nlinarith
  · have he:grid ρ ε j=1-(1-ρ)*(1-ρ/4)^j:=min_eq_right (le_of_not_ge hC)
    calc _≤(1-(1-ρ)*(1-ρ/4)^(j+1))-grid ρ ε j:=sub_le_sub_right (min_le_right _ _) _
      _=ρ*(1-grid ρ ε j)/4:=by rw [he,pow_succ];ring

/-- Number of exact real radial steps is logarithmic in 1/ε. -/
theorem grid_count {ρ ε:ℝ}(hρ:0<ρ)(hρ1:ρ≤1/2)(hε:0<ε)(hε1:ε≤1):
    ∃m:ℕ,grid ρ ε m=1-ε/16∧(m:ℝ)≤1+(4/ρ)*Real.log (16/ε):=by
  let a:ℝ:=1-ρ/4
  let b:ℝ:=1/a
  let X:ℝ:=16/ε
  have ha:0<a:=by dsimp [a];linarith
  have ha1:a<1:=by dsimp [a];linarith
  have hb:1<b:=by dsimp [b];exact (lt_div_iff₀ ha).2 (by linarith)
  have hX:1≤X:=by dsimp [X];exact (le_div_iff₀ hε).2 (by linarith)
  have hlog:0<Real.log b:=Real.log_pos hb
  have hlog' : ρ/4≤Real.log b:=by
    have h:=Real.log_le_sub_one_of_pos ha
    dsimp [b,a] at *
    rw [Real.log_div one_ne_zero (by linarith:1-ρ/4≠0),Real.log_one]
    linarith
  let m:=⌈Real.log X/Real.log b⌉₊
  have hm:Real.log X/Real.log b≤m:=Nat.le_ceil _
  have hm':(m:ℝ)≤Real.log X/Real.log b+1:=(Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hX) hlog.le)).le
  have hPow:X≤b^m:=by
    apply (Real.log_le_log_iff (by linarith : 0<X) (by positivity : 0<b^m)).1
    rw [Real.log_pow]
    exact (div_le_iff₀ hlog).1 hm
  have hp:a^m≤ε/16:=by
    have hi:=inv_anti₀ (show 0<X by linarith) hPow
    rw [←inv_pow,show b⁻¹=a by dsimp [b];simp,show X⁻¹=ε/16 by dsimp [X];field_simp] at hi
    exact hi
  have hrad:(1-ρ)*a^m≤ε/16:=(mul_le_of_le_one_left (by positivity) (show 1-ρ≤1 by linarith)).trans hp
  have hCost:Real.log X/Real.log b≤(4/ρ)*Real.log X:=by
    calc _≤Real.log X/(ρ/4):=div_le_div_of_nonneg_left (Real.log_nonneg hX) (by positivity) hlog'
      _=(4/ρ)*Real.log X:=by field_simp
  refine ⟨m,min_eq_left (by dsimp [a] at hrad;linarith),?_⟩
  dsimp [X] at hCost
  linarith

def rad (ζ:ℂ)(ρ ε:ℝ)(j:ℕ)(s:ℂ):ℂ:=((grid ρ ε j:ℝ):ℂ)*ζ+((ρ*(1-grid ρ ε j)/2:ℝ):ℂ)*s

def time (ζ:ℂ)(ρ ε:ℝ)(j:ℕ):ℂ:=(((grid ρ ε (j+1)-grid ρ ε j)/(ρ*(1-grid ρ ε j)/2):ℝ):ℂ)*ζ

lemma rad_domain {ζ:ℂ}(hζ:‖ζ‖=1){ρ ε:ℝ}(hρ:0<ρ)(hρ1:ρ≤1/2)(hε:0<ε)(hε1:ε≤1)
    (j:ℕ){s:ℂ}(hs:s∈ball (0:ℂ) 1):rad ζ ρ ε j s∈ball (0:ℂ) 1∧rad ζ ρ ε j s≠0:=by
  let r:=grid ρ ε j
  have hr0:ρ≤r:=grid_ge hρ hρ1 hε1 j
  have hr1:r<1:=grid_lt hε j
  have hR:0<ρ*(1-r)/2:=by positivity
  have hs':‖s‖<1:=mem_ball_zero_iff.1 hs
  have hN:‖(r:ℂ)*ζ‖=r:=by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith),hζ,mul_one]
  have hN':‖((ρ*(1-r)/2:ℝ):ℂ)*s‖≤ρ*(1-r)/2:=by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right hR.le hs'.le
  constructor
  · apply mem_ball_zero_iff.2
    calc _≤‖(r:ℂ)*ζ‖+‖((ρ*(1-r)/2:ℝ):ℂ)*s‖:=norm_add_le _ _
      _≤r+ρ*(1-r)/2:=by rw [hN];linarith
      _<1:=by nlinarith [mul_pos (show 0<1-r by linarith) (show 0<1-ρ/2 by linarith)]
  · intro h
    have he:(r:ℂ)*ζ= -(((ρ*(1-r)/2:ℝ):ℂ)*s):=eq_neg_of_add_eq_zero_left h
    have hEq:=congrArg norm he
    rw [norm_neg,hN] at hEq
    have hcontra:r≤ρ*(1-r)/2:=hEq.le.trans hN'
    nlinarith [mul_nonneg hρ.le (show 0≤r by linarith)]

lemma time_norm {ζ:ℂ}(hζ:‖ζ‖=1){ρ ε:ℝ}(hρ:0<ρ)(hρ1:ρ≤1/2)(hε:0<ε)(j:ℕ):‖time ζ ρ ε j‖≤1/2:=by
  have hR:0<ρ*(1-grid ρ ε j)/2:=by have hj:=grid_lt (ρ:=ρ) hε j;positivity
  rw [time,norm_mul,Complex.norm_real,Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 (grid_mono hρ hρ1 j)) hR.le),hζ,mul_one,div_le_iff₀ hR]
  have h:=grid_step hρ hρ1 hε j
  linarith

lemma rad_endpoint {ζ:ℂ}{ρ ε:ℝ}(hρ:0<ρ)(hε:0<ε)(j:ℕ):rad ζ ρ ε j (time ζ ρ ε j)=rad ζ ρ ε (j+1) 0:=by
  have hR:0<ρ*(1-grid ρ ε j)/2:=by have hj:=grid_lt (ρ:=ρ) hε j;positivity
  unfold rad time
  rw [mul_zero,add_zero,←mul_assoc,←Complex.ofReal_mul,mul_div_cancel₀ _ hR.ne',←add_mul,←Complex.ofReal_add]
  ring

def last (ζ:ℂ)(ε:ℝ)(s:ℂ):ℂ:=((1-ε/16:ℝ):ℂ)*ζ+((ε/4:ℝ):ℂ)*s

lemma last_domain {ζ:ℂ}(hζ:‖ζ‖=1){ε:ℝ}(hε:0<ε)(hε1:ε≤1){s:ℂ}(hs:s∈ball (0:ℂ) 1):
    last ζ ε s∈ball ζ ε∧last ζ ε s≠0:=by
  have hA:‖((1-ε/16:ℝ):ℂ)*ζ‖=1-ε/16:=by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith),hζ,mul_one]
  have hB:‖((ε/4:ℝ):ℂ)*s‖≤ε/4:=by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)];exact mul_le_of_le_one_right (by positivity) (mem_ball_zero_iff.1 hs).le
  constructor
  · rw [mem_ball,dist_eq_norm,last,show ((1-ε/16:ℝ):ℂ)*ζ+((ε/4:ℝ):ℂ)*s-ζ=((-ε/16:ℝ):ℂ)*ζ+((ε/4:ℝ):ℂ)*s by push_cast;ring]
    calc _≤‖((-ε/16:ℝ):ℂ)*ζ‖+‖((ε/4:ℝ):ℂ)*s‖:=norm_add_le _ _
      _≤ε/16+ε/4:=by rw [norm_mul,Complex.norm_real,Real.norm_of_nonpos (by linarith),hζ,mul_one];linarith
      _<ε:=by linarith
  · intro he
    have h:=congrArg norm (eq_neg_of_add_eq_zero_left he)
    rw [norm_neg,hA] at h
    linarith

end GeneralMultibrot.ActualContainRadialSteps
