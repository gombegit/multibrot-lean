/-
Actual external periodic ray enters the repelling direction of its
multiplier-one return. This is obtained by applying the checked local
reciprocal translation to the entire continuous ray and summing backwards
uniformly across a compact fundamental real interval.
-/
module
public import GeneralMultibrot.ActualCoLandingPeriod
public import GeneralMultibrot.ParabolicPetal
public import GeneralMultibrot.SatelliteMultiplicityComplete

@[expose] public section
open Set Filter Topology Metric Complex Function Polynomial
open scoped Real
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ParabolicPetal

namespace GeneralMultibrot.ActualParabolicRayDirection
set_option maxHeartbeats 1000000

/-- A continuous real function which increases by at least δ under a fixed
positive translation throughout a negative tail tends to −∞ at −∞. -/
theorem tendsto_atBot_of_backward_translation {f : ℝ→ℝ} (hf : Continuous f)
    {T S δ : ℝ} (hT : 0<T) (hδ : 0<δ)
    (hStep : ∀ s≤S,f s+δ≤f (s+T)) : Tendsto f atBot atBot := by
  have hIter (s : ℝ) (n : ℕ) (hs : s+(n:ℝ)*T≤S+T) :
      f s+(n:ℝ)*δ≤f (s+(n:ℝ)*T) := by
    induction n with
    | zero=>simp
    | succ n ih=>
      have he : s+(n:ℝ)*T≤S := by push_cast at hs; nlinarith
      have hI := ih (by linarith)
      have hS := hStep _ he
      have hE : s+((n+1:ℕ):ℝ)*T=(s+(n:ℝ)*T)+T := by push_cast;ring
      rw [hE]
      push_cast
      linarith
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc S (S+T)).Nonempty from ⟨S,le_rfl,by linarith⟩) hf.continuousOn
  have hBound (s : ℝ) (hs : s≤S) : f s≤f m := by
    let n := ⌈(S-s)/T⌉₊
    have hq : 0≤(S-s)/T := div_nonneg (sub_nonneg.2 hs) hT.le
    have hn1 : (S-s)/T≤(n:ℝ) := Nat.le_ceil _
    have hn2 : (n:ℝ)<(S-s)/T+1 := Nat.ceil_lt_add_one hq
    have hL : S≤s+(n:ℝ)*T := by have h := (div_le_iff₀ hT).1 hn1;linarith
    have hU : s+(n:ℝ)*T≤S+T := by
      have h := mul_lt_mul_of_pos_right hn2 hT
      rw [add_mul,div_mul_cancel₀ _ hT.ne',one_mul] at h
      linarith
    have hV := hIter s n hU
    have hV' := hmax ⟨hL,hU⟩
    change f (s+(n:ℝ)*T)≤f m at hV'
    nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n) hδ.le]
  apply Filter.tendsto_atBot.2
  intro B
  obtain ⟨n,hn⟩ := exists_nat_gt ((f m-B)/δ)
  have hn' := (div_lt_iff₀ hδ).1 hn
  filter_upwards [eventually_le_atBot (S-(n:ℝ)*T)] with s hs
  have hS : s+(n:ℝ)*T≤S := by linarith
  have h1 := hIter s n (by linarith)
  have h2 := hBound _ hS
  linarith

/-- Exact physical reciprocal coordinate of a parameter's periodic dynamical
ray in a genuine multiplier-one return chart tends to the negative real
direction. No repelling-petal existence theorem is postulated. -/
theorem actual_parabolic_ray_reciprocal_atBot {d N k : ℕ} (hd : 2≤d) (hN : 0<N)
    {c z : ℂ} (hc : c∈multibrotSet d) (hk : 0<k)
    {P : ℂ[X]} (hP0 : P.eval 0≠0)
    (hfac : ∀ w,orbitPoint d c (z+w) N=z+w+w^(k+1)*P.eval w)
    {θ : ℝ} (hθ : θ∈landingAngles d hd c z)
    (hper : (phaseAngle θ)^(d^N)=phaseAngle θ) :
    Tendsto (fun s=>((-1/((k:ℂ)*P.eval 0))/(pr d hd c θ s-z)^k).re) atBot atBot := by
  let R := pr d hd c θ
  let w : ℝ→ℂ := fun s=>R s-z
  let A : ℂ := -1/((k:ℂ)*P.eval 0)
  let W : ℂ→ℂ := fun u=>A/u^k
  let T := Real.log ((d:ℝ)^N)
  have hT : 0<T := Real.log_pos (one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hN.ne')
  have hL := hθ
  have hJ := landing_mem_boundary hd (globalChart d hd) hc (norm_phaseAngle θ) hL
  have hK : z∈filledJuliaSet d c := by
    have h := frontier_subset_closure hJ
    rwa [(isClosed_filledJuliaSet hd c).closure_eq] at h
  have hwne (s : ℝ) : w s≠0 := by
    intro he
    have hx : R s=z := sub_eq_zero.1 he
    have h : R s∈filledJuliaSet d c := by rw [hx];exact hK
    exact ray_not_mem_filledJulia hd (globalChart d hd) hc (norm_phaseAngle θ) (Real.exp_pos s) h
  have hwL : Tendsto w atBot (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall hwne)
    have h := hL.comp Real.tendsto_exp_atBot_nhdsGT
    have h' := h.sub_const z
    rw [sub_self] at h'
    exact h'
  have hwEq (s : ℝ) : w (s+T)=w s+(w s)^(k+1)*P.eval (w s) := by
    have h := map_iterate_ray hd (globalChart d hd) hc (norm_phaseAngle θ) (Real.exp_pos s) N
    rw [hper] at h
    have he : orbitPoint d c (R s) N=R (s+T) := by
      change (criticalIter d c)^[N] (rayPt _ c (phaseAngle θ) (Real.exp s))=
        rayPt _ c (phaseAngle θ) (Real.exp (s+T))
      rw [h,Real.exp_add,show Real.exp T=(d:ℝ)^N from Real.exp_log (by positivity),mul_comm]
    have h'' := hfac (w s)
    have hz : z+w s=R s := by dsimp [w];ring
    rw [hz,he] at h''
    change R (s+T)-z=w s+(w s)^(k+1)*P.eval (w s)
    dsimp [w] at h'' ⊢
    linear_combination h''
  have hLim := (parabolic_reciprocal_translation hk hP0).comp hwL
  let f : ℝ→ℝ := fun s=>(W (w s)).re
  have hf : Continuous f := Complex.continuous_re.comp
    (continuous_const.div (((continuous_pr hd hc θ).sub continuous_const).pow k)
      (fun s=>pow_ne_zero _ (hwne s)))
  have hDiff : ∀ᶠ s in atBot,(1/2:ℝ)<f (s+T)-f s := by
    have h := ((Complex.continuous_re.tendsto (1:ℂ)).comp hLim).eventually_const_lt
      (show (1/2:ℝ)<(1:ℂ).re by norm_num)
    filter_upwards [h] with s hs
    change (1/2:ℝ)<(W (w s+(w s)^(k+1)*P.eval (w s))-W (w s)).re at hs
    rw [← hwEq s,sub_re] at hs
    exact hs
  obtain ⟨S,hS⟩ := eventually_atBot.1 hDiff
  exact tendsto_atBot_of_backward_translation hf hT (by norm_num : 0<(1:ℝ)/2)
    (fun s hs=>by linarith [hS s hs])

/-- A periodic ray at an actual parabolic point is eventually in a
repelling sector of its genuine local return coefficient. -/
theorem actual_parabolic_ray_repelling_direction {d N k : ℕ} (hd : 2≤d) (hN : 0<N)
    {c z : ℂ} (hc : c∈multibrotSet d) (hk : 0<k)
    {P : ℂ[X]} (hP0 : P.eval 0≠0)
    (hfac : ∀ w,orbitPoint d c (z+w) N=z+w+w^(k+1)*P.eval w)
    {θ : ℝ} (hθ : θ∈landingAngles d hd c z)
    (hper : (phaseAngle θ)^(d^N)=phaseAngle θ) :
    ∀ᶠ s in atBot,0<(P.eval 0*(pr d hd c θ s-z)^k).re := by
  have h := (actual_parabolic_ray_reciprocal_atBot hd hN hc hk hP0 hfac hθ hper).eventually_lt_atBot 0
  filter_upwards [h] with s hs
  let a := P.eval 0*(pr d hd c θ s-z)^k
  have he : -1/((k:ℂ)*P.eval 0)/(pr d hd c θ s-z)^k=-(1/(k:ℂ))*a⁻¹ := by
    dsimp [a]
    rw [mul_inv_rev,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev,div_eq_mul_inv]
    ring
  rw [he] at hs
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  let r : ℝ := -1/(k:ℝ)
  have hr : r<0 := div_neg_of_neg_of_pos (by norm_num) hkR
  have hkI : -(1/(k:ℂ))=(r:ℂ) := by dsimp [r];push_cast;ring
  have hs' : ((r:ℂ)*a⁻¹).re<0 := by rw [← hkI];exact hs
  rw [Complex.re_ofReal_mul,Complex.inv_re] at hs'
  have ha : 0<a.re/Complex.normSq a := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hr.le hn)) hs'
  change 0<a.re
  by_contra! hn
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn (Complex.normSq_nonneg _))) ha

end GeneralMultibrot.ActualParabolicRayDirection
