/-
Private GeneralMultibrot research development.
Degree-d height/depth reduction for the actual hard sibling barrier.
Adapted elementary scalar/profile-to-topology reductions from pinned
Kurik MLC/Crossing.lean, Apache-2.0, commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296.
The actual dynamical profile theorems remain explicit hypotheses.
-/
module
public import GeneralMultibrot.UnboundedHardBarrierCore

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedHardBarrierProfiles
open UnboundedParameterChart UnboundedHardStripCrossing UnboundedHardBarrierCore
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualDynamicalSectorSeparation (extendLanding)
set_option maxHeartbeats 1500000

/-- True degree-d scaled parameter height at normalized depth s. -/
noncomputable def height (d n : ℕ) (s : ℝ) : ℝ := (d:ℝ)^(1-(n:ℝ)*s)
noncomputable def depthPoint {d : ℕ} (n : ℕ) (E : ExteriorData d) (θ s : ℝ) : ℂ :=
  parameterStrip E (height d n s,θ)

theorem height_pos {d n : ℕ} (hd : 2≤d) (s : ℝ) : 0<height d n s := by
  dsimp [height]
  have h : 0<(d:ℝ) := Nat.cast_pos.2 (by omega)
  positivity

theorem exists_depth {d n : ℕ} (hd : 2≤d) (hn : 0<n) {G : ℝ} (hG : 0<G) :
    ∃ s : ℝ,height d n s=G := by
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.2 (by omega)
  have hd1 : (d:ℝ)≠1 := by exact_mod_cast (show d≠1 by omega)
  have hn' : (n:ℝ)≠0 := Nat.cast_ne_zero.2 hn.ne'
  refine ⟨(1-Real.logb (d:ℝ) G)/(n:ℝ),?_⟩
  unfold height
  rw [mul_div_cancel₀ _ hn',sub_sub_cancel]
  exact Real.rpow_logb hd0 hd1 hG

theorem height_le_iff {d n : ℕ} (hd : 2≤d) (hn : 0<n) {s s' : ℝ} :
    height d n s≤height d n s'↔s'≤s := by
  have hd1 : 1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
  have hn' : 0<(n:ℝ) := Nat.cast_pos.2 hn
  unfold height
  rw [Real.rpow_le_rpow_left_iff hd1,sub_le_sub_iff_left,mul_le_mul_iff_right₀ hn']

/-- Exact Green value at the genuine degree-d parameter ray. -/
theorem depthPoint_green {d n : ℕ} (hd : 2≤d) (E : ExteriorData d) (θ s : ℝ) :
    greenPotential d (depthPoint n E θ s) 0=(d:ℝ)^ (-(n:ℝ)*s) := by
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.2 (by omega)
  have he := parameterStrip_potential E (q:=(height d n s,θ)) (height_pos hd s)
  change (d:ℝ)*greenPotential d (depthPoint n E θ s) 0=height d n s at he
  apply mul_left_cancel₀ hd0.ne'
  rw [he,height,sub_eq_add_neg,Real.rpow_add hd0,Real.rpow_one]
  congr 2
  ring

/-- Green profile implies the actual depth lower bound at a vertical
cut near Re T=q. This is the degree-d version of source §22(d),
using J=floor(q/2), and only the named finite-depth Green estimate. -/
theorem depth_lower_from_green {d n q J₀ : ℕ} (hd : 2≤d) (hn : 0<n)
    (hq : (100:ℝ)≤(q:ℝ)) (hJ₀ : J₀≤q/2)
    {P : ℂ→ℂ} (E : ExteriorData d) {C : ℝ} (hC : 1≤C)
    (hCq : Real.logb (d:ℝ) C≤(q:ℝ)/100)
    (hGreen : ∀ J : ℕ,J₀≤J→∀ v : ℂ,‖(J:ℂ)*v‖≤3*Real.pi/2 →
      greenPotential d (P (Complex.exp v)) 0≤C*(d:ℝ)^(-((J:ℝ)*(n:ℝ)))) :
    ∀ (z : ℂ) (θ s : ℝ),9/10*(q:ℝ)≤z.re→coord P z=depthPoint n E θ s→(q:ℝ)/3≤s := by
  intro z θ s hz he
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.2 (by omega)
  have hd1 : 1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
  have hdne : (d:ℝ)≠1 := hd1.ne'
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast hn
  have hCp : 0<C := zero_lt_one.trans_le hC
  have hzn : 9/10*(q:ℝ)≤‖z‖ := hz.trans (Complex.re_le_norm _)
  have hzp : 0<‖z‖ := (by positivity : 0<(9/10:ℝ)*(q:ℝ)).trans_le hzn
  have hJ1 : ((q/2:ℕ):ℝ)≤(q:ℝ)/2 := Nat.cast_div_le
  have hJ2 : (q:ℝ)/2-1≤((q/2:ℕ):ℝ) := by
    have h : (q:ℝ)≤2*((q/2:ℕ):ℝ)+1 := by exact_mod_cast (show q≤2*(q/2)+1 by omega)
    linarith
  have hV : ‖((q/2:ℕ):ℂ)*T z‖≤3*Real.pi/2 := by
    rw [norm_mul,Complex.norm_natCast,T_norm,← mul_div_assoc]
    apply (div_le_iff₀ hzp).2
    calc
      _≤((q:ℝ)/2)*(2*Real.pi) := mul_le_mul_of_nonneg_right hJ1 (by positivity)
      _=Real.pi*(q:ℝ) := by ring
      _≤Real.pi*(3/2*‖z‖) := mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
      _=_ := by ring
  have h2 := hGreen (q/2) hJ₀ (T z) hV
  change greenPotential d (coord P z) 0≤_ at h2
  rw [he,depthPoint_green hd E] at h2
  have h4 : C*(d:ℝ)^(-(((q/2:ℕ):ℝ)*(n:ℝ))) =
      (d:ℝ)^(Real.logb (d:ℝ) C-((q/2:ℕ):ℝ)*(n:ℝ)) := by
    rw [sub_eq_add_neg,Real.rpow_add hd0,Real.rpow_logb hd0 hdne hCp]
  rw [h4,Real.rpow_le_rpow_left_iff hd1] at h2
  have hl0 : 0≤Real.logb (d:ℝ) C := Real.logb_nonneg hd1 hC
  have h5 : (n:ℝ)*(((q/2:ℕ):ℝ)-Real.logb (d:ℝ) C-s)≤0 := by
    nlinarith [mul_nonneg hl0 (sub_nonneg.2 hn1)]
  have h6 : ((q/2:ℕ):ℝ)-Real.logb (d:ℝ) C-s≤0 := by
    by_contra! h
    exact (not_le_of_gt (mul_pos (zero_lt_one.trans_le hn1) h)) h5
  linarith

/-- Reciprocal coordinate is injective in the full far annulus,
including negative-real root-ray profiles. -/
theorem coord_injective_full_far {P : ℂ→ℂ} {r A : ℝ} (hr : 0<r) (hA : 0<A)
    (hSmall : 2*Real.pi/A≤min (r/4) (1/2))
    (hInj : InjOn P (ball (1:ℂ) r)) :
    InjOn (coord P) {z : ℂ|A≤‖z‖} ∧
      (∀ z : ℂ,A≤‖z‖→coord P z≠P 1) := by
  let V := {z : ℂ|A≤‖z‖}
  have hN (z : ℂ) (hz : z∈V) : 0<‖z‖ := hA.trans_le hz
  have hTn (z : ℂ) (hz : z∈V) : ‖T z‖≤min (r/4) (1/2) := by
    rw [T_norm]
    exact (div_le_div_of_nonneg_left (by positivity) hA hz).trans hSmall
  have hTm (z : ℂ) (hz : z∈V) : Complex.exp (T z)∈ball (1:ℂ) r := by
    have h := hTn z hz
    have h' := Complex.norm_exp_sub_one_le (h.trans ((min_le_right _ _).trans (by norm_num)))
    exact mem_ball_iff_norm.2 (by linarith [h.trans (min_le_left _ _)])
  have hlog : ∀ u∈V,Complex.log (Complex.exp (T u))=T u := by
    intro u hu
    have hb := (Complex.abs_im_le_norm _).trans ((hTn u hu).trans (min_le_right _ _))
    exact Complex.log_exp (by linarith [neg_le_abs (T u).im,Real.pi_gt_three]) (by linarith [le_abs_self (T u).im,Real.pi_gt_three])
  refine ⟨?_,?_⟩
  · intro z hz w hw he
    have h := hInj (hTm z hz) (hTm w hw) he
    have he' := congrArg Complex.log h
    rw [hlog z hz,hlog w hw] at he'
    have hLast := congrArg T he'
    rw [T_twice (norm_pos_iff.1 (hN z hz)),T_twice (norm_pos_iff.1 (hN w hw))] at hLast
    exact hLast
  · intro z hz he
    have he' := hInj (hTm z hz) (mem_ball_self hr) he
    have h := congrArg Complex.log he'
    rw [hlog z hz,Complex.log_one] at h
    have ht := congrArg T h
    rw [T_twice (norm_pos_iff.1 (hN z hz))] at ht
    have hT0 : T 0=0 := by simp [T]
    rw [hT0] at ht
    exact (norm_pos_iff.1 (hN z hz)) ht

/-- Localized inputs for the actual barrier, obtained from the two
true root-ray profiles and the finite-depth Green bound. The
negative root-ray branch is ruled out via the full far annulus
injectivity, not by assuming it misses the rectangle by topology. -/
theorem actual_root_ray_profile_reduction {d n q J₀ : ℕ}
    (hd : 2≤d) (hn : 0<n) (hq : (100:ℝ)≤(q:ℝ)) (hJ₀ : J₀≤q/2)
    (E : ExteriorData d) {P : ℂ→ℂ} {A U H C : ℝ}
    (hA : 0<A) (hAq : A≤(q:ℝ)/2) (hU : 0≤U) (hUq : U≤(q:ℝ)/100)
    (hH : 0≤H) (hC : 1≤C) (hCq : Real.logb (d:ℝ) C≤(q:ℝ)/100)
    {θ₀ θ₁ : ℝ}
    (hInj : InjOn (coord P) {z : ℂ|A≤‖z‖})
    (hNoRoot : ∀ z : ℂ,A≤‖z‖→coord P z≠P 1)
    (hGreen : ∀ J : ℕ,J₀≤J→∀ v : ℂ,‖(J:ℂ)*v‖≤3*Real.pi/2 →
      greenPotential d (P (Complex.exp v)) 0≤C*(d:ℝ)^(-((J:ℝ)*(n:ℝ))))
    (hStrip : ∀ z : ℂ,A≤‖z‖→coord P z∉multibrotSet d→0≤z.im ∧ z.im≤H)
    (hRay₀ : ∀ s : ℝ,(q:ℝ)/3≤s→∃ z : ℂ,A≤‖z‖∧coord P z=depthPoint n E θ₀ s ∧ ‖z-(s:ℂ)‖≤U)
    (hRay₁ : ∀ s : ℝ,(q:ℝ)/3≤s→∃ z : ℂ,A≤‖z‖∧coord P z=depthPoint n E θ₁ s ∧ ‖z+(s:ℂ)‖≤s/2) :
    let Rect := Icc ((q:ℝ)/2) (2*q) ×ℂ Icc (-1) (H+1)
    let G₀ := height d n ((q:ℝ)-4)
    let Glo := height d n ((q:ℝ)+(q:ℝ)/10)
    let Ghi := height d n ((q:ℝ)-(q:ℝ)/10)
    G₀∈Icc Glo Ghi ∧
      (∀ G∈Icc Glo Ghi,∃ z∈Rect,coord P z=parameterStrip E (G,θ₀)) ∧
      (∀ z₀∈Rect,coord P z₀=parameterStrip E (G₀,θ₀) →
        ∀ y∈Icc (-1:ℝ) (H+1),
        coord P ⟨z₀.re,y⟩∈actualClosedParameterRay E θ₀ (P 1)∪actualClosedParameterRay E θ₁ (P 1) →
        ∃ G∈Icc Glo Ghi,coord P ⟨z₀.re,y⟩=parameterStrip E (G,θ₀)) := by
  dsimp only
  let Rect := Icc ((q:ℝ)/2) (2*q) ×ℂ Icc (-1) (H+1)
  let G₀ := height d n ((q:ℝ)-4)
  let Glo := height d n ((q:ℝ)+(q:ℝ)/10)
  let Ghi := height d n ((q:ℝ)-(q:ℝ)/10)
  have hG₀ : G₀∈Icc Glo Ghi :=
    ⟨(height_le_iff hd hn).2 (by linarith),(height_le_iff hd hn).2 (by linarith)⟩
  have hfar : ∀ z∈Rect,A≤‖z‖ := fun z hz=>hAq.trans (hz.1.1.trans (Complex.re_le_norm _))
  refine ⟨hG₀,?_,?_⟩
  · intro G hG
    have hp : 0<G := (height_pos hd _).trans_le hG.1
    obtain ⟨s,hs⟩ := exists_depth hd hn hp
    have hDs : (q:ℝ)-(q:ℝ)/10≤s ∧ s≤(q:ℝ)+(q:ℝ)/10 := by
      exact ⟨(height_le_iff hd hn).1 (hs ▸ hG.2),(height_le_iff hd hn).1 (hs ▸ hG.1)⟩
    obtain ⟨z,hz,hcoord,hnear⟩ := hRay₀ s (by linarith [hDs.1])
    have hRe := abs_le.1 ((Complex.abs_re_le_norm (z-(s:ℂ))).trans hnear)
    rw [Complex.sub_re,Complex.ofReal_re] at hRe
    have hIm := hStrip z hz (by rw [hcoord]; exact parameterStrip_outside E (height_pos hd s))
    exact ⟨z,⟨⟨by linarith [hDs.1,hRe.1],by linarith [hDs.2,hRe.2]⟩,by linarith [hIm.1],by linarith [hIm.2]⟩,
      by simpa [depthPoint,hs] using hcoord⟩
  · intro z₀ hz₀ hcoord₀ y hy hcut
    obtain ⟨z',hz',he',hnear'⟩ := hRay₀ ((q:ℝ)-4) (by linarith)
    have hze := hInj hz' (hfar z₀ hz₀) (he'.trans hcoord₀.symm)
    rw [hze] at hnear'
    have hRe₀ := abs_le.1 ((Complex.abs_re_le_norm _).trans hnear')
    rw [Complex.sub_re,Complex.ofReal_re] at hRe₀
    let z : ℂ := ⟨z₀.re,y⟩
    have hzR : z∈Rect := ⟨hz₀.1,hy⟩
    have hzfar := hfar z hzR
    have hRe : 9/10*(q:ℝ)≤z.re := by change 9/10*(q:ℝ)≤z₀.re;linarith [hRe₀.1]
    have hCase {θ : ℝ} (hθ : coord P z∈actualClosedParameterRay E θ (P 1)) :
        ∃ s : ℝ,(q:ℝ)/3≤s ∧ coord P z=depthPoint n E θ s := by
      obtain ⟨G,hG,hEq⟩ := hθ
      rcases hG.eq_or_lt with hh|hh
      · subst G
        exact False.elim (hNoRoot z hzfar (by simpa [completedParameterRay,extendLanding] using hEq.symm))
      · obtain ⟨s,hs⟩ := exists_depth hd hn hh
        rw [completedParameterRay,extendLanding,if_pos hh,← hs] at hEq
        have hDepth := depth_lower_from_green hd hn hq hJ₀ E hC hCq hGreen z θ s hRe hEq.symm
        exact ⟨s,hDepth,hEq.symm⟩
    rcases hcut with h₀|h₁
    · obtain ⟨s,hs,he⟩ := hCase h₀
      obtain ⟨z',hz',he',hnear'⟩ := hRay₀ s hs
      have hEq := hInj hz' hzfar (he'.trans he.symm)
      rw [hEq] at hnear'
      have hRe' := abs_le.1 ((Complex.abs_re_le_norm (z-(s:ℂ))).trans hnear')
      rw [Complex.sub_re,Complex.ofReal_re] at hRe'
      change -U≤z₀.re-s ∧ z₀.re-s≤U at hRe'
      have hDs : (q:ℝ)-(q:ℝ)/10≤s ∧ s≤(q:ℝ)+(q:ℝ)/10 := by constructor <;> linarith [hRe₀.1,hRe₀.2,hRe'.1,hRe'.2]
      exact ⟨height d n s,⟨(height_le_iff hd hn).2 hDs.2,(height_le_iff hd hn).2 hDs.1⟩,he⟩
    · obtain ⟨s,hs,he⟩ := hCase h₁
      obtain ⟨z',hz',he',hnear'⟩ := hRay₁ s hs
      have hEq := hInj hz' hzfar (he'.trans he.symm)
      rw [hEq] at hnear'
      have hRe' := abs_le.1 ((Complex.abs_re_le_norm (z+(s:ℂ))).trans hnear')
      rw [Complex.add_re,Complex.ofReal_re] at hRe'
      exfalso
      linarith [hRe'.2]

end GeneralMultibrot.UnboundedHardBarrierProfiles
