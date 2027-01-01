/- Uniform control of true interior Riemann coordinates under a half-time
   exterior-preserving holomorphic motion. No extension of the Riemann map to
   the Fatou boundary is used. -/
module
public import GeneralMultibrot.ActualMotionClosedObstacle
public import GeneralMultibrot.CenterBasinChart
public import GeneralMultibrot.UnboundedKoebeGrowth
@[expose] public section
noncomputable section
open Set Function Filter Topology Metric Complex
open scoped Real
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 2000000

theorem basinDisc_univ {U:Set ℂ} {z:ℂ} (B:BasinDisc U z) : Univ U B.ψ := by
  refine ⟨B.ψholo,B.ψbij.mapsTo,?_,?_⟩
  · exact fun z hz => ProperExterior.deriv_ne_zero_of_injOn isOpen_ball B.ψholo B.ψbij.injOn hz
  · intro f hf hfm a ha b hb he
    refine ⟨B.φ∘f,B.normφ.differentiableOn.comp hf hfm,
      B.normφ.mapsTo.comp hfm,fun x hx=>B.inv.2 (hfm hx),?_⟩
    change B.φ (f a)=b
    rw [←he]
    exact B.inv.1 hb

theorem basinDisc_half_bounds {U:Set ℂ} {w:ℂ} (B:BasinDisc U w)
    (hU:Uᶜ.Nonempty) :
    let R:=‖deriv B.ψ 0‖
    0<R ∧ (∀ z∈closedBall (0:ℂ) (1/2),R/64≤ infDist (B.ψ z) Uᶜ) ∧
      ∀ x∈closedBall (0:ℂ) (1/2),∀ y∈closedBall (0:ℂ) (1/2),
        ‖B.ψ y-B.ψ x‖≤12*R*‖y-x‖ := by
  let R:=‖deriv B.ψ 0‖
  have hR:0<R:=norm_pos_iff.2 ((basinDisc_univ B).deriv_ne 0 (mem_ball_self one_pos))
  have hSmall : closedBall (0:ℂ) (1/2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hD : ∀ z∈closedBall (0:ℂ) (1/2),R/8≤‖deriv B.ψ z‖∧‖deriv B.ψ z‖≤12*R := by
    intro z hz
    have hz0:‖z‖≤1/2:=mem_closedBall_zero_iff.1 hz
    obtain ⟨h1,h2⟩:=UnboundedKoebeGrowth.distortion B.ψholo B.ψbij.injOn
      (mem_ball_zero_iff.1 (hSmall hz))
    change ‖deriv B.ψ z‖ ≤ R*(1+‖z‖)/(1-‖z‖)^3 at h1
    change R*(1-‖z‖)/(1+‖z‖)^3 ≤ ‖deriv B.ψ z‖ at h2
    have hden1:0<(1-‖z‖)^3:=pow_pos (by linarith) _
    have hden2:0<(1+‖z‖)^3:=by positivity
    have hcube1:(1/8:ℝ)≤(1-‖z‖)^3:=by
      have h:=pow_le_pow_left₀ (by norm_num : 0≤(1/2:ℝ)) (show (1/2:ℝ)≤1-‖z‖ by linarith) 3
      norm_num at h ⊢; exact h
    have hcube2:(1+‖z‖)^3≤(27/8:ℝ):=by
      have h:=pow_le_pow_left₀ (by positivity : 0≤1+‖z‖) (show 1+‖z‖≤(3/2:ℝ) by linarith) 3
      norm_num at h ⊢; exact h
    have h3: R/8 ≤ R*(1-‖z‖)/(1+‖z‖)^3 := by
      apply (le_div_iff₀ hden2).2
      nlinarith [mul_nonneg hR.le (show 0≤1/2-‖z‖ by linarith),
        mul_nonneg hR.le (sub_nonneg.mpr hcube2)]
    have h4: R*(1+‖z‖)/(1-‖z‖)^3 ≤ 12*R := by
      apply (div_le_iff₀ hden1).2
      nlinarith [mul_nonneg hR.le (show 0≤1/2-‖z‖ by linarith),
        mul_nonneg hR.le (sub_nonneg.mpr hcube1)]
    exact ⟨h3.trans h2,h1.trans h4⟩
  refine ⟨hR,?_,?_⟩
  · intro z hz
    have hdom:ball z (1/2:ℝ)⊆ball (0:ℂ) 1:=by
      intro x hx
      have hzx:=mem_ball_iff_norm.1 hx
      have hzz:=mem_closedBall_zero_iff.1 hz
      apply mem_ball_zero_iff.2
      have :=norm_add_le (x-z) z
      rw [sub_add_cancel] at this
      linarith
    have hq:=KoebeQuarter.quarter' (show 0<(1/2:ℝ) by norm_num)
      (B.ψholo.mono hdom) (B.ψbij.injOn.mono hdom)
    have hsub:ball (B.ψ z) (R/64)⊆U:=by
      intro x hx
      have hx' : x∈ball (B.ψ z) (1/2*‖deriv B.ψ z‖/4):=
        ball_subset_ball (by linarith [(hD z hz).1]) hx
      obtain ⟨y,hy,rfl⟩:=hq hx'
      exact B.ψbij.mapsTo (hdom hy)
    refine (le_infDist hU).2 fun x hx=>?_ 
    by_contra! hn
    exact hx (hsub (by rwa [mem_ball,dist_comm]))
  · intro x hx y hy
    exact (convex_closedBall (0:ℂ) (1/2)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz=>(B.ψholo.differentiableAt (isOpen_ball.mem_nhds (hSmall hz))))
      (fun z hz=>(hD z hz).2) hx hy

theorem actual_motion_basin_half_radius :
    ∃ C:ℝ,0<C∧∀ (M:GeneralMultibrot.Slod.Motion) (s:ℂ),‖s‖≤1/2→
      ∀ {U V:Set ℂ} {z w:ℂ}, IsOpen U→Uᶜ.Nonempty→
      ∀ (B:BasinDisc U z) (D:BasinDisc V w),
      M.H s '' U=V→M.H s z=w→
      ∀ u:ℂ,‖u‖≤1/2→dd 0 (D.φ (M.H s (B.ψ u)))≤C := by
  obtain ⟨δ,hδ,hδ1,hPass⟩:=actual_motion_subdivided_passage_closed
  obtain ⟨N,hN⟩:=exists_nat_gt (768/δ)
  have hNpos:0<N:=by
    exact_mod_cast (show 0<(N:ℝ) by linarith [div_pos (by norm_num : (0:ℝ)<768) hδ])
  have hNR:0<(N:ℝ):=by exact_mod_cast hNpos
  refine ⟨(N:ℝ)*Real.log 3,by positivity,?_⟩
  intro M s hs U V z w hU hUn B D hMV hzw u hu
  have hComp:(M.H s '' Uᶜ)ᶜ=V:=by
    rw [Set.image_compl_eq (M.H s).bijective,hMV,compl_compl]
  have hQ:Univ (M.H s '' Uᶜ)ᶜ D.ψ:=hComp.symm ▸ basinDisc_univ D
  obtain ⟨hR,hDist,hL⟩:=basinDisc_half_bounds B hUn
  let R:=‖deriv B.ψ 0‖
  let a:ℕ→ℝ:=fun i=>(min i N:ℕ)/(N:ℝ)
  have ha (i:ℕ):0≤a i∧a i≤1:=by
    constructor
    · dsimp [a]; positivity
    · dsimp [a]; exact (div_le_one hNR).2 (by exact_mod_cast min_le_right i N)
  have ha0:a 0=0:=by simp [a]
  have haN:a N=1:=by simp [a,hNR.ne']
  have had (i:ℕ):0≤a (i+1)-a i∧a (i+1)-a i≤1/(N:ℝ):=by
    have h0:((min i N:ℕ):ℝ)≤((min (i+1) N:ℕ):ℝ):=by exact_mod_cast min_le_min_right N (Nat.le_succ i)
    have h1:((min (i+1) N:ℕ):ℝ)≤((min i N:ℕ):ℝ)+1:=by exact_mod_cast (show min (i+1) N≤min i N+1 by omega)
    dsimp [a]
    rw [←sub_div]
    constructor
    · exact div_nonneg (sub_nonneg.mpr h0) hNR.le
    · exact div_le_div_of_nonneg_right (by linarith) hNR.le
  let v:ℕ→unitInterval→ℂ:=fun i t => (((a i+(a (i+1)-a i)*(t:ℝ)):ℝ):ℂ)*u
  have hv (i:ℕ) (t:unitInterval):v i t∈closedBall (0:ℂ) (1/2):=by
    have hp:0≤a i+(a (i+1)-a i)*(t:ℝ):=by
      nlinarith [(ha i).1,(had i).1,t.property.1]
    have hq:a i+(a (i+1)-a i)*(t:ℝ)≤1:=by
      nlinarith [(ha (i+1)).2,(had i).1,t.property.2]
    rw [mem_closedBall_zero_iff]
    dsimp only [v]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_right hq (norm_nonneg _)).trans (by simpa using hu)
  have hv0 (i:ℕ):v i 0=(a i:ℂ)*u:=by simp [v]
  have hv1 (i:ℕ):v i 1=(a (i+1):ℂ)*u:=by simp [v]
  have hvd (i:ℕ) (t:unitInterval):‖v i t-v i 0‖≤1/(N:ℝ):=by
    rw [hv0]
    dsimp only [v]
    rw [←sub_mul,←Complex.ofReal_sub]
    have hEq:a i+(a (i+1)-a i)*(t:ℝ)-a i=(a (i+1)-a i)*(t:ℝ):=by ring
    rw [hEq,norm_mul,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (had i).1 t.property.1)]
    have hh:=mul_le_mul_of_nonneg_left t.property.2 (had i).1
    have hhh: (a (i+1)-a i)*(t:ℝ)≤1/(N:ℝ):=(by simpa using hh : _≤a (i+1)-a i).trans (had i).2
    calc _≤(a (i+1)-a i)*(t:ℝ)*1:=mul_le_mul_of_nonneg_left (hu.trans (by norm_num))
          (mul_nonneg (had i).1 t.property.1)
         _≤_:=by simpa using hhh
  have hvc (i:ℕ):Continuous (v i):=by dsimp [v];fun_prop
  let c:ℕ→unitInterval→ℂ:=fun i t=>B.ψ (v i t)
  have hc (i:ℕ):Continuous (c i):=
    B.ψholo.continuousOn.comp_continuous (hvc i) (fun t =>closedBall_subset_ball (by norm_num) (hv i t))
  have hcJ (i:ℕ):c i 1=c (i+1) 0:=by dsimp [c];rw [hv1,hv0]
  have hcA (i:ℕ):c i 0∉Uᶜ:=by
    exact not_not_intro (B.ψbij.mapsTo (closedBall_subset_ball (by norm_num) (hv i 0)))
  have hcsmall (i:ℕ) (t:unitInterval):‖c i t-c i 0‖≤δ*infDist (c i 0) Uᶜ:=by
    have hδN:12/(N:ℝ)≤δ/64:=by
      have hh:768<(N:ℝ)*δ:=(div_lt_iff₀ hδ).1 hN
      apply (div_le_iff₀ hNR).2
      nlinarith
    calc ‖c i t-c i 0‖≤12*R*‖v i t-v i 0‖:=hL _ (hv i 0) _ (hv i t)
      _≤12*R*(1/(N:ℝ)):=mul_le_mul_of_nonneg_left (hvd i t) (by positivity)
      _=R*(12/(N:ℝ)):=by ring
      _≤R*(δ/64):=mul_le_mul_of_nonneg_left hδN hR.le
      _=δ*(R/64):=by ring
      _≤_:=mul_le_mul_of_nonneg_left (hDist _ (hv i 0)) hδ.le
  have hc00:c 0 0=z:=by dsimp [c];rw [hv0,ha0,Complex.ofReal_zero,zero_mul,B.ψ0]
  have hcN:c N 0=B.ψ u:=by dsimp [c];rw [hv0,haN,Complex.ofReal_one,one_mul]
  obtain ⟨x,l,hx0,hx,hl,hb⟩:=hPass M Uᶜ hU.isClosed_compl hUn s hs D.ψ hQ
    c hc hcA hcJ hcsmall 0 (by norm_num) (by rw [D.ψ0,hc00,hzw])
  have hzN:x N=D.φ (M.H s (B.ψ u)):=by
    have h:= (hx N).2
    rw [hcN] at h
    rw [←h]
    exact (D.inv.1 (mem_ball_zero_iff.2 (hx N).1)).symm
  rw [←hzN]
  exact hb N
end GeneralMultibrot.ActualMotionQuasisymmetry
