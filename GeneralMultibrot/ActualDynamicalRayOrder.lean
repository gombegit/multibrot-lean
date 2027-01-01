/-
Physical logarithmic lifts of actual degree-d external rays, normalized
at infinity. Degree-free lift comparison adapted from Kaarel Kurik
mandelbrot-mlc, 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
MLC/MilSF.lean (Apache-2.0); actual chart/escaping estimates and
dynamical normalization here use the checked general-degree constructions.
-/
module
public import GeneralMultibrot.ActualArcOrderCore
public import GeneralMultibrot.ActualLandingPhasePeriod

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.BoettcherNearInfinity GeneralMultibrot.RationalRayLanding
open GeneralMultibrot.ArcOrder

namespace GeneralMultibrot.ActualDynamicalRayOrder
set_option maxHeartbeats 1000000

noncomputable def phaseAngle (θ : ℝ) : ℂ := exp ((2*π*θ:ℝ)*I)
theorem norm_phaseAngle (θ : ℝ) : ‖phaseAngle θ‖=1 := by
  rw [phaseAngle,norm_exp,re_ofReal_mul,I_re,mul_zero,Real.exp_zero]

theorem phaseAngle_add_int (θ : ℝ) (n : ℤ) : phaseAngle (θ+n)=phaseAngle θ := by
  rw [phaseAngle,phaseAngle,exp_eq_exp_iff_exists_int]
  refine ⟨n,?_⟩
  push_cast;ring

theorem phaseAngle_pow (θ : ℝ) (D : ℕ) : phaseAngle (D*θ)=phaseAngle θ^D := by
  rw [phaseAngle,phaseAngle,← exp_nat_mul]
  congr 1
  push_cast;ring

noncomputable def pr (d : ℕ) (hd : 2≤d) (c : ℂ) (θ s : ℝ) : ℂ :=
  rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle θ) (Real.exp s)

theorem pr_add_int {d : ℕ} (hd : 2≤d) (c : ℂ) (θ : ℝ) (n : ℤ) :
    pr d hd c (θ+n)=pr d hd c θ := by
  funext s
  rw [pr,pr,phaseAngle_add_int]

section
variable {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
include hd hc

theorem continuous_pr (θ : ℝ) : Continuous (pr d hd c θ) := by
  have h := continuousOn_ray hd (globalChart d hd) hc (norm_phaseAngle θ)
  exact continuousOn_univ.1 (h.comp Real.continuous_exp.continuousOn
    (fun s _=>Real.exp_pos s))

theorem pr_green (θ s : ℝ) : greenPotential d c (pr d hd c θ s)=Real.exp s :=
  ray_green hd (globalChart d hd) hc (norm_phaseAngle θ) (Real.exp_pos s)

theorem pr_phi (θ s : ℝ) : globalPhi d hd c (pr d hd c θ s)=
    exp ((Real.exp s:ℂ)+(2*π*θ:ℝ)*I) := by
  have h := ray_phi hd (globalChart d hd) hc (norm_phaseAngle θ) (Real.exp_pos s)
  rw [pr] 
  change globalPhi d hd c (rayPt _ c (phaseAngle θ) (Real.exp s))=_
  rw [show globalPhi d hd c (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle θ) (Real.exp s))=
    (Real.exp (Real.exp s):ℂ)*phaseAngle θ from h]
  rw [phaseAngle,exp_add,← ofReal_exp]

theorem pr_cobounded (θ : ℝ) : Tendsto (pr d hd c θ) atTop (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  apply Filter.tendsto_atTop.2
  intro B
  filter_upwards [Real.tendsto_exp_atTop.eventually_gt_atTop (Real.log (max 1 B)+Real.log (1+‖c‖))] with s hs
  by_contra! h
  have hErr := greenPotential_error d hd c (pr d hd c θ s)
  rw [pr_green hd hc] at hErr
  have hLog : logPlus (pr d hd c θ s) ≤ Real.log (max 1 B) := by
    unfold logPlus
    exact Real.log_le_log (by positivity) (max_le_max le_rfl h.le)
  linarith [(abs_le.1 hErr).1]

theorem pr_ratio_asymptotic (θ : ℝ) :
    Tendsto (fun s=>pr d hd c θ s/exp ((Real.exp s:ℂ)+(2*π*θ:ℝ)*I)) atTop (𝓝 1) := by
  obtain ⟨S,hS,hEq⟩ := exists_high_agreement d hd c
  have hR := (tendsto_boettcherPhi_at_infty d hd c).comp (pr_cobounded hd hc θ)
  have hAgree : ∀ᶠ s : ℝ in atTop,
      boettcherPhi d c (pr d hd c θ s)=exp ((Real.exp s:ℂ)+(2*π*θ:ℝ)*I) := by
    filter_upwards [Real.tendsto_exp_atTop.eventually_gt_atTop S] with s hs
    rw [← hEq _ (by rwa [pr_green hd hc]),pr_phi hd hc]
  have hquot : Tendsto (fun s=>exp ((Real.exp s:ℂ)+(2*π*θ:ℝ)*I)/pr d hd c θ s) atTop (𝓝 1) :=
    hR.congr' (hAgree.mono fun s hs=>by rw [Function.comp_apply,hs])
  have hInv := hquot.inv₀ one_ne_zero
  apply (show Tendsto (fun s=>(exp ((Real.exp s:ℂ)+(2*π*θ:ℝ)*I)/pr d hd c θ s)⁻¹) atTop (𝓝 1) by simpa using hInv).congr
  intro s
  rw [inv_div]

/-- The normalized exterior ray lift has genuine physical logarithmic
coordinate and angular asymptotic at infinity. -/
structure Lift (d : ℕ) (hd : 2≤d) (c v : ℂ) (θ : ℝ) (L : ℝ→ℂ) : Prop where
  log : IsLog v (pr d hd c θ) L
  top : Tendsto (fun s=>L s-((Real.exp s:ℂ)+(2*π*θ:ℝ)*I)) atTop (𝓝 0)

theorem exists_lift {v : ℂ} (θ : ℝ)
    (hl : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle θ)) (𝓝[>] 0) (𝓝 v)) :
    ∃ L,Lift d hd c v θ L := by
  have hV := landing_mem_boundary hd (globalChart d hd) hc (norm_phaseAngle θ) hl
  have hVK : v∈filledJuliaSet d c := by
    have h := frontier_subset_closure hV
    rwa [(isClosed_filledJuliaSet hd c).closure_eq] at h
  have h0 : ∀ s,pr d hd c θ s≠v := by
    intro s he
    have hK : pr d hd c θ s∈filledJuliaSet d c := by rw [he];exact hVK
    exact ray_not_mem_filledJulia hd (globalChart d hd) hc (norm_phaseAngle θ) (Real.exp_pos s) hK
  have hland : Tendsto (pr d hd c θ) atBot (𝓝 v) := hl.comp Real.tendsto_exp_atBot_nhdsGT
  obtain ⟨M,hM⟩ := exists_isLog (continuous_pr hd hc θ) h0 hland
  let W : ℝ→ℂ := fun s=>exp ((Real.exp s:ℂ)+(2*π*θ:ℝ)*I)
  have hW : Tendsto W atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    have he : (fun s=>‖W s‖)=(fun s=>Real.exp (Real.exp s)) := by
      funext s
      simp only [W,norm_exp,add_re,ofReal_re,re_ofReal_mul,I_re,mul_zero,add_zero]
    rw [he]
    exact Real.tendsto_exp_atTop.comp Real.tendsto_exp_atTop
  have hR := pr_ratio_asymptotic hd hc θ
  have hVlim := (tendsto_inv₀_cobounded.comp hW).const_mul v
  have h2 : Tendsto (fun s=>exp (M s-((Real.exp s:ℂ)+(2*π*θ:ℝ)*I))) atTop (𝓝 1) := by
    have h := hR.sub hVlim
    rw [mul_zero,sub_zero] at h
    apply h.congr
    intro s
    rw [exp_sub,hM.eq,sub_div,div_eq_mul_inv v]
    rfl
  obtain ⟨l,hl,h4⟩ := log_tendsto (hM.arc.cont.sub (by fun_prop)) one_ne_zero h2
  obtain ⟨n,rfl⟩ := Complex.exp_eq_one_iff.1 hl
  refine ⟨_,hM.add (-n),?_⟩
  have h5 := h4.sub_const (n*(2*π*I))
  rw [sub_self] at h5
  apply h5.congr
  intro s
  simp only [Pi.sub_apply,Int.cast_neg]
  push_cast;ring

end

theorem Lift.add {d : ℕ} {hd : 2≤d} {c v : ℂ} {θ : ℝ} {L : ℝ→ℂ}
    (h : Lift d hd c v θ L) (n : ℤ) :
    Lift d hd c v (θ+n) (fun s=>L s+(2*π*n:ℝ)*I) := by
  refine ⟨by rw [pr_add_int];exact h.log.add n,?_⟩
  apply h.top.congr
  intro s
  push_cast;ring

theorem Lift.unique {d : ℕ} {hd : 2≤d} {c v : ℂ} {θ : ℝ} {L L' : ℝ→ℂ}
    (h : Lift d hd c v θ L) (h' : Lift d hd c v θ L') : L'=L := by
  obtain ⟨m,hm⟩ := h.log.unique h'.log
  have h3 := h'.top.sub h.top
  rw [sub_zero,hm] at h3
  have h4 : Tendsto (fun _ : ℝ=>((2*π*m:ℝ)*I:ℂ)) atTop (𝓝 0) := h3.congr fun s=>by ring
  have h5 := tendsto_nhds_unique tendsto_const_nhds h4
  rw [hm];funext s;rw [h5,add_zero]

section
variable {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
include hd hc

theorem Lift.dis {v : ℂ} {θ θ' : ℝ} {L L' : ℝ→ℂ}
    (h : Lift d hd c v θ L) (h' : Lift d hd c v θ' L') (hne : θ≠θ') : Dis L L' := by
  intro s t he
  have h2 := congrArg exp he
  rw [h.log.eq,h'.log.eq,sub_left_inj] at h2
  have h3 := congrArg (globalPhi d hd c) h2
  rw [pr_phi hd hc,pr_phi hd hc] at h3
  have h4 := congrArg norm h3
  simp only [norm_exp,add_re,ofReal_re,re_ofReal_mul,I_re,mul_zero,add_zero] at h4
  obtain rfl : s=t := Real.exp_injective (Real.exp_injective h4)
  obtain ⟨n,hn⟩ := exp_eq_exp_iff_exists_int.1 h3
  have hi := congrArg Complex.im hn
  simp [mul_im,mul_re] at hi
  have h5 : (2*π)*(θ-θ'-n)=0 := by linear_combination hi
  have h6 := (mul_eq_zero.1 h5).resolve_left Real.two_pi_pos.ne'
  have h7 : θ=θ'+n := by linarith
  subst θ
  rw [(h'.add n).unique h] at he
  have h9 := congrArg Complex.im he
  simp [Real.pi_ne_zero] at h9
  exact hne (by rw [add_comm θ',h9];simp)

end

theorem Lift.re {d : ℕ} {hd : 2≤d} {c v : ℂ} {θ : ℝ} {L : ℝ→ℂ}
    (h : Lift d hd c v θ L) : Tendsto (fun s=>(L s).re) atTop atTop := by
  have h2 := (continuous_re.tendsto _).comp h.top
  refine (h2.add_atTop Real.tendsto_exp_atTop).congr fun s=>?_
  have h3 : ((Real.exp s:ℂ)+(2*π*θ:ℝ)*I).re=Real.exp s := by simp only [add_re,ofReal_re,re_ofReal_mul,I_re,mul_zero,add_zero]
  rw [Function.comp_apply,sub_re,h3,sub_add_cancel]

theorem Lift.im {d : ℕ} {hd : 2≤d} {c v : ℂ} {θ : ℝ} {L : ℝ→ℂ}
    (h : Lift d hd c v θ L) : Tendsto (fun s=>(L s).im) atTop (𝓝 (2*π*θ)) := by
  have h2 := ((continuous_im.tendsto _).comp h.top).add_const (2*π*θ)
  rw [zero_im,zero_add] at h2
  exact h2.congr fun s=>by simp

/-- The geometric order of logarithmic lifts at their landing point
is exactly the actual exterior angular order. -/
theorem Lift.below {d : ℕ} (hd : 2≤d) {c v : ℂ} (hc : c∈multibrotSet d)
    {θ θ' : ℝ} {L L' : ℝ→ℂ} (h : Lift d hd c v θ L) (h' : Lift d hd c v θ' L')
    (hlt : θ<θ') : Below L L' := by
  have hd' := h.dis hd hc h' hlt.ne
  rcases below_or h.log.arc h'.log.arc hd' with h1|h1
  · exact h1
  · have h2 := h1.le_end h'.log.arc h.log.arc hd'.symm (fun s=>by
      filter_upwards [h.re.eventually_gt_atTop (L s).re,h.re.eventually_gt_atTop (L' s).re,
        h'.re.eventually_gt_atTop (L s).re,h'.re.eventually_gt_atTop (L' s).re] with t a1 a2 a3 a4
      exact ⟨a4,a3,a2,a1⟩) h'.im h.im
    linarith [le_of_mul_le_mul_left h2 Real.two_pi_pos]

end GeneralMultibrot.ActualDynamicalRayOrder
