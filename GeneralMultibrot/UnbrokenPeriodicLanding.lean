/-
Landing of a genuine holomorphic periodic wedge ray, including escaping
parameters. The proof is the same finite-displacement mechanism as the
connected-case landing theorem, with a local sector disk replacing the
global Böttcher exponential strip.
-/
module

public import GeneralMultibrot.UnbrokenPeriodicProfile

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.ParameterRayClassification
open GeneralMultibrot.PeriodicParameterExclusion GeneralMultibrot.RationalRayLanding
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ExteriorCovering

namespace GeneralMultibrot.UnbrokenPeriodicProfile

set_option maxHeartbeats 1000000

/-- At every positive potential t there is a disk of radius proportional to t inside
the actual wedge. -/
theorem ball_scaled_subset_rayWedge {η α t : ℝ} (hη : 0<η) (_hα : 0<α)
    (hα1 : α≤1/2) (hαη : α≤η/4) (ht : 0<t) :
    ball (t:ℂ) (α*t)⊆rayWedge η := by
  intro w hw
  have hre := Complex.abs_re_le_norm (w-(t:ℂ))
  have him := Complex.abs_im_le_norm (w-(t:ℂ))
  rw [sub_re,ofReal_re] at hre
  rw [sub_im,ofReal_im,sub_zero] at him
  rw [mem_ball_iff_norm] at hw
  have h1 := (abs_lt.1 (hre.trans_lt hw)).1
  have h2 := him.trans_lt hw
  have hlow : t/2<w.re := by nlinarith [mul_le_mul_of_nonneg_right hα1 ht.le]
  have hbound : α*t<η*w.re := by
    nlinarith [mul_le_mul_of_nonneg_right hαη ht.le,mul_lt_mul_of_pos_left hlow hη,mul_pos hη ht]
  change 0<w.re ∧ -η*w.re<w.im ∧ w.im<η*w.re
  have habs := abs_lt.1 (h2.trans hbound)
  exact ⟨by linarith,by linarith [habs.1],habs.2⟩

/-- Quantitative derivative times potential tends to zero for any actual wedge whose
holomorphic coordinate has its genuine Green height. -/
theorem wedge_t_mul_deriv_small {d : ℕ} (hd : 2≤d) {c : ℂ}
    {η h : ℝ} (hη : 0<η) (hh : 0<h)
    {R : ℂ→ℂ} (hR : DifferentiableOn ℂ R (rayWedge η))
    (hGreen : ∀ w∈rayWedge η,greenPotential d c (R w)=h*w.re)
    (hK : (filledJuliaSet d c).Nonempty) :
    Tendsto (fun t : ℝ=>t*‖deriv R (t:ℂ)‖) (𝓝[>] 0) (𝓝 0) := by
  let α := min ((1:ℝ)/2) (η/4)
  have hα : 0<α := lt_min (by norm_num) (by positivity)
  have hα1 : α≤1/2 := min_le_left _ _
  have hαη : α≤η/4 := min_le_right _ _
  let B := Real.exp (1+Real.log (1+‖c‖))
  have hB : 0<B := Real.exp_pos _
  let A := 4*Real.sqrt (2*B)/α
  have hA : 0≤A := by positivity
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := (ε/(A+1))^2
  have hAp : 0<A+1 := by linarith
  have hδ : 0<δ := by unfold δ;positivity
  obtain ⟨τ,hτ,hnear⟩ := near_filledJulia hd (c:=c) hδ
  have ht1 : ∀ᶠ t : ℝ in 𝓝[>] 0,t<1/(2*h) := nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
  have ht2 : ∀ᶠ t : ℝ in 𝓝[>] 0,t<τ/h := nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [self_mem_nhdsWithin,ht1,ht2] with t ht ht1 ht2
  have ht0 : 0<t := ht
  have htw : (t:ℂ)∈rayWedge η := rayWedge_real hη ht0
  have hgt : greenPotential d c (R (t:ℂ))=h*t := by rw [hGreen _ htw,ofReal_re]
  have htτ : greenPotential d c (R (t:ℂ))<τ := by
    rw [hgt,mul_comm];exact (lt_div_iff₀ hh).1 ht2
  have hdK := hnear _ htτ
  obtain ⟨a,ha,hclose⟩ := (infDist_lt_iff hK).mp hdK
  have hclose' : ‖R (t:ℂ)-a‖<δ := by simpa only [dist_eq_norm] using hclose
  have haB : ‖a‖≤B := by
    have ha0 := greenPotential_zero_of_mem_filled hd ha
    exact mem_closedBall_zero_iff.1 (greenSet_subset_closedBall hd c (I:=Iic 1) (t:=1)
      (fun _ h=>h) (by change greenPotential d c a≤1;rw [ha0];norm_num))
  have hsub := ball_scaled_subset_rayWedge hη hα hα1 hαη ht0
  have hbound : ∀ w∈ball (t:ℂ) (α*t),‖R w-a‖≤2*B := by
    intro w hw
    have hre := Complex.abs_re_le_norm (w-(t:ℂ))
    rw [sub_re,ofReal_re] at hre
    have hb := mem_ball_iff_norm.1 hw
    have hupper := (abs_lt.1 (hre.trans_lt hb)).2
    have hre2 : w.re<2*t := by nlinarith [mul_le_mul_of_nonneg_right hα1 ht0.le]
    have hG : greenPotential d c (R w)≤1 := by
      rw [hGreen _ (hsub hw)]
      have hh1 := (lt_div_iff₀ (by positivity : 0<2*h)).1 ht1
      nlinarith [mul_lt_mul_of_pos_left hre2 hh]
    have hRBound : ‖R w‖≤B :=
      mem_closedBall_zero_iff.1 (greenSet_subset_closedBall hd c (I:=Iic 1) (t:=1)
        (fun _ h=>h) hG)
    exact (norm_sub_le _ _).trans (by linarith)
  have homit : ∀ w∈ball (t:ℂ) (α*t),R w≠a := by
    intro w hw he
    have hG := hGreen w (hsub hw)
    rw [he,greenPotential_zero_of_mem_filled hd ha] at hG
    have hre : 0<w.re := (hsub hw).1
    linarith [mul_pos hh hre]
  have hest := norm_deriv_le_sqrt_omitted (mul_pos hα ht0) (hR.mono hsub) hbound homit
  have hsq : Real.sqrt δ=ε/(A+1) := Real.sqrt_sq (div_nonneg hε.le hAp.le)
  have hroot : Real.sqrt ‖R (t:ℂ)-a‖≤ε/(A+1) := by rw [← hsq];exact Real.sqrt_le_sqrt hclose'.le
  have he : t*(4*Real.sqrt (2*B)/(α*t))=A := by
    unfold A;field_simp [hα.ne',ht0.ne']
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg ht0.le (norm_nonneg _))]
  calc
    _ ≤ t*((4*Real.sqrt (2*B)/(α*t))*Real.sqrt ‖R (t:ℂ)-a‖) := mul_le_mul_of_nonneg_left hest ht0.le
    _ = A*Real.sqrt ‖R (t:ℂ)-a‖ := by rw [← mul_assoc,he]
    _ ≤ A*(ε/(A+1)) := mul_le_mul_of_nonneg_left hroot hA
    _ < ε := by rw [← mul_div_assoc,div_lt_iff₀ hAp];nlinarith

/-- Every actual periodic holomorphic wedge profile lands at a genuine periodic point
of the return, without assuming connected Julia set. -/
theorem periodic_wedge_profile_lands {d m : ℕ} (hd : 2≤d) (hm : 0<m) {c : ℂ}
    {η h : ℝ} (hη : 0<η) (hh : 0<h)
    {R : ℂ→ℂ} (hR : DifferentiableOn ℂ R (rayWedge η))
    (hGreen : ∀ w∈rayWedge η,greenPotential d c (R w)=h*w.re)
    (hShift : ∀ w∈rayWedge η,(criticalIter d c)^[m] (R w)=R ((d:ℂ)^m*w))
    (hK : (filledJuliaSet d c).Nonempty) :
    ∃ z,PeriodicPointOfPeriod d c z m∧ Tendsto (fun t : ℝ=>R (t:ℂ)) (𝓝[>] 0) (𝓝 z) := by
  let L := Real.log ((d:ℝ)^m)
  have hL : 0<L := Real.log_pos (one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hm.ne')
  let P : ℝ→ℂ := fun s=>R ((Real.exp s:ℝ):ℂ)
  have hpDer (s : ℝ) : HasDerivAt P ((Real.exp s:ℂ)*deriv R (Real.exp s:ℂ)) s := by
    have hs := rayWedge_real hη (Real.exp_pos s)
    have hD := (hR.differentiableAt ((rayWedge_open η).mem_nhds hs)).hasDerivAt.comp_ofReal
    simpa only [P,Function.comp_def,Complex.real_smul] using hD.scomp s (Real.hasDerivAt_exp s)
  have hPc : Continuous P := continuous_iff_continuousAt.2 (fun s=>(hpDer s).continuousAt)
  have htlim : Tendsto Real.exp atBot (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ Real.tendsto_exp_atBot
      (Eventually.of_forall Real.exp_pos)
  have hDlim : Tendsto (fun s : ℝ=>‖deriv P s‖) atBot (𝓝 0) := by
    have h := (wedge_t_mul_deriv_small hd hη hh hR hGreen hK).comp htlim
    apply h.congr'
    exact Eventually.of_forall (fun s=>by
      change Real.exp s*‖deriv R (Real.exp s:ℂ)‖=‖deriv P s‖
      rw [(hpDer s).deriv,norm_mul,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le])
  have hsmall : Tendsto (fun s : ℝ=>‖P (s+L)-P s‖) atBot (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hpos : 0<ε/(2*L) := by positivity
    obtain ⟨S,hS⟩ := eventually_atBot.mp (hDlim.eventually (Iio_mem_nhds hpos))
    filter_upwards [eventually_le_atBot (S-L)] with s hs
    have hstep := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜:=ℝ) (s:=Iic S) (f:=P)
      (fun q _=>(hpDer q).differentiableAt)
      (fun q hq=>(hS q hq).le) (convex_Iic S)
      (show s∈Iic S from by change s≤S;linarith)
      (show s+L∈Iic S from by change s+L≤S;linarith)
    rw [add_sub_cancel_left,Real.norm_of_nonneg hL.le] at hstep
    have he : ε/(2*L)*L=ε/2 := by field_simp
    rw [he] at hstep
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
    exact hstep.trans_lt (by linarith)
  have hperiod (s : ℝ) : (criticalIter d c)^[m] (P s)=P (s+L) := by
    dsimp [P,L]
    rw [hShift _ (rayWedge_real hη (Real.exp_pos s)),Real.exp_add,
      Real.exp_log (pow_pos (by exact_mod_cast (show 0<d by omega)) _),ofReal_mul,ofReal_pow,ofReal_natCast,mul_comm]
  let Z := {z : ℂ | (criticalIter d c)^[m] z=z}
  have hZ := finite_fixed_iterate hd c hm
  have hf : Continuous (criticalIter d c) := by unfold criticalIter;fun_prop
  have hdisp : Continuous (fun z : ℂ=>‖(criticalIter d c)^[m] z-z‖) :=
    ((hf.iterate m).sub continuous_id).norm
  have hnear : ∀ ε>0,∀ᶠ s : ℝ in atBot,∃ z∈Z,‖P s-z‖<ε := by
    intro ε hε
    let D := greenSet d c (Icc 0 1) ∩ {z : ℂ | ∀ y∈Z,ε≤‖z-y‖}
    have hclosed : IsClosed {z : ℂ | ∀ y∈Z,ε≤‖z-y‖} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun y=>isClosed_iInter fun _=>isClosed_le continuous_const (by fun_prop)
    have hBase := isCompact_greenSet hd c (I:=Icc 0 1) isCompact_Icc
    have hD : IsCompact D := hBase.inter_right hclosed
    obtain ⟨δ,hδ,hmin⟩ : ∃ δ>0,∀ z∈D,δ≤‖(criticalIter d c)^[m] z-z‖ := by
      rcases D.eq_empty_or_nonempty with he|hne
      · exact ⟨1,one_pos,fun z hz=>False.elim (Set.notMem_empty z (he ▸ hz))⟩
      · obtain ⟨z₀,hz₀,hmin⟩ := hD.exists_isMinOn hne hdisp.continuousOn
        refine ⟨_,norm_pos_iff.mpr ?_,hmin⟩
        intro he
        have hp : z₀∈Z := sub_eq_zero.mp he
        have hh := hz₀.2 z₀ hp
        rw [sub_self,norm_zero] at hh
        linarith
    have hExpSmall : ∀ᶠ s : ℝ in atBot,Real.exp s<1/h :=
      Real.tendsto_exp_atBot.eventually (Iio_mem_nhds (by positivity))
    filter_upwards [hsmall.eventually (ball_mem_nhds _ hδ),hExpSmall] with s hs hss
    by_contra! hnot
    have hG : greenPotential d c (P s)=h*Real.exp s := by dsimp [P];rw [hGreen _ (rayWedge_real hη (Real.exp_pos s)),ofReal_re]
    have hG1 : greenPotential d c (P s)≤1 := by rw [hG];nlinarith [(lt_div_iff₀ hh).1 hss]
    have hds : P s∈D := ⟨⟨greenPotential_nonneg d hd c _,hG1⟩,hnot⟩
    have h := hmin _ hds
    rw [hperiod] at h
    have hs' : ‖P (s+L)-P s‖<δ := by
      change dist ‖P (s+L)-P s‖ 0<δ at hs
      rwa [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)] at hs
    exact (not_le_of_gt hs') h
  obtain ⟨z,hz,hlim⟩ := tendsto_of_finite hPc hZ hnear
  have hland : Tendsto (fun t : ℝ=>R (t:ℂ)) (𝓝[>] 0) (𝓝 z) := by
    apply (hlim.comp Real.tendsto_log_nhdsGT_zero).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    change R (Real.exp (Real.log t):ℂ)=R (t:ℂ)
    rw [Real.exp_log ht]
  exact ⟨z,⟨hm,hz⟩,hland⟩

end GeneralMultibrot.UnbrokenPeriodicProfile
