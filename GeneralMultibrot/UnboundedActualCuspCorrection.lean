/-
Private GeneralMultibrot research development.
The actual normalized inverse return has affine part z/e and a
holomorphic disk-parameter correction with nonnegative imaginary part.
No assumption of an angular derivative or circular horoball model.
-/
module
public import GeneralMultibrot.UnboundedActualCuspPeriod
public import GeneralMultibrot.UnboundedCuspRadialTransfer

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualCuspCorrection
open UnboundedActualArmCusp UnboundedActualCuspPeriod
open Function.Periodic (qParam)
set_option maxHeartbeats 1500000

abbrev K : ℂ := 2*(Real.pi:ℂ)*Complex.I
lemma K_ne : K≠0 := by simp [K,Real.pi_ne_zero]
lemma tReal_to_zero : Tendsto tReal atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht : Tendsto (fun s : ℝ=>Real.exp (-(2*Real.pi*s))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity))
  exact ht.congr (fun s=>(tReal_norm s).symm)

/-- Disk holomorphic logarithmic quotient for a genuine selfmap with a
simple unique zero. Its correction has nonnegative imaginary part by Schwarz. -/
theorem disk_log_correction {g : ℂ→ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hg0 : g 0=0) (hgd : deriv g 0≠0)
    (hgn : ∀ t∈ball (0:ℂ) 1,t≠0 → g t≠0)
    (hgB : ∀ t∈ball (0:ℂ) 1,‖g t‖≤1) :
    ∃ h : ℂ→ℂ,DifferentiableOn ℂ h (ball 0 1) ∧
      (∀ t∈ball (0:ℂ) 1,0≤(h t).im) ∧
      ∀ t∈ball (0:ℂ) 1,g t=t*Complex.exp (K*h t) := by
  let a := dslope g 0
  have ha : DifferentiableOn ℂ a (ball 0 1) := by
    intro t ht
    exact (((hg.analyticOnNhd isOpen_ball) t ht).dslope 0).differentiableAt.differentiableWithinAt
  have hat : ∀ t : ℂ,t*a t=g t := by
    intro t
    have hh := sub_smul_dslope g 0 t
    rwa [sub_zero,hg0,sub_zero,smul_eq_mul] at hh
  have ha0 : a 0≠0 := by unfold a;rw [dslope_same];exact hgd
  have hane : ∀ t∈ball (0:ℂ) 1,a t≠0 := by
    intro t ht
    rcases eq_or_ne t 0 with rfl|hne
    · exact ha0
    · intro hh
      have h := hat t
      rw [hh,mul_zero] at h
      exact hgn t ht hne h.symm
  have haB : ∀ t∈ball (0:ℂ) 1,‖a t‖≤1 := by
    intro t ht
    have hh := norm_dslope_le_div_of_mapsTo_ball (R₁:=1) (R₂:=1) hg
      (fun v hv=>by rw [hg0];exact mem_closedBall_zero_iff.2 (hgB v hv)) ht
    simpa [a] using hh
  obtain ⟨L,_,hLd,hLe⟩ := GeneralMultibrot.KoebeQuarter.exists_log ha hane
  let h := fun t : ℂ=>(L t+Complex.log (a 0))/K
  have hLOn : DifferentiableOn ℂ L (ball 0 1) := fun z hz=>(hLd z hz).differentiableAt.differentiableWithinAt
  have hd : DifferentiableOn ℂ h (ball 0 1) := (hLOn.add_const _).div_const _
  have hExp : ∀ t∈ball (0:ℂ) 1,Complex.exp (K*h t)=a t := by
    intro t ht
    have hk : K*h t=L t+Complex.log (a 0) := by unfold h;field_simp [K_ne]
    rw [hk,Complex.exp_add,hLe t ht,Complex.exp_log ha0,div_mul_cancel₀ _ ha0]
  refine ⟨h,hd,?_,?_⟩
  · intro t ht
    have hh := haB t ht
    rw [←hExp t ht,Complex.norm_exp,Real.exp_le_one_iff] at hh
    simp [K,Complex.mul_re,Complex.mul_im] at hh
    nlinarith [Real.pi_pos]
  · intro t ht
    rw [hExp t ht,hat]

/-- The normalized physical inverse return Φ, identified by genuine
power-rescaling of the actual selected arm, has the exact global
cusp correction. The degree e is any positive integer. -/
theorem actual_inverse_cusp_correction {e : ℕ} (he : 0<e) {Φ τ₀ τ₁ : ℂ→ℂ}
    (hΦ : DifferentiableOn ℂ Φ U) (hΦm : MapsTo Φ U U)
    (hτ₀ : DifferentiableOn ℂ τ₀ (ball 0 1)) (hτ₁ : DifferentiableOn ℂ τ₁ (ball 0 1))
    (hτ₀im : ∀ t∈ball (0:ℂ) 1,0≤(τ₀ t).im)
    (hτ₁im : ∀ t∈ball (0:ℂ) 1,0≤(τ₁ t).im)
    (hArm : ∀ s : ℝ,0<s→Φ (Complex.I*(e*s:ℝ)+τ₀ (tReal (e*s)))=Complex.I*s+τ₁ (tReal s)) :
    ∃ H : ℂ→ℂ,DifferentiableOn ℂ H (ball 0 1) ∧
      (∀ t∈ball (0:ℂ) 1,0≤(H t).im) ∧
      ∀ z∈U,Φ z=z/(e:ℂ)+H (qParam e z) := by
  have heR : 0<(e:ℝ) := Nat.cast_pos.mpr he
  have heC : (e:ℂ)≠0 := Nat.cast_ne_zero.mpr he.ne'
  obtain ⟨hEq,hPer⟩ := actual_arm_period he hΦ hΦm hτ₀ hτ₁ hτ₀im hτ₁im hArm
  let G := fun z => Complex.exp (K*Φ z)
  have hG : DifferentiableOn ℂ G U := (hΦ.const_mul _).cexp
  have hGper : ∀ z∈U,G (z+(e:ℂ))=G z := by
    intro z hz
    unfold G
    rw [hPer z hz,mul_add,mul_one,Complex.exp_add,show Complex.exp K=1 from Complex.exp_two_pi_mul_I,mul_one]
  have hGB : ∀ z∈U,‖G z‖≤1 := by
    intro z hz
    have hh := hΦm hz
    change 0<(Φ z).im at hh
    unfold G
    rw [Complex.norm_exp,Real.exp_le_one_iff]
    simp [K,Complex.mul_re,Complex.mul_im]
    nlinarith [Real.pi_pos]
  obtain ⟨g,hg,hge,hgB⟩ := bounded_periodic_descend heR hG hGper hGB
  have hτ₀c := (hτ₀.differentiableAt (ball_mem_nhds _ one_pos)).continuousAt
  have hτ₁c := (hτ₁.differentiableAt (ball_mem_nhds _ one_pos)).continuousAt
  let a := fun s : ℝ=>Complex.exp (K*τ₀ (tReal (e*s))/(e:ℂ))
  let b := fun s : ℝ=>Complex.exp (K*τ₁ (tReal s))
  have ha : Tendsto a atTop (𝓝 (Complex.exp (K*τ₀ 0/(e:ℂ)))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp
      ((hτ₀c.tendsto.comp (tReal_to_zero.comp (tendsto_id.const_mul_atTop heR))).const_mul K |>.div_const _)
  have hb : Tendsto b atTop (𝓝 (Complex.exp (K*τ₁ 0))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp ((hτ₁c.tendsto.comp tReal_to_zero).const_mul K)
  let v := fun s : ℝ=>tReal s*a s
  let w := fun s : ℝ=>tReal s*b s
  have hv : Tendsto v atTop (𝓝 0) := by simpa [v] using tReal_to_zero.mul ha
  have hw : Tendsto w atTop (𝓝 0) := by simpa [w] using tReal_to_zero.mul hb
  have hvne : ∀ s : ℝ,v s≠0 := fun s=>mul_ne_zero (tReal_ne s) (Complex.exp_ne_zero _)
  have hArmQ : ∀ s : ℝ,0<s→v s∈ball (0:ℂ) 1 ∧ g (v s)=w s := by
    intro s hs
    let z := Complex.I*(e*s:ℝ)+τ₀ (tReal (e*s))
    have hz : z∈U := by
      change 0<z.im
      have hh := hτ₀im _ (tReal_mem (mul_pos heR hs))
      unfold z
      simp [Complex.mul_im,Complex.add_im]
      nlinarith [mul_pos heR hs]
    have hq : qParam (e:ℝ) z=v s := by
      unfold qParam z v a
      push_cast
      rw [mul_add,add_div,Complex.exp_add]
      congr 1
      rw [←exp_imaginary_time]
      congr 1
      field_simp [heC]
    have hwEq : G z=w s := by
      unfold G z w b
      rw [hArm s hs,mul_add,Complex.exp_add,exp_imaginary_time]
    refine ⟨mem_ball_zero_iff.2 ?_,by rw [←hq,hge _ hz,hwEq]⟩
    rw [←hq]
    exact Function.Periodic.norm_qParam_lt_one heR hz
  have hgeV : ∀ᶠ s : ℝ in atTop,g (v s)=w s :=
    (eventually_gt_atTop (0:ℝ)).mono fun s hs=>(hArmQ s hs).2
  have hgc := (hg.differentiableAt (ball_mem_nhds _ one_pos)).continuousAt
  have hg0 : g 0=0 :=
    tendsto_nhds_unique (hgc.tendsto.comp hv) (hw.congr' (hgeV.mono fun _ h=>h.symm))
  have hgd : deriv g 0≠0 := by
    let dg := dslope g 0
    have hdgc : ContinuousAt dg 0 := (((hg.analyticOnNhd isOpen_ball) 0 (mem_ball_self one_pos)).dslope 0).continuousAt
    have ht := hdgc.tendsto.comp hv
    have hD : ∀ᶠ s : ℝ in atTop,dg (v s)=b s/a s := by
      filter_upwards [hgeV] with s hh
      have h := sub_smul_dslope g 0 (v s)
      rw [sub_zero,hg0,sub_zero,smul_eq_mul,hh] at h
      have h' : dg (v s)=w s/v s := by
        apply (eq_div_iff (hvne s)).2
        rw [mul_comm]
        exact h
      rw [h'];unfold v w
      field_simp [tReal_ne s,Complex.exp_ne_zero (K*τ₀ (tReal (e*s))/(e:ℂ))]
    have hlim := ((hb.div ha (Complex.exp_ne_zero _)).congr' (hD.mono fun _ h=>h.symm))
    have hmatch := tendsto_nhds_unique ht hlim
    change dg 0=_ at hmatch
    unfold dg at hmatch
    rw [dslope_same] at hmatch; rw [hmatch]
    exact div_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hgn : ∀ t∈ball (0:ℂ) 1,t≠0 → g t≠0 := by
    intro t ht ht0
    let z := Function.Periodic.invQParam (e:ℝ) t
    have hz : z∈U := by
      change 0<(Function.Periodic.invQParam (e:ℝ) t).im
      rw [Function.Periodic.im_invQParam]
      exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos heR) (by positivity))
        (Real.log_neg (norm_pos_iff.2 ht0) (mem_ball_zero_iff.1 ht))
    have heq := hge z hz
    rw [show qParam (e:ℝ) z=t from Function.Periodic.qParam_right_inv heR.ne' ht0] at heq
    rw [heq]
    exact Complex.exp_ne_zero _
  obtain ⟨H,hH,hHim,hHe⟩ := disk_log_correction hg hg0 hgd hgn
    (fun t ht=>by rcases eq_or_ne t 0 with rfl|hne;rw [hg0,norm_zero];norm_num;exact hgB t ht hne)
  let Δ := fun z : ℂ=>Φ z-z/(e:ℂ)-H (qParam e z)
  have hqM : MapsTo (qParam e) U (ball (0:ℂ) 1) :=
    fun z hz=>mem_ball_zero_iff.2 (Function.Periodic.norm_qParam_lt_one heR hz)
  have hΔc : ContinuousOn Δ U := (hΦ.continuousOn.sub (by fun_prop)).sub
    (hH.continuousOn.comp (by fun_prop) hqM)
  have hΔe : ∀ z∈U,Complex.exp (K*Δ z)=1 := by
    intro z hz
    have hh := hHe _ (hqM hz)
    rw [hge z hz] at hh
    unfold G at hh
    unfold Δ
    rw [mul_sub,mul_sub,Complex.exp_sub,Complex.exp_sub]
    have hqp : Complex.exp (K*(z/(e:ℂ)))=qParam (e:ℝ) z := by
      unfold qParam K
      push_cast
      congr 1
      ring
    rw [hqp,hh]
    field_simp [Function.Periodic.qParam_ne_zero _ _,Complex.exp_ne_zero (K*H (qParam e z))]
    exact div_self (show qParam (e:ℝ) z≠0 from Complex.exp_ne_zero _)
  let Z := Δ Complex.I
  have hZim : Z.im=0 := by
    have hh := congrArg norm (hΔe Complex.I I_mem)
    rw [Complex.norm_exp,norm_one,Real.exp_eq_one_iff] at hh
    simp [K,Complex.mul_re,Complex.mul_im] at hh
    change _=0 at hh
    unfold Z
    nlinarith [Real.pi_pos]
  let H' := fun t : ℂ=>H t+Z
  refine ⟨H',hH.add_const _,fun t ht=>by unfold H';rw [Complex.add_im,hZim,add_zero];exact hHim t ht,?_⟩
  intro z hz
  have hh := GeneralMultibrot.CanonicalDeckStrip.const_of_exp_eq_one U_conn (hΔc.const_mul K) hΔe hz I_mem
  have heq : Δ z=Z := mul_left_cancel₀ K_ne hh
  unfold Δ at heq
  unfold H'
  linear_combination heq

end GeneralMultibrot.UnboundedActualCuspCorrection
