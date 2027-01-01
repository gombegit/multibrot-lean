/-
Private GeneralMultibrot research development.
Actual lifted center arm and its genuine normalized cusp correction
on the entire disk, using the punctured physical covering and Schwarz.
-/
module
public import GeneralMultibrot.UnboundedActualPrescribedCusp
public import GeneralMultibrot.UnboundedPhysicalCuspGerm

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualArmCusp
open UnboundedCuspTheory UnboundedActualPrescribedCusp
open UnboundedCenterGeometry (cay)
set_option maxHeartbeats 1500000

def tReal (s : ℝ) : ℂ := Complex.exp ((-(2*Real.pi*s):ℝ):ℂ)
lemma tReal_norm (s : ℝ) : ‖tReal s‖=Real.exp (-(2*Real.pi*s)) := by
  rw [tReal,Complex.norm_exp,Complex.ofReal_re]
lemma tReal_mem {s : ℝ} (hs : 0<s) : tReal s∈ball (0:ℂ) 1 := by
  rw [mem_ball_zero_iff,tReal_norm,Real.exp_lt_one_iff];exact neg_lt_zero.mpr (by positivity)
lemma tReal_ne (s : ℝ) : tReal s≠0 := Complex.exp_ne_zero _
lemma tReal_cont : Continuous tReal := by unfold tReal;fun_prop

lemma exp_imaginary_time (s : ℝ) :
    Complex.exp (2*(Real.pi:ℂ)*Complex.I*(Complex.I*s))=tReal s := by
  unfold tReal
  congr 1
  push_cast
  linear_combination (2*(Real.pi:ℂ)*(s:ℂ))*I_sq

/-- Physical arm in a prescribed genuine disk lift; the holomorphic
correction has nonnegative imaginary part on the entire unit disk.
This fixes the actual deck cusp, not just an arbitrary lift of the
same physical puncture. -/
theorem actual_arm_cusp {E : Set ℂ} {e : ℂ} {P pe F : ℂ→ℂ}
    (hP : Univ Eᶜ P) (hpe : CuspChart E e pe) (he : e∈E)
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hF0 : F 0=e)
    (hFd : deriv F 0≠0) (hFE : ∀ t∈ball (0:ℂ) 1,t≠0→F t∉E)
    {A : ℝ→ℂ} (hA : ContinuousOn A (Ioi 0))
    (hAm : ∀ s>0,A s∈ball (0:ℂ) 1)
    (hAe : ∀ s>0,P (A s)=F (tReal s)) :
    ∃ η : ℂ,∃ y : ℝ,∃ B τ : ℂ→ℂ,‖η‖=1 ∧ 0<y ∧
      DifferentiableOn ℂ B (ball 0 1) ∧ B 0=e ∧ deriv B 0≠0 ∧
      (∃ ξ : ℂ,‖ξ‖=1 ∧ ∀ t : ℂ,B t=pe (ξ*t)) ∧
      DifferentiableOn ℂ τ (ball 0 1) ∧ (∀ t∈ball (0:ℂ) 1,0≤(τ t).im) ∧
      (∀ z : ℂ,0<z.im→cay η y z∈ball (0:ℂ) 1 ∧
        P (cay η y z)=B (Complex.exp (2*(Real.pi:ℂ)*Complex.I*z))) ∧
      (∀ t∈ball (0:ℂ) 1,B (t*Complex.exp (2*(Real.pi:ℂ)*Complex.I*τ t))=F t) ∧
      (∀ s>0,A s=cay η y (Complex.I*s+τ (tReal s))) := by
  have hb : (0:ℂ)∈ball 0 1 := mem_ball_self one_pos
  obtain ⟨V,hV,hVm,hVne,hVe,hV0⟩ := hpe.lift he one_pos hF hF0 hFE
  have hVd : deriv V 0≠0 := by
    have hh := (hpe.hasDerivAt.comp_of_eq 0 ((hV.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt) hV0.symm)
    have hEq : (pe ∘ V)=ᶠ[𝓝 (0:ℂ)] F := by
      filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with t ht
      exact hVe t ht
    have hder := (hh.congr_of_eventuallyEq hEq.symm).deriv
    intro hd
    exact hFd (by rw [hder,hd,mul_zero])
  let t₁ := tReal 1
  have ht₁ : t₁∈ball (0:ℂ) 1 := tReal_mem one_pos
  have hv₁ : V t₁≠0 := hVne t₁ ht₁ (tReal_ne _)
  let s₀ := -Complex.log (V t₁)
  have hs₀ : 0<s₀.re := by
    unfold s₀
    rw [Complex.neg_re,Complex.log_re]
    exact neg_pos.mpr (Real.log_neg (norm_pos_iff.2 hv₁) (mem_ball_zero_iff.1 (hVm ht₁)))
  have hs₀exp : Complex.exp (-s₀)=V t₁ := by unfold s₀;rw [neg_neg,Complex.exp_log hv₁]
  have he₀ : pe (Complex.exp (-s₀))=P (A 1) := by rw [hs₀exp,hVe _ ht₁,hAe 1 one_pos]
  obtain ⟨η,y,B,z₀,hη,hy,hB,hB0,hBd,hz₀,_,hmatch,⟨ξ,hξ,hBdef,hξexp⟩,hPhys⟩ :=
    actual_prescribed_cusp_chart hP hpe hs₀ (hAm 1 one_pos) he₀
  have hξ0 : ξ≠0 := norm_ne_zero_iff.1 (by rw [hξ];norm_num)
  let W := fun t : ℂ=>V t/ξ
  have hW : DifferentiableOn ℂ W (ball 0 1) := hV.div_const _
  have hW0 : W 0=0 := by simp [W,hV0]
  have hWm : MapsTo W (ball (0:ℂ) 1) (ball (0:ℂ) 1) := by
    intro t ht
    rw [mem_ball_zero_iff]
    change ‖V t/ξ‖<1
    rw [norm_div,hξ,div_one]
    exact mem_ball_zero_iff.1 (hVm ht)
  have hWd : deriv W 0≠0 := by
    have hh := ((hV.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt.div_const ξ).deriv
    change deriv W 0=_ at hh
    rw [hh];exact div_ne_zero hVd hξ0
  let g := dslope W 0
  have hg : DifferentiableOn ℂ g (ball 0 1) := by
    intro t ht
    exact (((hW.analyticOnNhd isOpen_ball) t ht).dslope 0).differentiableAt.differentiableWithinAt
  have hgt : ∀ t : ℂ,t*g t=W t := by
    intro t
    have hh := sub_smul_dslope W 0 t
    rwa [sub_zero,hW0,sub_zero,smul_eq_mul] at hh
  have hg0 : g 0≠0 := by unfold g;rw [dslope_same];exact hWd
  have hgne : ∀ t∈ball (0:ℂ) 1,g t≠0 := by
    intro t ht
    rcases eq_or_ne t 0 with rfl|hne
    · exact hg0
    · intro hh
      have h := hgt t
      rw [hh,mul_zero] at h
      exact (div_ne_zero (hVne t ht hne) hξ0) h.symm
  have hgNorm : ∀ t∈ball (0:ℂ) 1,‖g t‖≤1 := by
    intro t ht
    have hh := norm_dslope_le_div_of_mapsTo_ball (R₁:=1) (R₂:=1) hW
      (fun v hv=>by rw [hW0];exact ball_subset_closedBall (hWm hv)) ht
    simpa [g] using hh
  obtain ⟨L,hL0,hLd,hLe⟩ := GeneralMultibrot.KoebeQuarter.exists_log hg hgne
  let K := 2*(Real.pi:ℂ)*Complex.I
  have hK : K≠0 := by unfold K;simp [Real.pi_ne_zero]
  let τ₀ := fun t : ℂ=>(L t+Complex.log (g 0))/K
  have hLOn : DifferentiableOn ℂ L (ball 0 1) := fun z hz=>(hLd z hz).differentiableAt.differentiableWithinAt
  have hτ₀ : DifferentiableOn ℂ τ₀ (ball 0 1) := (hLOn.add_const _).div_const _
  have hτ₀e : ∀ t∈ball (0:ℂ) 1,Complex.exp (K*τ₀ t)=g t := by
    intro t ht
    have hk : K*τ₀ t=L t+Complex.log (g 0) := by unfold τ₀;field_simp
    rw [hk,Complex.exp_add,hLe t ht,Complex.exp_log hg0,div_mul_cancel₀ _ hg0]
  have hτ₀arm : ∀ s>0,Complex.exp (K*(Complex.I*s+τ₀ (tReal s)))=W (tReal s) := by
    intro s hs
    rw [mul_add,Complex.exp_add,show Complex.exp (K*(Complex.I*s))=tReal s from exp_imaginary_time s,hτ₀e _ (tReal_mem hs),hgt]
  have hExpMatch : Complex.exp (K*z₀)=W t₁ := by
    change Complex.exp (K*z₀)=V t₁/ξ
    rw [←hs₀exp,←hξexp]
    field_simp
    congr 1
    unfold K
    ring
  let Z := z₀-(Complex.I+τ₀ t₁)
  have hZe : Complex.exp (K*Z)=1 := by
    unfold Z
    rw [mul_sub,Complex.exp_sub,hExpMatch,show Complex.exp (K*(Complex.I+τ₀ t₁))=W t₁ from by
      simpa [t₁] using hτ₀arm 1 one_pos,div_self (div_ne_zero hv₁ hξ0)]
  let τ := fun t : ℂ=>τ₀ t+Z
  have hτ : DifferentiableOn ℂ τ (ball 0 1) := hτ₀.add_const _
  have hτe : ∀ t∈ball (0:ℂ) 1,Complex.exp (K*τ t)=g t := by
    intro t ht
    unfold τ
    rw [mul_add,Complex.exp_add,hτ₀e t ht,hZe,mul_one]
  have hτim : ∀ t∈ball (0:ℂ) 1,0≤(τ t).im := by
    intro t ht
    have hh := hgNorm t ht
    rw [←hτe t ht,Complex.norm_exp,Real.exp_le_one_iff] at hh
    unfold K at hh
    simp [Complex.mul_re,Complex.mul_im] at hh
    have hπ := Real.pi_pos
    nlinarith
  have hτF : ∀ t∈ball (0:ℂ) 1,B (t*Complex.exp (K*τ t))=F t := by
    intro t ht
    rw [hτe t ht,hgt,hBdef]
    change pe (ξ*(V t/ξ))=F t
    rw [mul_comm ξ (V t/ξ),div_mul_cancel₀ _ hξ0,hVe t ht]
  let z := fun s : ℝ=>Complex.I*s+τ (tReal s)
  have hz : ∀ s>0,0<(z s).im := by
    intro s hs
    unfold z
    simp [Complex.add_im,Complex.mul_im]
    linarith [hτim _ (tReal_mem hs)]
  have hzc : ContinuousOn z (Ioi 0) := by
    unfold z
    exact continuousOn_const.mul continuous_ofReal.continuousOn |>.add
      (hτ.continuousOn.comp tReal_cont.continuousOn (fun s hs=>tReal_mem hs))
  have hLift : ∀ s>0,P (cay η y (z s))=P (A s) := by
    intro s hs
    rw [(hPhys _ (hz s hs)).2,hAe s hs]
    change B (Complex.exp (K*z s))=F (tReal s)
    unfold z
    rw [mul_add,Complex.exp_add,show Complex.exp (K*(Complex.I*s))=tReal s from exp_imaginary_time s,hτF _ (tReal_mem hs)]
  have hCay : ContinuousOn (fun s : ℝ=>cay η y (z s)) (Ioi 0) := by
    unfold cay
    apply ContinuousOn.const_mul
    apply (hzc.sub continuousOn_const).div (hzc.add continuousOn_const)
    intro s hs h
    have hh := congrArg Complex.im h
    simp [Complex.add_im,Complex.mul_im] at hh
    linarith [hz s hs]
  have hmatch₁ : cay η y (z 1)=A 1 := by
    have h : z 1=z₀ := by unfold z τ Z t₁;push_cast;ring
    rw [h,hmatch]
  have hAll := UnboundedPunctureCharts.lift_eq (convex_Ioi (0:ℝ)).isPreconnected hCay hA
      (q:=P) (fun s hs=>hP.inj_near (mem_ball_zero_iff.1 (hPhys _ (hz s hs)).1))
      (fun s hs=>hLift s hs) (t₀:=1) one_pos hmatch₁
  exact ⟨η,y,B,τ,hη,hy,hB,hB0,hBd,⟨ξ,hξ,hBdef⟩,hτ,hτim,hPhys,hτF,
    fun s hs=>(hAll s hs).symm⟩

end GeneralMultibrot.UnboundedActualArmCusp
