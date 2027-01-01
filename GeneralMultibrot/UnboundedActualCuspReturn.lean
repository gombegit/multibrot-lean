/-
Private GeneralMultibrot research development.
The genuine based inverse return in the marked physical cusp chart:
global affine logarithmic correction and exact degree-e angular
derivative, not a separately assumed radial model.
-/
module
public import GeneralMultibrot.UnboundedActualCuspCorrection
public import GeneralMultibrot.UnboundedCenterHeightCusp

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualCuspReturn
open UnboundedActualArmCusp UnboundedActualCuspPeriod UnboundedActualCuspCorrection
open UnboundedCenterGeometry (cay)
open UnboundedCenterPick (Radial)
open UnboundedCuspRadialTransfer
open GeneralMultibrot.CanonicalDeckStrip (sg gs sg_im gs_norm sg_gs gs_sg sg_diff gs_diff add_I_ne)
open Function.Periodic (qParam)
set_option maxHeartbeats 1500000

def uncay (η : ℂ) (y : ℝ) (u : ℂ) : ℂ := (y:ℂ)*sg η u

lemma divheight_mem {y : ℝ} (hy : 0<y) {z : ℂ} (hz : z∈U) : z/(y:ℂ)∈U := by
  change 0<(z/(y:ℂ)).im
  rw [Complex.div_ofReal_im]
  exact div_pos hz hy

lemma cay_eq_gs {η : ℂ} {y : ℝ} (hy : 0<y) {z : ℂ} (hz : z∈U) :
    cay η y z=gs η (z/(y:ℂ)) := by
  have hyc : (y:ℂ)≠0 := Complex.ofReal_ne_zero.2 hy.ne'
  have hden1 := add_I_ne (divheight_mem hy hz)
  have hden2 : z+Complex.I*y≠0 := by
    intro h
    have hh := congrArg Complex.im h
    simp [Complex.add_im,Complex.mul_im] at hh
    change 0<z.im at hz
    linarith
  unfold cay gs
  field_simp [hyc,hden1,hden2]

lemma cay_mem {η : ℂ} (hη : ‖η‖=1) {y : ℝ} (hy : 0<y) :
    MapsTo (cay η y) U (ball 0 1) := by
  intro z hz
  rw [cay_eq_gs hy hz,mem_ball_zero_iff]
  exact gs_norm hη (divheight_mem hy hz)

lemma uncay_mem {η : ℂ} (hη : ‖η‖=1) {y : ℝ} (hy : 0<y) :
    MapsTo (uncay η y) (ball 0 1) U := by
  intro u hu
  apply scale_mem _ hy
  exact sg_im hη (mem_ball_zero_iff.1 hu)

lemma cay_diff {η : ℂ} {y : ℝ} (hy : 0<y) : DifferentiableOn ℂ (cay η y) U := by
  have hh := gs_diff (u:=η)
  exact (hh.comp (by fun_prop : DifferentiableOn ℂ (fun z : ℂ=>z/(y:ℂ)) U)
    (fun z hz=>divheight_mem hy hz)).congr (fun z hz=>cay_eq_gs hy hz)

lemma uncay_diff {η : ℂ} (hη : ‖η‖=1) {y : ℝ} :
    DifferentiableOn ℂ (uncay η y) (ball 0 1) := (sg_diff hη).const_mul _

lemma uncay_cay {η : ℂ} (hη : ‖η‖=1) {y : ℝ} (hy : 0<y) {z : ℂ} (hz : z∈U) :
    uncay η y (cay η y z)=z := by
  unfold uncay
  rw [cay_eq_gs hy hz,sg_gs hη (divheight_mem hy hz),mul_comm,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hy.ne')]

lemma cay_uncay {η : ℂ} (hη : ‖η‖=1) {y : ℝ} (hy : 0<y) {u : ℂ} (hu : u∈ball (0:ℂ) 1) :
    cay η y (uncay η y u)=u := by
  rw [cay_eq_gs hy (uncay_mem hη hy hu)]
  unfold uncay
  rw [mul_comm,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 hy.ne'),gs_sg hη (mem_ball_zero_iff.1 hu)]

lemma uncay_radial {η : ℂ} (hη : ‖η‖=1) {y : ℝ} {s : ℝ} (hs : s<1) :
    uncay η y ((s:ℂ)*η)=Complex.I*(y:ℂ)*((1+(s:ℂ))/(1-(s:ℂ))) := by
  have hη0 : η≠0 := norm_ne_zero_iff.1 (by rw [hη];norm_num)
  have hsC : (1-(s:ℂ))≠0 := sub_ne_zero.2 (by exact_mod_cast hs.ne')
  unfold uncay sg
  rw [show η-(s:ℂ)*η=η*(1-(s:ℂ)) by ring]
  field_simp [hη0,hsC]
  ring

theorem radial_from_actual_cusp_correction {e : ℕ} (he : 0<e)
    {R H : ℂ→ℂ} {η η' : ℂ} {y y' : ℝ}
    (hη : ‖η‖=1) (hη' : ‖η'‖=1) (hy : 0<y) (hy' : 0<y')
    (hH : DifferentiableOn ℂ H (ball 0 1))
    (hEq : ∀ z∈U,R (cay η y z)=cay η' y' (z/(e:ℂ)+H (qParam e z))) :
    Radial R η η' ((e:ℝ)*y'/y) := by
  let Z := fun s : ℝ=>Complex.I*(y:ℂ)*((1+(s:ℂ))/(1-(s:ℂ)))
  let l := 𝓝[<] (1:ℝ)
  have hReal : Tendsto (fun s : ℝ=>2*y/(1-s)-y) l atTop := by
    have h1 : Tendsto (fun s : ℝ=>1-s) l (𝓝[>] (0:ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_,eventually_mem_nhdsWithin.mono fun s (hs:s<1)=>by simp;linarith⟩
      have h : Continuous (fun s : ℝ=>1-s) := by fun_prop
      simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s : ℝ=>2*y/(1-s)) l atTop := by
      simpa [div_eq_mul_inv,Function.comp_def] using (tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity : 0<2*y)).comp h1
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-y) h2
  have hZim : ∀ s : ℝ,s<1→(Z s).im=2*y/(1-s)-y := by
    intro s hs
    have hc : (1+(s:ℂ))/(1-(s:ℂ))=(((1+s)/(1-s):ℝ):ℂ) := by push_cast; rfl
    calc (Z s).im = y*((1+s)/(1-s)) := by
           unfold Z
           rw [hc,mul_assoc,←Complex.ofReal_mul]
           simp only [Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,Complex.ofReal_re]
      _ = _ := by field_simp [sub_ne_zero.2 hs.ne'];ring
  have hZto : Tendsto Z l (comap im atTop) := by
    rw [tendsto_comap_iff]
    exact hReal.congr' (eventually_mem_nhdsWithin.mono fun s hs=>(hZim s hs).symm)
  have heR : 0<(e:ℝ) := Nat.cast_pos.mpr he
  have hq := (Function.Periodic.qParam_tendsto heR).comp hZto
  have hHto := ((hH.differentiableAt (ball_mem_nhds _ one_pos)).continuousAt.tendsto.comp
    (hq.mono_right nhdsWithin_le_nhds))
  have hSmall : Tendsto (fun s : ℝ=>((1-s:ℝ):ℂ)*H (qParam e (Z s))) l (𝓝 0) := by
    have h : Continuous (fun s : ℝ=>((1-s:ℝ):ℂ)) := by fun_prop
    have ht : Tendsto (fun s : ℝ=>((1-s:ℝ):ℂ)) l (𝓝 0) := by simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
    simpa using ht.mul hHto
  apply radial_from_cusp_scale (H:=fun w : ℂ=>H (qParam e (Z w.re))) hη' hy hy' heR (by simpa using hSmall)
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<1)] with s hs
  have hu : (s:ℂ)*η∈ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_mul,hη,mul_one,Complex.norm_real,Real.norm_of_nonneg hs.1.le]
    exact hs.2
  have huEq : uncay η y ((s:ℂ)*η)=Z s := uncay_radial hη hs.2
  have hZu : Z s∈U := huEq ▸ uncay_mem hη hy hu
  have h := hEq _ hZu
  rw [←huEq,cay_uncay hη hy hu] at h
  simpa [Z,huEq] using h

/-- Apply to an actual based inverse and two correctly marked lifted
arms. Exact normalized correction and angular derivative are outputs;
their hypotheses are only the actual power relation of the two arms. -/
theorem actual_based_inverse_cusp_data {e : ℕ} (he : 0<e)
    {R τ₀ τ₁ : ℂ→ℂ} {η η' : ℂ} {y y' : ℝ}
    (hη : ‖η‖=1) (hη' : ‖η'‖=1) (hy : 0<y) (hy' : 0<y')
    (hR : DifferentiableOn ℂ R (ball 0 1)) (hRm : MapsTo R (ball 0 1) (ball 0 1))
    (hτ₀ : DifferentiableOn ℂ τ₀ (ball 0 1)) (hτ₁ : DifferentiableOn ℂ τ₁ (ball 0 1))
    (hτ₀im : ∀ t∈ball (0:ℂ) 1,0≤(τ₀ t).im)
    (hτ₁im : ∀ t∈ball (0:ℂ) 1,0≤(τ₁ t).im)
    (hArm : ∀ s : ℝ,0<s→R (cay η y (Complex.I*(e*s:ℝ)+τ₀ (tReal (e*s))))=
      cay η' y' (Complex.I*s+τ₁ (tReal s))) :
    ∃ H : ℂ→ℂ,DifferentiableOn ℂ H (ball 0 1) ∧
      (∀ t∈ball (0:ℂ) 1,0≤(H t).im) ∧
      (∀ z∈U,R (cay η y z)=cay η' y' (z/(e:ℂ)+H (qParam e z))) ∧
      (∀ s : ℝ,0<s→τ₁ (tReal s)=τ₀ (tReal (e*s))/(e:ℂ)+
        H (qParam e (Complex.I*(e*s:ℝ)+τ₀ (tReal (e*s))))) ∧
      Radial R η η' ((e:ℝ)*y'/y) := by
  have heR : 0<(e:ℝ) := Nat.cast_pos.2 he
  let Φ := fun z=>uncay η' y' (R (cay η y z))
  have hΦ : DifferentiableOn ℂ Φ U :=
    (uncay_diff hη').comp (hR.comp (cay_diff hy) (cay_mem hη hy)) (hRm.comp (cay_mem hη hy))
  have hΦm : MapsTo Φ U U := (uncay_mem hη' hy').comp (hRm.comp (cay_mem hη hy))
  have hA : ∀ s : ℝ,0<s→Φ (Complex.I*(e*s:ℝ)+τ₀ (tReal (e*s)))=Complex.I*s+τ₁ (tReal s) := by
    intro s hs
    have hz : Complex.I*s+τ₁ (tReal s)∈U := by
      have hh := φ_mem hτ₁im (imag_mem hs)
      rwa [φ_imag] at hh
    unfold Φ
    rw [hArm s hs,uncay_cay hη' hy' hz]
  obtain ⟨H,hH,hHim,hEq⟩ := actual_inverse_cusp_correction he hΦ hΦm hτ₀ hτ₁ hτ₀im hτ₁im hA
  have hRtrue : ∀ z∈U,R (cay η y z)=cay η' y' (z/(e:ℂ)+H (qParam e z)) := by
    intro z hz
    rw [←hEq z hz]
    unfold Φ
    exact (cay_uncay hη' hy' (hRm (cay_mem hη hy hz))).symm
  refine ⟨H,hH,hHim,hRtrue,?_,radial_from_actual_cusp_correction he hη hη' hy hy' hH hRtrue⟩
  intro s hs
  have hz : Complex.I*(e*s:ℝ)+τ₀ (tReal (e*s))∈U := by
    have hh := φ_mem hτ₀im (imag_mem (mul_pos heR hs))
    rwa [φ_imag] at hh
  have hh := (hEq _ hz).symm.trans (hA s hs)
  have heC : (e:ℂ)≠0 := Nat.cast_ne_zero.2 he.ne'
  push_cast at hh ⊢
  field_simp [heC] at hh ⊢
  linear_combination -hh

end GeneralMultibrot.UnboundedActualCuspReturn
