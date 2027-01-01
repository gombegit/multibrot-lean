/-
Private GeneralMultibrot research development.
Actual angular derivative from the normalized puncture coordinate:
a local e-fold physical covering has inverse half-plane slope 1/e,
and hence disk radial derivative e·y'/y. No quadratic simplification.
-/
module
public import GeneralMultibrot.UnboundedCenterGeometry

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedCuspRadialTransfer
open UnboundedCenterGeometry UnboundedCenterPick
set_option maxHeartbeats 1000000

/-- Exact radial conversion for a varying bounded cusp correction.
Only the scaled vanishing of the correction is needed. -/
theorem radial_from_cusp_scale {F H : ℂ→ℂ} {η η' : ℂ}
    (hη' : ‖η'‖=1) {y y' e : ℝ} (hy : 0<y) (hy' : 0<y') (he : 0<e)
    (hSmall : Tendsto (fun s : ℝ=>((1-s:ℝ):ℂ)*H s) (𝓝[<] (1:ℝ)) (𝓝 0))
    (hEq : ∀ᶠ s : ℝ in 𝓝[<] (1:ℝ),F ((s:ℂ)*η)=
      cay η' y' (Complex.I*(y:ℂ)*((1+(s:ℂ))/(1-(s:ℂ)))/(e:ℂ)+H s)) :
    Radial F η η' (e*y'/y) := by
  let l := 𝓝[<] (1:ℝ)
  let T := fun s : ℝ=>((1-s:ℝ):ℂ)
  have hT : Tendsto T l (𝓝 0) := by
    have hh := (show ContinuousAt T 1 by unfold T;fun_prop).tendsto.mono_left (show l≤𝓝 1 from nhdsWithin_le_nhds)
    simpa [T] using hh
  let V := fun s : ℝ=>Complex.I*(y:ℂ)*(1+(s:ℂ))/(e:ℂ)+T s*H s
  let v₀ := Complex.I*((2*y/e:ℝ):ℂ)
  have hv₀ : v₀≠0 := by unfold v₀;exact mul_ne_zero I_ne_zero (ofReal_ne_zero.2 (by positivity : 0<2*y/e).ne')
  have hV : Tendsto V l (𝓝 v₀) := by
    have ht := (show Continuous (fun s : ℝ=>Complex.I*(y:ℂ)*(1+(s:ℂ))/(e:ℂ)) by fun_prop).continuousAt (x:=1)
    have hf : Tendsto (fun s : ℝ=>Complex.I*(y:ℂ)*(1+(s:ℂ))/(e:ℂ)) l (𝓝 v₀) := by
      convert ht.tendsto.mono_left (show l≤𝓝 1 from nhdsWithin_le_nhds) using 1
      apply congrArg nhds
      unfold v₀
      push_cast
      ring
    simpa [V,T] using hf.add hSmall
  let A := fun s : ℝ=>V s-Complex.I*y'*T s
  let B := fun s : ℝ=>V s+Complex.I*y'*T s
  have hA : Tendsto A l (𝓝 v₀) := by simpa [A] using hV.sub (hT.const_mul (Complex.I*y'))
  have hB : Tendsto B l (𝓝 v₀) := by simpa [B] using hV.add (hT.const_mul (Complex.I*y'))
  have hF : ∀ᶠ s : ℝ in l,F ((s:ℂ)*η)=η'*(A s/B s) := by
    filter_upwards [hEq,self_mem_nhdsWithin,hB.eventually_ne hv₀] with s hs ht hb
    have htn : (1-(s:ℂ))≠0 := by
      apply sub_ne_zero.2
      exact_mod_cast (show (1:ℝ)≠s from by exact ne_of_gt ht)
    rw [hs]
    unfold cay A B V T
    push_cast
    have hDen : Complex.I*(y:ℂ)*((1+(s:ℂ))/(1-(s:ℂ)))/(e:ℂ)+H s+Complex.I*y'≠0 := by
      intro h
      apply hb
      unfold B V T
      push_cast
      field_simp [htn,ofReal_ne_zero.2 he.ne'] at h ⊢
      linear_combination h
    congr 1
    field_simp [hDen,htn,ofReal_ne_zero.2 he.ne']
  have hFto : Tendsto (fun s : ℝ=>F ((s:ℂ)*η)) l (𝓝 η') := by
    have hh := (hA.div hB hv₀).const_mul η'
    have h' : Tendsto (fun s=>η'*(A s/B s)) l (𝓝 η') := by
      change Tendsto (fun s=>η'*(A s/B s)) l _ at hh
      simpa only [div_self hv₀,mul_one] using hh
    exact h'.congr' (hF.mono (fun _ h=>h.symm))
  have hRatio : Tendsto (fun s : ℝ=>(1-‖F ((s:ℂ)*η)‖^2)/(1-s)) l (𝓝 (2*e*y'/y)) := by
    have hNum := (continuous_im.continuousAt.tendsto.comp hV).const_mul (4*y')
    have hDen := hB.norm.pow 2
    have hD0 : ‖v₀‖^2≠0 := pow_ne_zero _ (norm_ne_zero_iff.2 hv₀)
    have hh := hNum.div hDen hD0
    have hlim : Tendsto (fun s=>4*y'*(V s).im/‖B s‖^2) l (𝓝 (2*e*y'/y)) := by
      change Tendsto (fun s=>4*y'*(V s).im/‖B s‖^2) l _ at hh
      convert hh using 1
      apply congrArg nhds
      unfold v₀
      rw [Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,one_mul,zero_add,
        norm_mul,norm_I,one_mul,norm_real,Real.norm_of_nonneg (by positivity)]
      field_simp [he.ne',hy.ne']
      ring
    apply hlim.congr'
    filter_upwards [hF,self_mem_nhdsWithin,hB.eventually_ne hv₀] with s hs ht hb
    have htn : 1-s≠0 := sub_ne_zero.2 (ne_of_gt ht)
    have hBn : ‖B s‖≠0 := norm_ne_zero_iff.2 hb
    rw [hs,norm_mul,hη',one_mul,norm_div]
    rw [div_pow]
    field_simp [htn,hBn,pow_ne_zero 2 hBn]
    have hAB : ‖B s‖^2-‖A s‖^2=4*y'*(V s).im*(1-s) := by
      unfold A B T
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
        Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
      ring
    linarith
  have hSum : Tendsto (fun s : ℝ=>1+‖F ((s:ℂ)*η)‖) l (𝓝 2) := by
    have hh := hFto.norm.const_add 1
    rw [hη'] at hh
    norm_num at hh ⊢
    exact hh
  have hDiv := hRatio.div hSum (by norm_num : (2:ℝ)≠0)
  have hDer : Tendsto (fun s : ℝ=>(1-‖F ((s:ℂ)*η)‖)/(1-s)) l (𝓝 (e*y'/y)) := by
    have h' : Tendsto (fun s : ℝ=>((1-‖F ((s:ℂ)*η)‖^2)/(1-s))/(1+‖F ((s:ℂ)*η)‖)) l (𝓝 (e*y'/y)) := by
      convert hDiv using 1
      apply congrArg nhds
      ring
    apply h'.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsn : 1-s≠0 := sub_ne_zero.2 (ne_of_gt hs)
    field_simp [hsn,show (1+‖F ((s:ℂ)*η)‖)≠0 by positivity]
    ring
  exact ⟨hFto,hDer⟩

end GeneralMultibrot.UnboundedCuspRadialTransfer
