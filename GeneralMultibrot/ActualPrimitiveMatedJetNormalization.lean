/- Full degree-d critical jet of the actual mated germs, and an
exact locally continuous branch of the (d−1)-th root normalization.
No rotating subsequences or arbitrary changing affine scales. -/
module
public import GeneralMultibrot.ActualPrimitiveMatedCriticalOrder
public import GeneralMultibrot.ActualPrimitiveBanachSlice
public import Mathlib.Analysis.Calculus.Deriv.CompMul
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Asymptotics
open GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveMatedCriticalOrder GeneralMultibrot.ActualPrimitiveBanachSlice
namespace GeneralMultibrot.ActualPrimitiveMatedJetNormalization
set_option maxHeartbeats 2400000

theorem actual_iteratedDeriv_scale (F:ℂ→ℂ)(u:ℂ)(n:ℕ)(z:ℂ):
    iteratedDeriv n (fun w=>F (u*w)) z=u^n*iteratedDeriv n F (u*z):=by
  induction n generalizing z with
  | zero=>simp
  | succ n ih=>
    rw [iteratedDeriv_succ]
    have he:(iteratedDeriv n (fun w=>F (u*w)))=fun w=>u^n*iteratedDeriv n F (u*w):=funext ih
    rw [he,deriv_const_mul_field,deriv_comp_mul_left,pow_succ,iteratedDeriv_succ,smul_eq_mul]
    ring

theorem actual_iteratedDeriv_sub_critical_value (F:ℂ→ℂ){n:ℕ}(hn:0<n):
    iteratedDeriv n (fun z=>F z-F 0) 0=iteratedDeriv n F 0:=by
  rw [show (fun z=>F z-F 0)=(fun z=>-F 0+F z) from funext fun z=>by ring]
  exact iteratedDeriv_const_add hn (-(F 0))

theorem actual_mated_critical_derivatives {d:ℕ}(hd:2≤d){a:ℂ}
    (D:ℂ≃ₜℂ)(h0:D 0=0)(hG:AnalyticAt ℂ (conjugateIter d a D) 0):
    (∀i:ℕ,0 < i → i < d → iteratedDeriv i (conjugateIter d a D) 0=0)∧
      iteratedDeriv d (conjugateIter d a D) 0≠0:=by
  let F:=conjugateIter d a D
  have hA:AnalyticAt ℂ (fun z=>F z-F 0) 0:=hG.sub analyticAt_const
  have hOrd:=actual_mated_critical_order hd D h0 hG
  have hD:=(analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hA).1 hOrd
  exact ⟨fun i hi hid=>by rw [←actual_iteratedDeriv_sub_critical_value F hi];exact hD.1 i hid,
    by rw [←actual_iteratedDeriv_sub_critical_value F (by omega:d>0)];exact hD.2⟩

theorem actual_normalized_jet_remainder {d:ℕ}(hd:0<d){F:ℂ→ℂ}(hF:AnalyticAt ℂ F 0)
    (h1:∀i:ℕ,0 < i → i < d → iteratedDeriv i F 0=0)
    (h2:iteratedDeriv d F 0=(d.factorial:ℂ)):Nrm d F:=by
  let R:ℂ→ℂ:=fun z=>F z-F 0-z^d
  have hR:AnalyticAt ℂ R 0:=(hF.sub analyticAt_const).sub (analyticAt_id.pow d)
  have hOrd:((d+1:ℕ):ℕ∞)≤analyticOrderAt R 0:=by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hR).2
    intro i hi
    by_cases hzero:i=0
    · subst i;simp [R,zero_pow hd.ne']
    · have hip : 0 < i :=Nat.pos_of_ne_zero hzero
      have hA:ContDiffAt ℂ i (fun z:ℂ=>F z-F 0) 0:=(hF.sub analyticAt_const).contDiffAt
      have hP:ContDiffAt ℂ i (fun z:ℂ=>z^d) 0:=(analyticAt_id.pow d).contDiffAt
      change iteratedDeriv i (fun z:ℂ=>F z-F 0-z^d) 0=0
      rw [iteratedDeriv_fun_sub hA hP,
        actual_iteratedDeriv_sub_critical_value F hip,iteratedDeriv_fun_pow_zero]
      by_cases he:i=d
      · subst i;simp [h2]
      · rw [if_neg he,h1 i hip (by omega)]; norm_num
  obtain ⟨Q,hQ,hEq⟩:=(natCast_le_analyticOrderAt hR).1 hOrd
  have hQ1:Q=O[𝓝 0] (fun _ :ℂ=>(1:ℂ)):=hQ.continuousAt.tendsto.isBigO_one ℂ
  have hE : (fun z:ℂ=>z^(d+1)*Q z)=O[𝓝 0] (fun z:ℂ=>z^(d+1)):=
    by simpa using (Asymptotics.isBigO_refl (fun z:ℂ=>z^(d+1)) (𝓝 0)).mul hQ1
  have hEq':R=ᶠ[𝓝 0](fun z:ℂ=>z^(d+1)*Q z):=
    hEq.mono (fun z hz=>by simpa only[sub_zero,smul_eq_mul] using hz)
  exact hE.congr' hEq'.symm Filter.EventuallyEq.rfl

theorem actual_scaling_normalizes_critical_jet {d:ℕ}(hd:2≤d){F:ℂ→ℂ}(hF:AnalyticAt ℂ F 0)
    (h1:∀i:ℕ,0 < i → i < d → iteratedDeriv i F 0=0){u:ℂ}(hu:u≠0)
    (hScale:u^(d-1)=iteratedDeriv d F 0/(d.factorial:ℂ)):
    Nrm d (fun z=>u*F (u⁻¹*z)):=by
  have hIn:AnalyticAt ℂ (fun z:ℂ=>u⁻¹*z) 0:=analyticAt_const.mul analyticAt_id
  have hF':AnalyticAt ℂ F ((fun z:ℂ=>u⁻¹*z) 0):=by simpa only [mul_zero] using hF
  have hFa:AnalyticAt ℂ (fun z=>u*F (u⁻¹*z)) 0:=analyticAt_const.mul (hF'.comp hIn)
  -- The scale is determined by the genuinely nonzero d-jet.
  have hS(i:ℕ):iteratedDeriv i (fun z=>u*F (u⁻¹*z)) 0=
      u*(u⁻¹)^i*iteratedDeriv i F 0:=by
    rw [iteratedDeriv_const_mul_field,actual_iteratedDeriv_scale, mul_zero];ring
  apply actual_normalized_jet_remainder (by omega:d>0) hFa
  · intro i hi hid;rw [hS,h1 i hi hid,mul_zero]
  · rw [hS]
    have hdF:(d.factorial:ℂ)≠0:=by exact_mod_cast d.factorial_ne_zero
    have hEq:iteratedDeriv d F 0=u^(d-1)*(d.factorial:ℂ):=((eq_div_iff hdF).mp hScale).symm
    rw [hEq,inv_pow]
    have hh:u*u^(d-1)=u^d:=by rw [←pow_succ',Nat.sub_add_cancel (by omega:1≤d)]
    calc u*(u^d)⁻¹*(u^(d-1)*(d.factorial:ℂ))=
        (u*u^(d-1))*(u^d)⁻¹*(d.factorial:ℂ):=by ring
      _=_:=by rw [hh,mul_inv_cancel₀ (pow_ne_zero d hu),one_mul]

/-- The correct local branch of the normalizing scale, with its
literal limit, for any fixed nonzero root at the limiting jet. -/
theorem actual_continuous_normalizing_scale {d:ℕ}(hd:2≤d){b:ℕ→ℂ}{b₀ u:ℂ}
    (hb:Tendsto b atTop (𝓝 b₀))(hb0:∀j,b j≠0)(hu:u≠0)(hScale:u^(d-1)=b₀):
    ∃v:ℕ→ℂ,Tendsto v atTop (𝓝 u)∧(∀j,v j≠0)∧∀j,(v j)^(d-1)=b j:=by
  have hB0:b₀≠0:=hScale ▸ pow_ne_zero (d-1) hu
  let v(j:ℕ):ℂ:=u*Complex.exp (Complex.log (b j/b₀)/((d-1:ℕ):ℂ))
  have hn:((d-1:ℕ):ℂ)≠0:=by exact_mod_cast (by omega:d-1≠0)
  have hratio:Tendsto (fun j=>b j/b₀) atTop (𝓝 (1:ℂ)):=by
    have h:=hb.div_const b₀
    rwa [div_self hB0] at h
  have hLog:ContinuousAt Complex.log 1:=continuousAt_clog one_mem_slitPlane
  have hLim: Tendsto (fun j=>Complex.log (b j/b₀)) atTop (𝓝 (0:ℂ)):=by
    have h:=hLog.tendsto.comp hratio
    rwa [Complex.log_one] at h
  refine ⟨v,?_,fun j=>mul_ne_zero hu (Complex.exp_ne_zero _),fun j=>?_⟩
  · have h:=((Complex.continuous_exp.tendsto (0/((d-1:ℕ):ℂ))).comp (hLim.div_const _)).const_mul u
    simpa only [zero_div,Complex.exp_zero,mul_one,Function.comp_apply,v] using h
  · dsimp [v]
    rw [mul_pow,hScale,←Complex.exp_nat_mul]
    rw [mul_div_cancel₀ _ hn,Complex.exp_log (div_ne_zero (hb0 j) hB0)]
    exact (mul_div_cancel₀ _ hB0)
end GeneralMultibrot.ActualPrimitiveMatedJetNormalization
