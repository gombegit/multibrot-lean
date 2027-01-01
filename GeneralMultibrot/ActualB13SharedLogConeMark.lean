/- Retaining a literal real lift of the actual marked angular
limit in one globally chosen continuous logarithm. An actual
periodic/preperiodic cone determines the full branch, without
independent choices at the two ends of a cap. -/
module
public import GeneralMultibrot.ActualB13ContinuousExteriorCommonLog
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open scoped Real
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1600000

theorem actual_shared_log_cone_mark {L:ℂ→ℂ}{A r C:ℝ}
    (hL:ContinuousOn L exteriorLogHalf)(hr:0<r)(hC:0≤C)
    {p:ℂ}(hp:‖p‖=1){W:ℝ→ℂ}
    (hW:ContinuousOn W (Ioo 0 r))(hLim:Tendsto W (𝓝[>]0) (𝓝 0))
    (hEq:∀t∈Ioo 0 r,exp (L ((t:ℂ)+(2*Real.pi*A:ℝ)*I))=exp (W t)*p)
    (hCone:∀t∈Ioo 0 r,0<(W t).re∧‖W t‖≤C*(W t).re):
    ∃B:ℝ,let b:ℂ:=(2*Real.pi*B:ℝ)*I
      exp b=p ∧
      Tendsto (fun t:ℝ=>L ((t:ℂ)+(2*Real.pi*A:ℝ)*I)) (𝓝[>]0) (𝓝 b)∧
      (∀t∈Ioo 0 r,L ((t:ℂ)+(2*Real.pi*A:ℝ)*I)=W t+b∧
        0<(L ((t:ℂ)+(2*Real.pi*A:ℝ)*I)).re∧
        ‖L ((t:ℂ)+(2*Real.pi*A:ℝ)*I)-b‖≤C*(L ((t:ℂ)+(2*Real.pi*A:ℝ)*I)).re):=by
  let Z:ℝ→ℂ:=fun t=>(t:ℂ)+(2*Real.pi*A:ℝ)*I
  have hZ:MapsTo Z (Ioo 0 r) exteriorLogHalf:=by
    intro t ht
    change 0<(Z t).re
    simpa[Z,add_re,mul_re] using ht.1
  have hZc:Continuous Z:=by unfold Z;fun_prop
  let V:=L∘Z
  have hVc:ContinuousOn V (Ioo 0 r):=hL.comp hZc.continuousOn hZ
  have hp0:p≠0:=norm_ne_zero_iff.1 (hp.trans_ne one_ne_zero)
  let t₀:=r/2
  have ht₀:t₀∈Ioo 0 r:=⟨half_pos hr,half_lt_self hr⟩
  let z₀:=V t₀-W t₀
  have hExp:exp z₀=p:=by
    dsimp[z₀,V,Z]
    rw[exp_sub,hEq _ ht₀]
    field_simp
  have hRe:z₀.re=0:=by rw[←Real.exp_eq_one_iff,←norm_exp,hExp,hp]
  have hConst:∀t∈Ioo 0 r,V t=W t+z₀:=by
    intro t ht
    have H:=CanonicalWinding.log_unique isPreconnected_Ioo hVc
      (hW.add_const (log p)) (fun s hs=>by
        change exp (V s)=exp (W s+log p)
        rw[exp_add,exp_log hp0]
        exact hEq s hs) ht₀ ht
    dsimp[z₀]
    linear_combination H
  let B:=z₀.im/(2*Real.pi)
  have hB:z₀=((2*Real.pi*B:ℝ)*I):=by
    apply Complex.ext
    · simp[hRe,mul_re]
    · simp only[ofReal_mul,ofReal_ofNat,mul_im,mul_re,I_im,I_re,mul_zero,add_zero,
        sub_zero,ofReal_re,ofReal_im,mul_one,zero_mul]
      dsimp[B]
      field_simp [Real.two_pi_pos.ne']
  refine ⟨B,?_⟩
  dsimp only
  rw[←hB]
  refine ⟨hExp,?_,?_⟩
  · have HT:Tendsto (fun t=>W t+z₀) (𝓝[>]0) (𝓝 z₀):=by simpa using hLim.add_const z₀
    exact HT.congr' ((show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 r from Ioo_mem_nhdsGT hr).mono fun t ht=>(hConst t ht).symm)
  · intro t ht
    change V t=W t+z₀∧0<(V t).re∧‖V t-z₀‖≤C*(V t).re
    rw[hConst t ht,add_re,hRe,add_zero,add_sub_cancel_right]
    exact ⟨rfl,(hCone t ht).1,(hCone t ht).2⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
