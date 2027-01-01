/- Once actual marked hybrid/external gluing supplies a global QC
map conformal off the same fill, normalized germ uniqueness has
only the finite root-of-unity ambiguity. A genuine normalized
local branch or a shared nonzero mark removes it.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveHybridExteriorAffine
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.LocalDegree
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Asymptotics MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveHybridExteriorAffine
open GeneralMultibrot.ActualPrimitiveBanachSlice
namespace GeneralMultibrot.ActualPrimitiveMatedNormalizedUniqueness
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Origin-fixing affine conjugacy of two degree-d normalized
germs is necessarily multiplication by a (d−1)-st root of unity. -/
theorem actual_normalized_scale_root {d:ℕ}(hd:2≤d)
    {f g:ℂ→ℂ}(hf:Nrm d f)(hg:Nrm d g)
    {«λ»:ℂ}(hLam:«λ»≠0)(hConj:∀ᶠ z in 𝓝 (0:ℂ),g («λ»*z)=«λ»*f z):
    «λ»^(d-1)=1:=by
  have h0:g 0=«λ»*f 0:=by simpa using hConj.self_of_nhds
  have hfO:(fun z=>f z-f 0-z^d)=o[𝓝 (0:ℂ)] fun z=>z^d:=
    hf.trans_isLittleO (isLittleO_pow_pow (𝕜:=ℂ) (Nat.lt_succ_self d))
  have hgO:(fun z=>g z-g 0-z^d)=o[𝓝 (0:ℂ)] fun z=>z^d:=
    hg.trans_isLittleO (isLittleO_pow_pow (𝕜:=ℂ) (Nat.lt_succ_self d))
  have hT:Tendsto (fun z:ℂ=>«λ»*z) (𝓝 0) (𝓝 0):=by
    simpa using (show Continuous (fun z:ℂ=>«λ»*z) by fun_prop).tendsto 0
  have hgS:(fun z=>g («λ»*z)-g 0-(«λ»*z)^d)=o[𝓝 (0:ℂ)] fun z=>z^d:=by
    apply IsLittleO.of_const_mul_right (c:=«λ»^d)
    simpa only[Function.comp_def,mul_pow] using hgO.comp_tendsto hT
  have hDiff:(fun z:ℂ=>(«λ»-«λ»^d)*z^d)=o[𝓝 (0:ℂ)] fun z=>z^d:=by
    apply (hgS.sub (hfO.const_mul_left «λ»)).congr'
    · filter_upwards[hConj] with z hz
      rw[hz,h0,mul_pow]
      ring
    · exact EventuallyEq.rfl
  have he:«λ»-«λ»^d=0:=by
    by_contra hn
    have hself:(fun z:ℂ=>z^d)=o[𝓝 (0:ℂ)] fun z=>z^d:=by
      simpa [←mul_assoc,inv_mul_cancel₀ hn] using hDiff.const_mul_left («λ»-«λ»^d)⁻¹
    have hfreq:∃ᶠ z:ℂ in 𝓝 (0:ℂ),z^d≠0:=
      (show ∀ᶠ z:ℂ in 𝓝[≠] 0, z^d ≠ 0 from by
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact pow_ne_zero d hz).frequently.filter_mono nhdsWithin_le_nhds
    exact isLittleO_irrefl hfreq hself
  have hPow:«λ»^d=«λ»:=sub_eq_zero.1 he |>.symm
  apply mul_left_cancel₀ hLam
  rw[←pow_succ',Nat.sub_add_cancel (by omega:1≤d),mul_one,hPow]

/-- A fixed small neighborhood of 1 contains no other possible
normalization rotation. A local labeled branch can therefore
remove the ambiguity without inventing a second physical mark. -/
theorem actual_normalization_rotation_isolated {d:ℕ}(hd:2≤d):
    ∃δ>0,∀«λ»:ℂ,«λ»∈ball (1:ℂ) δ→«λ»^(d-1)=1→«λ»=1:=by
  let f:ℂ→ℂ:=fun z=>z^(d-1)
  have hA:AnalyticAt ℂ f 1:=analyticAt_id.pow _
  have hD:deriv f 1≠0:=by
    have h:=((hasDerivAt_id (1:ℂ)).pow (d-1)).deriv
    change deriv f 1=(d-1:ℕ) * (1:ℂ)^(d-1-1) * 1 at h
    rw[h,one_pow,mul_one,mul_one]
    exact_mod_cast (by omega:d-1≠0)
  obtain ⟨U,hU,hI⟩:=(TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hA).2 hD
  obtain ⟨δ,hδ,hSub⟩:=Metric.mem_nhds_iff.1 hU
  exact ⟨δ,hδ,fun «λ» hLam hPow=>hI (hSub hLam) (hSub (mem_ball_self hδ)) (by simpa[f] using hPow)⟩

/-- Exact identity after the ACTUAL global hybrid/external glue.
The affine scale is proved, then tested against the SAME local
normalization branch; external equality alone is not enough. -/
theorem actual_normalized_mated_glued_identity
    {d:ℕ}(hd:2≤d){f g:ℂ→ℂ}(hf:Nrm d f)(hg:Nrm d g)
    {K:Set ℂ}(hK:IsCompact K){F H:ℂ≃ₜℂ}{β γ:BeltramiCoeff}
    (hF:IsQCAnalytic F β)(hH:IsQCAnalytic H γ)
    (hEq:EqOn F H K)(hHybrid:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ H z)
    (hExterior:DifferentiableOn ℂ F Kᶜ)(hF0:F 0=0)
    (hConj:∀ᶠ z in 𝓝 (0:ℂ),g (F z)=F (f z))
    {δ:ℝ}(hδ:∀«λ»:ℂ,«λ»∈ball (1:ℂ) δ→«λ»^(d-1)=1→«λ»=1)
    (hBranch:F 1∈ball (1:ℂ) δ):
    (∀z,F z=z)∧f=ᶠ[𝓝 0]g:=by
  obtain ⟨«λ»,hLam,hAff⟩:=actual_hybrid_external_glued_affine hK hF hH hEq hHybrid hExterior
  have hScale(z:ℂ):F z=«λ»*z:=by rw[hAff,hF0,add_zero]
  have hConj':∀ᶠ z in 𝓝 (0:ℂ),g («λ»*z)=«λ»*f z:=by
    filter_upwards[hConj] with z hz
    simpa only[hScale] using hz
  have hPow:=actual_normalized_scale_root hd hf hg hLam hConj'
  have hLam1:«λ»=1:=hδ «λ» (by simpa only[hScale,mul_one] using hBranch) hPow
  have hId:∀z,F z=z:=fun z=>by rw[hScale,hLam1,one_mul]
  exact ⟨hId,hConj.mono fun z hz=>by simpa only[hId] using hz.symm⟩
end GeneralMultibrot.ActualPrimitiveMatedNormalizedUniqueness
