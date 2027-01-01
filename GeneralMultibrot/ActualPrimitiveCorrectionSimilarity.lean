/- Exact similarity transfer of a rotationally invariant smooth
correction. The physical derivative bound remains e, independent of
the possibly tiny critical-value scale Z. -/
module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped NNReal
namespace GeneralMultibrot.ActualPrimitiveCorrectionSimilarity
set_option maxHeartbeats 1000000

theorem actual_correction_similarity {d:ℕ}{Z:ℂ}(hZ:Z≠0)
    {φ:ℂ≃ₜℂ}{q:ℂ→ℂ}{C:Set ℂ}{e:ℝ}(he:0≤e)
    (hφ0:φ 0=0)(hφ:∀z,φ z=z+q z)(hq:ContDiff ℝ 1 q)
    (hSmall:∀z,‖fderiv ℝ q z‖≤e)(hOff:∀z∉C,φ z=z)
    (hRot:∀ω z:ℂ,ω^d=1→φ (ω*z)=ω*φ z):
    ∃ψ:ℂ≃ₜℂ,∃Q:ℂ→ℂ,
      ψ 0=0∧(∀z,ψ z=z+Q z)∧ContDiff ℝ 1 Q∧
      (∀z,‖fderiv ℝ Q z‖≤e)∧
      (∀z∉(fun w:ℂ=>Z*w) '' C,ψ z=z)∧
      (∀ω z:ℂ,ω^d=1→ψ (ω*z)=ω*ψ z)∧
      (∀z,ψ (Z*z)=Z*φ z):=by
  let H:=Homeomorph.mulLeft₀ Z hZ
  let ψ:=H.symm.trans (φ.trans H)
  let Q:ℂ→ℂ:=fun z=>Z*q (Z⁻¹*z)
  have hψ(z:ℂ):ψ z=Z*φ (Z⁻¹*z):=rfl
  have hQd:ContDiff ℝ 1 Q:=contDiff_const.mul (hq.comp (contDiff_const.mul contDiff_id))
  have hL:LipschitzWith ⟨e,he⟩ q:=
    lipschitzWith_of_nnNorm_fderiv_le (hq.differentiable (by norm_num))
      (fun z=>by exact_mod_cast hSmall z)
  have hQL:LipschitzWith ⟨e,he⟩ Q:=LipschitzWith.of_dist_le_mul (fun x y=>by
    have hh:=hL.dist_le_mul (Z⁻¹*x) (Z⁻¹*y)
    change dist (q (Z⁻¹*x)) (q (Z⁻¹*y))≤e*dist (Z⁻¹*x) (Z⁻¹*y) at hh
    rw[dist_eq_norm,dist_eq_norm,←mul_sub,norm_mul] at hh
    change dist (Z*q (Z⁻¹*x)) (Z*q (Z⁻¹*y))≤e*dist x y
    rw[dist_eq_norm,dist_eq_norm,←mul_sub,norm_mul]
    calc _≤‖Z‖*(e*(‖Z⁻¹‖*‖x-y‖)):=mul_le_mul_of_nonneg_left hh (norm_nonneg _)
      _=e*‖x-y‖:=by rw[norm_inv];field_simp[norm_ne_zero_iff.2 hZ] <;> ring)
  have hInv(z:ℂ):Z*(Z⁻¹*z)=z:=by rw[←mul_assoc,mul_inv_cancel₀ hZ,one_mul]
  refine ⟨ψ,Q,by rw[hψ,mul_zero,hφ0,mul_zero],?_,hQd,?_,?_,?_,?_⟩
  · intro z
    rw[hψ,hφ,mul_add,hInv]
  · intro z
    exact norm_fderiv_le_of_lipschitz ℝ hQL
  · intro z hz
    have hn:Z⁻¹*z∉C:=fun hw=>hz ⟨_,hw,hInv z⟩
    rw[hψ,hOff _ hn,hInv]
  · intro ω z hω
    rw[hψ,hψ,show Z⁻¹*(ω*z)=ω*(Z⁻¹*z) by ring,hRot _ _ hω]
    ring
  · intro z
    rw[hψ,←mul_assoc,inv_mul_cancel₀ hZ,one_mul]

end GeneralMultibrot.ActualPrimitiveCorrectionSimilarity
