/- The actual normalized Taylor-frame critical value and the
actual boundary coefficient provide the two moving nonzero marks.
Uniform QC compactness preserves these exact marks on the SAME
ultrafilter and gives joint forward/inverse convergence after
undoing the genuine affine normalization. -/
module
public import GeneralMultibrot.ActualPrimitiveNormalizedQCUltrafilter
public import GeneralMultibrot.ActualPrimitiveSmallQCStripUniform
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveNormalizedQCUltrafilter
namespace GeneralMultibrot.ActualPrimitiveMovingAnchorsQCUltrafilter
set_option maxHeartbeats 1800000

theorem actual_moving_anchors_QC_ultrafilter
    {ι:Type*}(l:Ultrafilter ι){J:ι→ℂ≃ₜℂ}{K:ℝ}
    (hJ:∀j,IsQCGeometric (J j) K)(hJ0:∀j,J j 0=0)
    (x y:ι→ℂ)(hx:∀j,x j≠0)(hy:∀j,y j≠0)(hMark:∀j,J j (x j)=y j)
    {x₀ y₀:ℂ}(hx₀:x₀≠0)(hy₀:y₀≠0)
    (hX:Tendsto x l (𝓝 x₀))(hY:Tendsto y l (𝓝 y₀)):
    ∃J₀:ℂ≃ₜℂ,IsQCGeometric J₀ K∧J₀ 0=0∧J₀ x₀=y₀∧
      (∀z:ℂ,Tendsto (fun u:ι × ℂ=>J u.1 u.2) (l×ˢ𝓝 z) (𝓝 (J₀ z)))∧
      (∀z:ℂ,Tendsto (fun u:ι × ℂ=>(J u.1).symm u.2) (l×ˢ𝓝 z) (𝓝 (J₀.symm z))):=by
  let D(j:ι):ℂ≃ₜℂ:=(Homeomorph.mulLeft₀ (x j) (hx j)).trans
    ((J j).trans (Homeomorph.mulLeft₀ (y j)⁻¹ (inv_ne_zero (hy j))))
  have hDef(j:ι)(z:ℂ):D j z=(y j)⁻¹*J j (x j*z):=rfl
  have hDInv(j:ι)(z:ℂ):(D j).symm z=(x j)⁻¹*(J j).symm (y j*z):=by
    change (x j)⁻¹*(J j).symm (((y j)⁻¹)⁻¹*z)=_
    rw[inv_inv]
  have hD(j:ι):IsQCGeometric (D j) K:=by
    have h:=isQCGeometric_affine_comp (isQCGeometric_comp_affine (hJ j) (hx j) 0)
      (d:=0) (inv_ne_zero (hy j))
    convert h using 1
    funext z
    rw[hDef]
    simp [affineMap,Function.comp_apply]
  have hD0(j:ι):D j 0=0:=by rw[hDef,mul_zero,hJ0,mul_zero]
  have hD1(j:ι):D j 1=1:=by rw[hDef,mul_one,hMark,inv_mul_cancel₀ (hy j)]
  obtain ⟨E,hE,hE0,hE1,hJE,hJEI⟩:=actual_normalized_QC_ultrafilter_pair l hD hD0 hD1
  let J₀:ℂ≃ₜℂ:=(Homeomorph.mulLeft₀ x₀⁻¹ (inv_ne_zero hx₀)).trans
    (E.trans (Homeomorph.mulLeft₀ y₀ hy₀))
  have hDef₀(z:ℂ):J₀ z=y₀*E (x₀⁻¹*z):=rfl
  have hInv₀(z:ℂ):J₀.symm z=x₀*E.symm (y₀⁻¹*z):=by
    change (x₀⁻¹)⁻¹*E.symm (y₀⁻¹*z)=_
    rw[inv_inv]
  have hJ₀: IsQCGeometric J₀ K:=by
    have h:=isQCGeometric_affine_comp (isQCGeometric_comp_affine hE (inv_ne_zero hx₀) 0)
      (d:=0) hy₀
    convert h using 1
    funext z
    rw[hDef₀]
    simp [affineMap,Function.comp_apply]
  refine ⟨J₀,hJ₀,?_,?_,?_,?_⟩
  · rw[hDef₀,mul_zero,hE0,mul_zero]
  · rw[hDef₀,inv_mul_cancel₀ hx₀,hE1,mul_one]
  · intro z
    have hArg:Tendsto (fun u:ι × ℂ=>(x u.1)⁻¹*u.2) (l×ˢ𝓝 z) (𝓝 (x₀⁻¹*z)):=
      ((hX.comp tendsto_fst).inv₀ hx₀).mul tendsto_snd
    have hEval: Tendsto (fun u:ι × ℂ=>D u.1 ((x u.1)⁻¹*u.2)) (l×ˢ𝓝 z) (𝓝 (E (x₀⁻¹*z))):=
      (hJE _).comp (tendsto_fst.prodMk hArg)
    rw[hDef₀]
    exact ((hY.comp tendsto_fst).mul hEval).congr (fun u=>by
      rw[Function.comp_apply,hDef,←mul_assoc,mul_inv_cancel₀ (hy u.1),one_mul,←mul_assoc,mul_inv_cancel₀ (hx u.1),one_mul])
  · intro z
    have hArg:Tendsto (fun u:ι × ℂ=>(y u.1)⁻¹*u.2) (l×ˢ𝓝 z) (𝓝 (y₀⁻¹*z)):=
      ((hY.comp tendsto_fst).inv₀ hy₀).mul tendsto_snd
    have hEval:Tendsto (fun u:ι × ℂ=>(D u.1).symm ((y u.1)⁻¹*u.2)) (l×ˢ𝓝 z) (𝓝 (E.symm (y₀⁻¹*z))):=
      (hJEI _).comp (tendsto_fst.prodMk hArg)
    rw[hInv₀]
    exact ((hX.comp tendsto_fst).mul hEval).congr (fun u=>by
      rw[Function.comp_apply,hDInv,←mul_assoc,mul_inv_cancel₀ (hx u.1),one_mul,←mul_assoc,mul_inv_cancel₀ (hy u.1),one_mul])

end GeneralMultibrot.ActualPrimitiveMovingAnchorsQCUltrafilter
