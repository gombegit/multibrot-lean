/-  Normalize both the physical Side region and its literal collar maps
by one and the same affine similarity. The Side.size constants give
precisely Pie's two normalized size bounds. -/
module
public import GeneralMultibrot.ActualB13LiteralAnnularPie
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
namespace GeneralMultibrot.ActualNormalizedFilledEnd

def sideNormalizer (x:ℂ)(D:ℝ)(hD:0<D):ℂ≃ₜℂ:=
  (Homeomorph.subRight x).trans (Homeomorph.mulLeft₀ ((D:ℂ)⁻¹) (inv_ne_zero (Complex.ofReal_ne_zero.2 hD.ne')))

theorem side_normalizer_formula (x:ℂ)(D:ℝ)(hD:0<D)(z:ℂ):
    sideNormalizer x D hD z=(D:ℂ)⁻¹*(z-x):=rfl

theorem side_normalizer_inverse (x:ℂ)(D:ℝ)(hD:0<D)(z:ℂ):
    (sideNormalizer x D hD).symm z=(D:ℂ)*z+x:=by
  apply (sideNormalizer x D hD).injective
  rw[Homeomorph.apply_symm_apply,side_normalizer_formula,add_sub_cancel_right,
    ←mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hD.ne'),one_mul]

theorem actual_pie_normalizer_diam (x:ℂ){D:ℝ}(hD:0<D)(S:Set ℂ)(hS:IsBounded S):
    Metric.diam S≤D*Metric.diam ((sideNormalizer x D hD) '' S):=by
  let H:=sideNormalizer x D hD
  have hHb:IsBounded (H '' S):=by
    have HC:IsCompact (closure S):=hS.isCompact_closure
    exact ((HC.image H.continuous).isBounded).subset (image_mono subset_closure)
  refine Metric.diam_le_of_forall_dist_le (mul_nonneg hD.le Metric.diam_nonneg) ?_
  intro a ha b hb
  have h:=dist_le_diam_of_mem hHb (mem_image_of_mem H ha) (mem_image_of_mem H hb)
  have he:D*dist (H a) (H b)=dist a b:=by
    rw[dist_eq_norm,dist_eq_norm,side_normalizer_formula,side_normalizer_formula,←mul_sub,
      show a-x-(b-x)=a-b by ring,norm_mul,norm_inv,norm_real,Real.norm_of_nonneg hD.le,
      ←mul_assoc,mul_inv_cancel₀ hD.ne',one_mul]
  rw[←he]
  exact mul_le_mul_of_nonneg_left h hD.le

theorem actual_pie_normalized_inputs {ι:Type*}[Fintype ι]
    (A:ℂ≃ₜℂ)(B:ι→ℂ≃ₜℂ)(x:ℂ){D r R:ℝ}(hD:0<D)(hR:0<R)
    (hNest:∀i z,‖B i z‖<r→‖A z‖≤1/r)
    (hSib:∀i j,i≠j→∀z,‖B i z‖<r → r≤‖B j z‖)
    (hHolA:DifferentiableOn ℂ A.symm (pieAnn r))
    (hHolB:∀i,DifferentiableOn ℂ (B i).symm (pieAnn r))
    (hSize:∀z,‖A z‖<r→‖z-x‖<R*D)
    (hBigA:D/R≤diam {z:ℂ|‖A z‖=1})
    (hBigB:∀i,D/R≤diam {z:ℂ|‖B i z‖=1}):
    let H:=sideNormalizer x D hD
    let A' := H.symm.trans A
    let B' := fun i=>H.symm.trans (B i)
    pieDomain A' B' r=H '' pieDomain A B r∧
    (∀e w,pieCollar A' B' e w=H (pieCollar A B e w))∧
    (∀i z,‖B' i z‖<r→‖A' z‖≤1/r)∧
    (∀i j,i≠j→∀z,‖B' i z‖<r → r≤‖B' j z‖)∧
    DifferentiableOn ℂ A'.symm (pieAnn r)∧
    (∀i,DifferentiableOn ℂ (B' i).symm (pieAnn r))∧
    (∀z,‖A' z‖<r→‖z‖<R)∧
    1/R≤diam {z:ℂ|‖A' z‖=1}∧
    (∀i,1/R≤diam {z:ℂ|‖B' i z‖=1}):=by
  classical
  intro H A' B'
  have hHd:Differentiable ℂ H:=by
    exact by
      intro z
      exact ((differentiable_const ((D:ℂ)⁻¹)).mul (differentiable_id.sub_const x) z).congr_of_eventuallyEq (Eventually.of_forall (fun w=>(side_normalizer_formula x D hD w).symm))
  have hBig(F:ℂ≃ₜℂ)(hF:D/R≤diam {z:ℂ|‖F z‖=1}):
      1/R≤diam {z:ℂ|‖(H.symm.trans F) z‖=1}:=by
    let S:={z:ℂ|‖F z‖=1}
    have hS:S=F.symm '' sphere (0:ℂ) 1:=by
      rw[←F.symm.preimage_symm];ext z;exact mem_sphere_zero_iff_norm.symm
    have hSb:IsBounded S:=by
      rw[hS];exact ((isCompact_sphere _ _).image F.symm.continuous).isBounded
    have he':{z:ℂ|‖(H.symm.trans F) z‖=1}=H '' S:=by
      rw[←H.preimage_symm];rfl
    rw[he']
    have h:=hF.trans (actual_pie_normalizer_diam x hD S hSb)
    have hh:D*(1/R)≤D*diam (H '' S):=by simpa [div_eq_mul_inv] using h
    exact (mul_le_mul_iff_of_pos_left hD).1 hh
  refine ⟨?_,?_,?_,?_,?_,?_,?_,hBig A hBigA,fun i=>hBig (B i) (hBigB i)⟩
  · rw[←H.preimage_symm];rfl
  · rintro (_|i) w <;> rfl
  · exact fun i z hz=>hNest i (H.symm z) hz
  · exact fun i j hij z hz=>hSib i j hij (H.symm z) hz
  · exact hHd.differentiableOn.comp hHolA (mapsTo_univ _ _)
  · exact fun i=>hHd.differentiableOn.comp (hHolB i) (mapsTo_univ _ _)
  · intro z hz
    have hn:=hSize (H.symm z) hz
    rw[side_normalizer_inverse,add_sub_cancel_right,norm_mul,norm_real,Real.norm_of_nonneg hD.le,mul_comm D] at hn
    exact (mul_lt_mul_iff_of_pos_right hD).1 hn

end GeneralMultibrot.ActualNormalizedFilledEnd
