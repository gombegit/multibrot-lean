/- Exact relative homotopy for the actual small corrected map.
The linear homotopy is injective by its genuine uniform Lipschitz
perturbation bound and fixes every marked orbit value. -/
module
public import GeneralMultibrot.ActualPrimitiveMarkedRootStage
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.ActualPrimitiveMarkedRootStage
namespace GeneralMultibrot.ActualPrimitiveSmallCorrectionHomotopy
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1900000

theorem actual_small_relative_correction_homotopy (φ:ℂ≃ₜℂ){q:ℂ→ℂ}(hqc:Continuous q)
    (hφ:∀z,φ z=z+q z){e:ℝ}(he:0≤e)(he1:e<1)
    (hLip:∀z w,‖q z-q w‖≤e*‖z-w‖){A:Set ℂ}(hFix:∀z∈A,q z=0):
    Htp Aᶜ Aᶜ id φ.symm:=by
  let H:ℝ × ℂ→ℂ:=fun p=>φ.symm p.2+(1-p.1) • q (φ.symm p.2)
  have hH:Continuous H:=by unfold H;fun_prop
  refine ⟨H,hH.continuousOn,?_,?_,?_⟩
  · intro z hz
    change φ.symm z+(1-(0:ℝ)) • q (φ.symm z)=z
    rw[sub_zero,one_smul,←hφ,φ.apply_symm_apply]
  · intro z hz
    change φ.symm z+(1-(1:ℝ)) • q (φ.symm z)=φ.symm z
    simp
  · rintro ⟨t,z⟩ ⟨ht,hz⟩ hA
    let u:=φ.symm z
    let v:=H (t,z)
    have hV:q v=0:=hFix _ hA
    have hEq:u-v=-(1-t) • (q u-q v):=by
      rw[hV,sub_zero,neg_smul]
      dsimp[v,H,u]
      abel
    have hBound:‖u-v‖≤e*‖u-v‖:=by
      calc
        _=‖-(1-t) • (q u-q v)‖:=congrArg norm hEq
        _=(1-t)*‖q u-q v‖:=by rw[norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (sub_nonneg.2 ht.2)]
        _≤‖q u-q v‖:=mul_le_of_le_one_left (norm_nonneg _) (by linarith[ht.1])
        _≤_:=hLip u v
    have huV:u=v:=by
      apply sub_eq_zero.1
      apply norm_eq_zero.1
      by_contra! hn
      have h0:0<‖u-v‖:=lt_of_le_of_ne (norm_nonneg _) hn.symm
      nlinarith [mul_lt_mul_of_pos_right he1 h0]
    have hφv:φ v=v:=by rw[hφ,hV,add_zero]
    have hzv:z=v:=by
      have h:=congrArg φ huV
      change φ (φ.symm z)=φ v at h
      rwa[φ.apply_symm_apply,hφv] at h
    exact hz (hzv.symm▸hA)
end GeneralMultibrot.ActualPrimitiveSmallCorrectionHomotopy
