/- Reconstructed previously checked outer escape bound for actual pseudo-map. -/
module
public import GeneralMultibrot.ActualPrimitiveNearClassActualCycle
public import Mathlib.Analysis.Calculus.MeanValue
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped NNReal
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveNearClassActualCycle
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
namespace GeneralMultibrot.ActualPrimitivePseudoOuterBound
set_option maxHeartbeats 2100000

lemma actual_small_global_derivative_norm_lower {φ:ℂ→ℂ}{Q:ℂ→ℂ}
    (hφ0:φ 0=0)(hφ:∀z,φ z=z+Q z)(hQ:Differentiable ℝ Q)
    (hD:∀z,‖fderiv ℝ Q z‖≤1/4):∀z:ℂ,(3/4:ℝ)*‖z‖≤‖φ z‖:=by
  have hQ0:Q 0=0:=by have he:=hφ 0;simpa[hφ0] using he.symm
  have hLip:LipschitzWith (1/4:ℝ≥0) Q:=lipschitzWith_of_nnNorm_fderiv_le hQ (fun z=>by exact_mod_cast hD z)
  intro z
  have hB:=hLip.dist_le_mul z 0
  rw[dist_eq_norm,dist_eq_norm,hQ0,sub_zero,sub_zero] at hB
  have hTri:=norm_add_le (φ z) (-Q z)
  rw[hφ z,add_neg_cancel_right,norm_neg] at hTri
  norm_num at hB
  rw[←hφ z] at hTri
  linarith
lemma actual_pseudo_far_growth {d:ℕ}(hd:2≤d){c:ℂ}{φ:ℂ→ℂ}
    (hφ:∀z:ℂ,(3/4:ℝ)*‖z‖≤‖φ z‖){z:ℂ}(hz:8≤‖z‖)(hc:‖c‖≤‖z‖):2*‖z‖<‖criticalIter d c (φ z)‖:=by
  have hφz:1≤‖φ z‖:=by linarith[hφ z]
  have hPow:‖φ z‖^2≤‖φ z‖^d:=pow_le_pow_right₀ hφz hd
  have hS:((3/4:ℝ)*‖z‖)^2≤‖φ z‖^2:=pow_le_pow_left₀ (by positivity) (hφ z) 2
  have hTri:=norm_sub_le ((φ z)^d+c) c
  rw[add_sub_cancel_right,norm_pow] at hTri
  change 2*‖z‖<‖(φ z)^d+c‖
  nlinarith [mul_nonneg (by linarith:0≤‖z‖-8) (norm_nonneg z)]
theorem actual_compact_pseudo_cycle_outer_bound {d:ℕ}(hd:2≤d){c:ℂ}{φ:ℂ→ℂ}
    (hφ0:φ 0=0)(hφ:∀z:ℂ,(3/4:ℝ)*‖z‖≤‖φ z‖){K:Set ℂ}
    (hK:IsCompact K)(h0:(0:ℂ)∈K)(hMap:MapsTo (criticalIter d c∘φ) K K):
    ‖c‖<8∧K⊆ball (0:ℂ) 8∧(criticalIter d c∘φ)⁻¹' (closedBall (0:ℂ) 8)⊆ball (0:ℂ) 8:=by
  have hcK:c∈K:=by have hh:=hMap h0;change criticalIter d c (φ 0)∈K at hh;rw[hφ0] at hh;simpa [criticalIter,zero_pow (by omega:d≠0)] using hh
  obtain ⟨a,ha,hMax⟩:=hK.exists_isMaxOn ⟨0,h0⟩ continuous_norm.continuousOn
  have hAc:‖c‖≤‖a‖:=hMax hcK
  have hA:‖a‖<8:=by
    by_contra! hbad
    have he:=actual_pseudo_far_growth hd hφ hbad hAc
    have hh:=hMax (hMap ha)
    change ‖criticalIter d c (φ a)‖≤‖a‖ at hh
    linarith
  have hc:‖c‖<8:=hAc.trans_lt hA
  refine ⟨hc,fun z hz=>mem_ball_zero_iff.mpr ((hMax hz).trans_lt hA),?_⟩
  intro z hz
  by_contra hn
  have hZ:8≤‖z‖:=le_of_not_gt (fun h=>hn (mem_ball_zero_iff.mpr h))
  have he:=actual_pseudo_far_growth hd hφ hZ (hc.le.trans hZ)
  have hh:‖criticalIter d c (φ z)‖≤8:=mem_closedBall_zero_iff.mp hz
  linarith

theorem actual_near_class_cycle_outer_bound {d p:ℕ}(hd:2≤d)(hp:0<p){c Z:ℂ}
    (D:AdmissibleSource d p c){K:Set ℂ}{b e:ℝ}(T:ActualCycle d p c D Z K b e)
    (h0:(0:ℂ)∈K)(he:e≤1/4):
    let F:=criticalIter d c∘T.φ
    let K':=(fun z=>Z*z) '' K
    ‖c‖<8∧(∀i<p,F^[i] '' K'⊆ball (0:ℂ) 8)∧F⁻¹' (closedBall (0:ℂ) 8)⊆ball (0:ℂ) 8:=by
  let F:=criticalIter d c∘T.φ
  let K':=(fun z=>Z*z) '' K
  let P:=⋃i:Fin p,F^[i.val] '' K'
  have hP:IsCompact P:=isCompact_iUnion fun i:Fin p=>T.phaseCompact i.val
  have hP0:(0:ℂ)∈P:=by
    refine mem_iUnion.2 ⟨(⟨0,hp⟩:Fin p),?_⟩
    exact ⟨0,⟨0,h0,by simp⟩,rfl⟩
  have hMap:MapsTo F P P:=by
    intro z hz;obtain ⟨i,w,hw,rfl⟩:=mem_iUnion.1 hz
    have hz:F (F^[i.val] w)∈F^[i.val+1] '' K':=⟨w,hw,iterate_succ_apply' F i.val w⟩
    by_cases heq:i.val+1=p
    · rw[heq,T.returnEq] at hz
      exact mem_iUnion.2 ⟨(⟨0,hp⟩:Fin p),⟨_,hz,rfl⟩⟩
    · exact mem_iUnion.2 ⟨(⟨i.val+1,by omega⟩:Fin p),hz⟩
  have hLower:=actual_small_global_derivative_norm_lower T.fix T.eq (T.smooth.differentiable (by norm_num)) (fun z=>(T.derivative z).trans he)
  obtain ⟨hc,hP8,hBack⟩:=actual_compact_pseudo_cycle_outer_bound hd T.fix hLower hP hP0 hMap
  exact ⟨hc,fun i hi=> (subset_iUnion (fun i:Fin p=>F^[i.val] '' K') ⟨i,hi⟩).trans hP8,hBack⟩
end GeneralMultibrot.ActualPrimitivePseudoOuterBound
