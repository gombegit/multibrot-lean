/- Reconstructed previously checked sharp fixed outer disk bound. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoOuterBound
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveNearClassActualCycle
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics GeneralMultibrot.ActualPrimitivePseudoOuterBound
namespace GeneralMultibrot.ActualPrimitivePseudoFixedOuterDisk
set_option maxHeartbeats 2100000
lemma actual_compact_pseudo_cycle_small_bound {d:ℕ}(hd:2≤d){c:ℂ}{φ:ℂ→ℂ}
    (hφ0:φ 0=0)(hφ:∀z:ℂ,(3/4:ℝ)*‖z‖≤‖φ z‖){K:Set ℂ}
    (hK:IsCompact K)(h0:(0:ℂ)∈K)(hMap:MapsTo (criticalIter d c∘φ) K K):
    ‖c‖≤32/9∧K⊆closedBall (0:ℂ) (32/9):=by
  have hcK:c∈K:=by
    have hh:=hMap h0
    change criticalIter d c (φ 0)∈K at hh
    rw[hφ0] at hh;simpa[criticalIter,zero_pow (by omega:d≠0)] using hh
  obtain ⟨a,ha,hMax⟩:=hK.exists_isMaxOn ⟨0,h0⟩ continuous_norm.continuousOn
  have hc:‖c‖≤‖a‖:=hMax hcK
  have hA:‖a‖≤32/9:=by
    by_contra! hb
    have hφa:1≤‖φ a‖:=by linarith[hφ a]
    have hPow:‖φ a‖^2≤‖φ a‖^d:=pow_le_pow_right₀ hφa hd
    have hS:((3/4:ℝ)*‖a‖)^2≤‖φ a‖^2:=pow_le_pow_left₀ (by positivity) (hφ a) 2
    have hTri:=norm_sub_le ((φ a)^d+c) c
    rw[add_sub_cancel_right,norm_pow] at hTri
    have hRet:‖(φ a)^d+c‖≤‖a‖:=hMax (hMap ha)
    have hn:0<‖a‖*((9/16:ℝ)*‖a‖-2):=mul_pos (by linarith) (by linarith)
    nlinarith only[hRet,hc,hTri,hPow,hS,hn]
  exact ⟨hc.trans hA,fun z hz=>mem_closedBall_zero_iff.mpr ((hMax hz).trans hA)⟩
theorem actual_near_class_fixed_outer_disk {d p:ℕ}(hd:2≤d)(hp:0<p){c Z:ℂ}
    (D:AdmissibleSource d p c){K:Set ℂ}{b e:ℝ}(T:ActualCycle d p c D Z K b e)
    (h0:(0:ℂ)∈K)(h1:(1:ℂ)∈K)(he:e≤1/4)(hb:b≤1/16):
    let F:=criticalIter d c∘T.φ
    let K':=(fun z=>Z*z) '' K
    ‖c‖<4∧(∀i<p,F^[i] ''K'⊆closedBall (0:ℂ) 4)∧T.C⊆closedBall (0:ℂ) 4∧F⁻¹'closedBall (0:ℂ) 8⊆ball (0:ℂ) 8:=by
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
  have hLower:=actual_small_global_derivative_norm_lower T.fix T.eq (T.smooth.differentiable (by norm_num))
    (fun z=>(T.derivative z).trans he)
  obtain ⟨hc,hPbound⟩:=actual_compact_pseudo_cycle_small_bound hd T.fix hLower hP hP0 hMap
  have hK'P:K'⊆P:=by intro z hz;exact mem_iUnion.2 ⟨(⟨0,hp⟩:Fin p),⟨z,hz,rfl⟩⟩
  have hZP:Z∈P:=hK'P ⟨1,h1,by simp⟩
  have hZ:‖Z‖≤32/9:=mem_closedBall_zero_iff.mp (hPbound hZP)
  have hCS:T.C⊆closedBall (0:ℂ) 4:=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=T.close hz
    obtain ⟨v,hv,hvw⟩:=Metric.mem_thickening_iff.mp hw
    have hV:‖Z*v‖≤32/9:=mem_closedBall_zero_iff.mp (hPbound (hK'P ⟨v,hv,rfl⟩))
    have hDiff:‖Z*(w-v)‖≤(1/16:ℝ)*(32/9):=by
      rw[norm_mul,mul_comm]
      refine (mul_le_mul_of_nonneg_right (by simpa[dist_eq_norm,dist_comm] using hvw.le) (norm_nonneg _)).trans ?_
      exact mul_le_mul hb hZ (norm_nonneg _) (by norm_num)
    have heq:Z*w=Z*v+Z*(w-v):=by ring
    exact mem_closedBall_zero_iff.mpr (by change ‖Z*w‖≤4;rw[heq];exact (norm_add_le _ _).trans (by linarith))
  refine ⟨hc.trans_lt (by norm_num),?_,hCS,(actual_compact_pseudo_cycle_outer_bound hd T.fix hLower hP hP0 hMap).2.2⟩
  intro i hi z hz
  exact mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp (hPbound (mem_iUnion.2 ⟨⟨i,hi⟩,hz⟩))).trans (by norm_num))
end GeneralMultibrot.ActualPrimitivePseudoFixedOuterDisk
