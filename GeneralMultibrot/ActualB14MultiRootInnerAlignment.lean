/-  Simultaneous supported inner alignment for all root components.
No artificial exterior circle or assumption of one root. -/
module
public import GeneralMultibrot.ActualB14PcExAllCollarAlignment
public import GeneralMultibrot.ActualB14PcExFiniteMarkedIsotopy
@[expose] public section
noncomputable section
open Set Metric Complex Function
open GeneralMultibrot.ActualUniformGRTubingQC
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 4500000
local notation "I₁"=>Icc (0:ℝ) 1

theorem actual_multi_root_inner_alignment {ι:Type*}[Fintype ι]{r:ℝ}
    (P Q:ι→ℂ≃ₜℂ)(hr:1<r)(F:ℂ≃ₜℂ){β:NoWanderingDomains.BeltramiCoeff}
    (hF:NoWanderingDomains.IsQCAnalytic F β)
    (hP:∀i,∃b:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic (P i) b)
    (hQ:∀i,∃b:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic (Q i) b)
    (hPS:Pairwise fun i j=>Disjoint {z:ℂ|‖P i z‖<r} {z:ℂ|‖P j z‖<r})
    (hQS:Pairwise fun i j=>Disjoint {z:ℂ|‖Q i z‖<r} {z:ℂ|‖Q j z‖<r})
    (hMark:∀i,F ((P i).symm 0)=(Q i).symm 0):
    ∃S T G:ℂ≃ₜℂ,∃b:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic G b∧
      (∀i z,‖P i z‖≤1→G z=(Q i).symm (P i z))∧
      (∀z,G z=T (F (S z)))∧
      ∃A:PcExIsotopy S (⋃i,{z:ℂ|‖P i z‖<r}),∃B:PcExIsotopy T (⋃i,{z:ℂ|‖Q i z‖<r}),
        (∀t∈I₁,∀i,A.P (t,(P i).symm 0)=(P i).symm 0)∧
        (∀t∈I₁,∀i,B.P (t,(Q i).symm 0)=(Q i).symm 0):=by
  classical
  choose βP hβP using hP
  choose βQ hβQ using hQ
  let U:=fun i=>{z:ℂ|‖P i z‖<r}
  let V:=fun i=>{z:ℂ|‖Q i z‖<r}
  choose s t βs βt hs ht hS0 hT0 hSO hTO hEq using
    fun i=>actual_PcEx_physical_inner_match (P i) F (Q i) (hβP i) hF (hβQ i) (hMark i) hr
  obtain ⟨S,bS,hS,hSe,hSout⟩:=actual_finite_disjoint_QC_option_assembly U hPS s βs hs
    (fun i z hz=>hSO i z (le_of_not_gt hz))
  obtain ⟨T,bT,hT,hTe,hTout⟩:=actual_finite_disjoint_QC_option_assembly V hQS t βt ht
    (fun i z hz=>hTO i z (le_of_not_gt hz))
  let G:=S.trans (F.trans T)
  obtain ⟨b₁,h₁,_⟩:=actual_qc_comp_bound hF hS
  obtain ⟨b,hG,_⟩:=actual_qc_comp_bound hT h₁
  have hLow(i:ι)(z:ℂ)(hz:‖P i z‖≤1):G z=(Q i).symm (P i z):=by
    have hzU:z∈U i:=hz.trans_lt hr
    have hy:(Q i).symm (P i z)∈V i:=by change ‖Q i ((Q i).symm (P i z))‖<r;rw[(Q i).apply_symm_apply];exact hzU
    have hw:F (s i z)∈V i:=by
      by_contra h
      apply h
      rw[←hTO i _ (le_of_not_gt h),hEq i z hz]
      exact hy
    change T (F (S z))=_
    rw[hSe i hzU,hTe i hw,hEq i z hz]
  choose A hA using fun i=>actual_PcEx_inner_isotopy (P i) (s i) (zero_lt_one.trans hr) (hSO i) (hS0 i)
  choose B hB using fun i=>actual_PcEx_inner_isotopy (Q i) (t i) (zero_lt_one.trans hr) (hTO i) (hT0 i)
  obtain ⟨AA,hAA⟩:=actual_PcEx_finite_isotopy_assembly U hPS s A S hSe hSout
  obtain ⟨BB,hBB⟩:=actual_PcEx_finite_isotopy_assembly V hQS t B T hTe hTout
  refine ⟨S,T,G,b,hG,hLow,fun _=>rfl,AA,BB,?_,?_⟩
  · intro u hu i
    have h:(P i).symm 0∈U i:=by change ‖P i ((P i).symm 0)‖<r;simpa using zero_lt_one.trans hr
    rw[hAA i u hu _ h,hA i u hu]
  · intro u hu i
    have h:(Q i).symm 0∈V i:=by change ‖Q i ((Q i).symm 0)‖<r;simpa using zero_lt_one.trans hr
    rw[hBB i u hu _ h,hB i u hu]

end GeneralMultibrot.ActualB14PieceQc
