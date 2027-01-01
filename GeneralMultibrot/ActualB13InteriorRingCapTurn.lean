/- Exact interior deck turn of a genuine simple physical cap in a
one-hole cover. The cap endpoints are interior (not prime ends),
and the normalized disk need not globally embed. Reconstructed
extension requiring fresh kernel checking. -/
module
public import GeneralMultibrot.UnboundedJordanIndex
public import GeneralMultibrot.CanonicalWinding
public import GeneralMultibrot.CanonicalIdealA
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalWinding GeneralMultibrot.UnboundedJordanIndex
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2000000

theorem actual_simple_interior_deck_turn {Y:Set ℂ}{N:Filter ℂ}{P:ℂ→ℂ}{h:ℝ}
    (A:AF Y N P h){γ:ℝ→ℂ}
    (hγ:ContinuousOn γ (Icc 0 1))(hm:MapsTo γ (Icc 0 1) (S h))
    (hi:InjOn (P∘γ) (Ico 0 1))
    {n:ℤ}(hn:γ 1=γ 0+n):|(n:ℝ)|≤1:=by
  let C:ℂ:=2*π*I
  have hCn:C≠0:=two_pi_I_ne_zero
  let L:ℝ→ℂ:=fun t=>C*γ t
  let J:ℝ→ℂ:=fun t=>Complex.exp (L t)
  have hLc:ContinuousOn L (Icc 0 1):=continuousOn_const.mul hγ
  have hJc:ContinuousOn J (Icc 0 1):=continuous_exp.comp_continuousOn hLc
  have hJ01:J 0=J 1:=by
    change exp (C*γ 0)=exp (C*γ 1)
    rw[hn,exp_eq_exp_iff_exists_int]
    exact ⟨-n,by dsimp[C];push_cast;ring⟩
  have hJi:InjOn J (Ico 0 1):=by
    intro s hs t ht he
    obtain ⟨j,hj⟩:=exp_eq_exp_iff_exists_int.1 he.symm
    have hj':γ t=γ s+j:=by
      apply mul_left_cancel₀ hCn
      dsimp[J,L] at hj
      dsimp[C] at hj ⊢
      linear_combination hj
    have hProj:P (γ t)=P (γ s):=by
      rw[hj',A.per (hm (Ico_subset_Icc_self hs)) j]
    exact hi hs ht hProj.symm
  have hW:=wind_eq (J:=J) (q:=0) hLc (fun t ht=>by simp[J])
  have hnW:wind J 0=(n:ℂ):=by
    apply mul_left_cancel₀ hCn
    dsimp[L,C] at hW ⊢
    rw[hn] at hW
    linear_combination (-1)*hW
  obtain ⟨ε,hε,hIndex⟩:=jordan_index J hJc hJ01 hJi
  have hB:‖wind J 0‖≤1:=by
    rcases hIndex 0 (fun t _=>exp_ne_zero _) with h|h
    · rw[h];simp
    · rw[h]
      rcases hε with e|e <;> rw[e] <;> simp
  rw[hnW] at hB
  simpa using hB

end GeneralMultibrot.ActualNormalizedFilledEnd
