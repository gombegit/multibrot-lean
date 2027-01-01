/- SOURCE ONLY. Fixed Side.E comparison from the SAME
calibrated finite rank patch via stable deep terminal chain.
The physical Side terminal g is chosen once; only the
auxiliary finite representative depends on the tested patch.
No assumption of convergence of an infinite concatenation. -/
module
public import GeneralMultibrot.ActualB13DeepestFixedTerminalPureCmp
public import GeneralMultibrot.ActualB13HighArmForwardFamily
public import GeneralMultibrot.ActualB13StableBridgeFromPairedRankRegistry
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
local notation "cat"=>ActualB13LandedPathClass.join
set_option maxHeartbeats 6000000

theorem actual_fixed_E_via_one_deep_rank_chain_any_start
    {d:ℕ}{hd:2≤d}{a b a₀ b₀:ℂ}{bound:ℕ}{Ba Bb Hphys m H C:ℝ}
    {Ta:Tower hd a₀ bound Ba}{Tb:Tower hd b₀ bound Bb}
    {ha:a₀∈RepellingInfinite d}{hb:b₀∈RepellingInfinite d}
    {Va:RetainedB8Tower Ta ha Hphys m H C}{Vb:RetainedB8Tower Tb hb Hphys m H C}
    (Sa:StableRankTerminalFamily Va)(Sb:StableRankTerminalFamily Vb)
    (Ja Jb Q F:ℂ≃ₜℂ)(n l:ℕ)
    (hp:Ta.p (n+1)=Tb.p (n+1))
    (hpDeep:Ta.p (n+l+1)=Tb.p (n+l+1))
    {r:ℝ}(P:OriginalTerminalAt (a:=a) (b:=b) Ta Tb Ja Jb Q (n+l) hpDeep r)
    (hF:∀k∈Icc (1:ℕ) (Ta.p (n+l+1)),F (criticalOrbit d a₀ k)=criticalOrbit d b₀ k)
    (hSeed:∀i:Fin (Ta.p (n+l+1)),
      F ((criticalIter d a₀)^[i.val] (Ta.cell (n+l+2)).y)=
        (criticalIter d b₀)^[i.val] (Tb.cell (n+l+2)).y)
    (hFix:∀i:Fin (Ta.p (n+l+1)),EqOn F (Ja.symm.trans (Q.trans Jb))
      (((criticalIter d a₀)^[i.val]∘P.g) '' I₁))
    (hB:∀i:Fin (Ta.p (n+1)),∀k<l,Lnd (finitePostcritical d b₀ (Ta.p (n+l+1)))ᶜ
      (F∘(criticalIter d a₀)^[i.val]∘Sa.bridge (n+k))
      ((criticalIter d b₀)^[i.val]∘Sb.bridge (n+k)))
    {δ A₀ A:ℝ}(hδ:0<δ)(hA:A∈landingAngles d hd a₀ (Ta.cell (n+2)).y)
    (hBseed:A∈landingAngles d hd b₀ (Tb.cell (n+2)).y)
    (hArm:∀i:Fin (Ta.p (n+1)),Lnd (finitePostcritical d b₀ (Ta.p (n+l+1)))ᶜ
      (F∘(criticalIter d a₀)^[i.val]∘highPhysicalArm hd a₀ (Ta.cell (n+2)).y δ A₀ A)
      ((criticalIter d b₀)^[i.val]∘highPhysicalArm hd b₀ (Tb.cell (n+2)).y δ A₀ A)):
    let M₀:=Ta.p (n+1)
    let Ea:=forwardAccess d a₀ (cat (highPhysicalArm hd a₀ (Ta.cell (n+2)).y δ A₀ A) (Sa.terminal n).base.g)
    let Eb:=forwardAccess d b₀ (cat (highPhysicalArm hd b₀ (Tb.cell (n+2)).y δ A₀ A) (Sb.terminal n).base.g)
    (∀j∈Icc (1:ℕ) M₀,LandedPath (finitePostcritical d a₀ M₀)ᶜ
      (directPhysicalStrip hd a₀ ((d:ℝ)^(j-1)*δ,(d:ℝ)^(j-1)*A₀)) (criticalOrbit d a₀ j) (Ea j))∧
    (∀j∈Icc (1:ℕ) M₀,LandedPath (finitePostcritical d b₀ M₀)ᶜ
      (directPhysicalStrip hd b₀ ((d:ℝ)^(j-1)*δ,(d:ℝ)^(j-1)*A₀)) (criticalOrbit d b₀ j) (Eb j))∧
    (∀j,1≤j→j<M₀→Ea (j+1)=criticalIter d a₀∘Ea j∧Eb (j+1)=criticalIter d b₀∘Eb j)∧
    ∀j∈Icc (1:ℕ) M₀,Lnd (finitePostcritical d b₀ M₀)ᶜ (F∘Ea j) (Eb j):=by
  intro M₀ Ea Eb
  let M:=Ta.p (n+l+1)
  have hM:M₀≤M:=actual_terminal_period_mono Ta (by omega)
  have hMk:∀j∈Icc (1:ℕ) M₀,F (criticalOrbit d a₀ j)=criticalOrbit d b₀ j:=
    fun j hj=>hF j ⟨hj.1,hj.2.trans hM⟩
  have hMap:=actual_direct_finite_postcritical_complement_transport F hMk
  have hSub:finitePostcritical d b₀ M₀⊆finitePostcritical d b₀ M:=by
    rintro _ ⟨k,hk,rfl⟩;exact ⟨k,⟨hk.1,hk.2.trans hM⟩,rfl⟩
  obtain ⟨hPerA,_⟩:=actual_next_state_anchor hd (Ta.qBound (n+1)).1 (Ta.yPeriod (n+1))
    (Ta.L (n+1)) (Ta.L (n+2)) (Ta.cell (n+1)) (Ta.cell (n+2))
  obtain ⟨hPerB,_⟩:=actual_next_state_anchor hd (Tb.qBound (n+1)).1 (Tb.yPeriod (n+1))
    (Tb.L (n+1)) (Tb.L (n+2)) (Tb.cell (n+1)) (Tb.cell (n+2))
  have hpa:(criticalIter d a₀)^[M₀] ((criticalIter d a₀)^[0] (Ta.cell (n+2)).y)=
      (criticalIter d a₀)^[0] (Ta.cell (n+2)).y:=hPerA.periodic.2
  have hpb:(criticalIter d b₀)^[M₀] ((criticalIter d b₀)^[0] (Tb.cell (n+2)).y)=
      (criticalIter d b₀)^[0] (Tb.cell (n+2)).y:=by dsimp only [M₀]; rw [hp]; exact hPerB.periodic.2
  have hGb:LandedPath (horizonPunctures d b₀ M₀)ᶜ ((Tb.cell (n+2)).y) (criticalOrbit d b₀ 1)
      (Sb.terminal n).base.g:=by dsimp only [M₀]; rw[hp];exact (Sb.terminal n).base.proper
  obtain ⟨hPathA,hStepA,_⟩:=actual_high_arm_forward_family hd ha (Ta.p_pos (n+1)) hpa hδ (A₀:=A₀)
    hA (Sa.terminal n).base.proper
  obtain ⟨hPathB,hStepB,_⟩:=actual_high_arm_forward_family hd hb (Ta.p_pos (n+1)) hpb hδ (A₀:=A₀) hBseed hGb
  have hDeep:=actual_deepest_fixed_terminal_pure_Cmp ha hb Ta Tb Ja Jb Q F (n+l) hpDeep
    (Sa.terminal (n+l)).base (Sb.terminal (n+l)).base P hF hSeed hFix
  refine ⟨hPathA,hPathB,
    fun j hj hJ=>⟨hStepA j hj hJ,hStepB j hj hJ⟩,?_⟩
  intro j hj
  let i:Fin M₀:=⟨j-1,by have :=hj.1;have:=hj.2;omega⟩
  let iDeep:Fin M:=⟨i.val,i.isLt.trans_le hM⟩
  have hiB:i.val<Tb.p (n+1):=hp ▸ i.isLt
  have hTail:=actual_fixed_terminal_Cmp_via_one_deep_rank_chain Sa Sb F F.continuous
    n l i.val M₀ M i.isLt hiB le_rfl hp.le hM hMap (hB i) (hDeep iDeep)
  have hExterior:=(hArm i).mono (compl_subset_compl.2 hSub)
  have hJoin:(((criticalIter d a₀)^[i.val])∘highPhysicalArm hd a₀ (Ta.cell (n+2)).y δ A₀ A) 1=
      (((criticalIter d a₀)^[i.val])∘(Sa.terminal n).base.g) 0:=by
    simp[Function.comp_apply,highPhysicalArm,(Sa.terminal n).base.proper.2.2.1]
  have H:=hExterior.cat hTail (congrArg F hJoin)
  simpa only[Ea,Eb,forwardAccess,i,comp_join_eq] using H

end GeneralMultibrot.ActualNormalizedFilledEnd
