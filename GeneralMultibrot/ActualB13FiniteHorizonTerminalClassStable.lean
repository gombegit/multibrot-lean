/- SOURCE ONLY. Fix all terminals and all literal ranked
bridges once. For any finite test horizon, the finite bridge
prefix classes stabilize after the old period reaches that
horizon. At a Side's own horizon, its original fixed E class
equals EVERY deeper finite ordered terminal representative.
No infinite path convergence or local-connectivity input. -/
module
public import GeneralMultibrot.ActualB13OneStepStableRankBridge
public import GeneralMultibrot.ActualB13FixedTerminalForwardClass
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1

theorem actual_terminal_period_mono {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B):Monotone T.p:=by
  apply monotone_nat_of_le_succ
  intro n
  change T.p n≤T.p n*T.q n
  exact Nat.le_mul_of_pos_right _ (by have:=(T.qBound n).1;omega)

structure StableRankTerminalFamily {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}(V:RetainedB8Tower T hc Hphys m H C) where
  terminal:∀n,FixedTerminalInParentOwnCollars V n
  bridge:ℕ→ℝ→ℂ
  seedAngle:ℕ→ℝ
  seedLand:∀n,seedAngle n∈landingAngles d hd c (T.cell (n+2)).y
  metadata:∀n,ActualRankBridgeMetadata T n (bridge n)
  metaPhase:∀n,phaseAngle (metadata n).α=phaseAngle (seedAngle (n+1))
  path:∀n,FullPath (positivePostcritical d c)ᶜ (T.cell (n+2)).y (T.cell (n+3)).y (bridge n)
  forward:∀n,∀i:Fin (T.p (n+1)),FullPath (positivePostcritical d c)ᶜ
      ((criticalIter d c)^[i.val] (T.cell (n+2)).y)
      ((criticalIter d c)^[i.val] (T.cell (n+3)).y)
      ((criticalIter d c)^[i.val]∘bridge n)
  stable:∀n,∀i:Fin (T.p (n+1)),∀M≤T.p (n+1),
    Lnd (finitePostcritical d c M)ᶜ ((criticalIter d c)^[i.val]∘(terminal n).base.g)
      (join ((criticalIter d c)^[i.val]∘bridge n) ((criticalIter d c)^[i.val]∘(terminal (n+1)).base.g))

theorem actual_choose_stable_rank_terminal_family
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    (hm:0<m)(hH:0<H)(hC:0≤C)(A:ℕ→ℝ)
    (hA:∀n,A n∈landingAngles d hd c (T.cell (n+2)).y):
    Nonempty (StableRankTerminalFamily V):=by
  classical
  let G:=actual_fixed_terminal_parent_own_family V
  obtain ⟨Emax,_,hR⟩:=actual_retained_B10_pin_rectangle X hm hH hC
  have hβ:∀n,∃β:ℝ→ℂ,
      (∃D:ActualRankBridgeMetadata T n β,phaseAngle D.α=phaseAngle (A (n+1)))∧
      FullPath (positivePostcritical d c)ᶜ (T.cell (n+2)).y (T.cell (n+3)).y β∧
      ∀i:Fin (T.p (n+1)),
        FullPath (positivePostcritical d c)ᶜ ((criticalIter d c)^[i.val] (T.cell (n+2)).y)
          ((criticalIter d c)^[i.val] (T.cell (n+3)).y) ((criticalIter d c)^[i.val]∘β)∧
        ∀M≤T.p (n+1),Lnd (finitePostcritical d c M)ᶜ
          ((criticalIter d c)^[i.val]∘(G n).base.g)
          (join ((criticalIter d c)^[i.val]∘β) ((criticalIter d c)^[i.val]∘(G (n+1)).base.g)):=by
    intro n
    obtain ⟨R⟩:=hR (n+1) (A (n+1)) (hA (n+1))
    exact actual_one_step_fixed_rank_bridge n hm R (hA (n+1)) G
  choose β hMeta hβ hF using hβ
  choose Meta hPhase using hMeta
  exact ⟨⟨G,β,A,hA,Meta,hPhase,hβ,fun n i=>(hF n i).1,fun n i=>(hF n i).2⟩⟩

/-- Right-associated finite terminal chain. Keeps actual order
and intermediate physical endpoints, no path reparametrization
or arbitrary reassociation needed in the stability induction. -/
def StableRankTerminalFamily.chain
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}(S:StableRankTerminalFamily V):
    ℕ→ℕ→ℝ→ℂ
  | 0,n =>(S.terminal n).base.g
  | l+1,n=>join (S.bridge n) (S.chain l (n+1))

theorem actual_variable_depth_terminal_stability
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}(S:StableRankTerminalFamily V)
    (l n i M:ℕ)(hi:i<T.p (n+1))(hM:M≤T.p (n+l+1)):
    Lnd (finitePostcritical d c M)ᶜ
      ((criticalIter d c)^[i]∘S.chain l n)
      ((criticalIter d c)^[i]∘S.chain (l+1) n):=by
  induction l generalizing n with
  | zero=>
    simpa only[StableRankTerminalFamily.chain,Nat.add_zero,comp_join_eq]
      using S.stable n ⟨i,hi⟩ M (by simpa only[Nat.add_zero] using hM)
  | succ l ih=>
    have hi':i<T.p (n+1+1):=hi.trans_le (actual_terminal_period_mono T (by omega))
    have hM':M≤T.p (n+1+l+1):=by simpa only[Nat.add_assoc,Nat.add_comm 1 l] using hM
    have hClass:=ih (n+1) hi' hM'
    have hB:=S.forward n ⟨i,hi⟩
    have hB':FullPath (finitePostcritical d c M)ᶜ
        ((criticalIter d c)^[i] (T.cell (n+2)).y)
        ((criticalIter d c)^[i] (T.cell (n+3)).y)
        ((criticalIter d c)^[i]∘S.bridge n):=
      ⟨hB.1,fun t ht e=>hB.2.1 ht (finitePostcritical_subset_positive d c M e),hB.2.2.1,hB.2.2.2⟩
    have hStart:∀l n,S.chain l n 0=(T.cell (n+2)).y:=by
      intro l
      induction l with
      | zero=>intro n;exact (S.terminal n).base.proper.2.2.1
      | succ l ih=>intro n;exact (join_zero _ _).trans (S.path n).2.2.1
    have hEnd:(((criticalIter d c)^[i])∘S.bridge n) 1=(((criticalIter d c)^[i])∘S.chain l (n+1)) 0:=by
      change (criticalIter d c)^[i] (S.bridge n 1)=(criticalIter d c)^[i] (S.chain l (n+1) 0)
      rw[(S.path n).2.2.2,hStart]
    have h:=hB'.refl_class.cat hClass hEnd
    simpa only[StableRankTerminalFamily.chain,comp_join_eq] using h

/-- At the SIDE'S OWN finite horizon, the fixed original
terminal is equivalent to every finite deeper chain. This
lets the full-horizon rank patch use a deeper true connector
and then restrict relative classes without changing Side.E. -/
theorem actual_fixed_terminal_equals_all_finite_chains
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}(S:StableRankTerminalFamily V)
    (n l i M:ℕ)(hi:i<T.p (n+1))(hM:M≤T.p (n+1)):
    Lnd (finitePostcritical d c M)ᶜ
      ((criticalIter d c)^[i]∘(S.terminal n).base.g)
      ((criticalIter d c)^[i]∘S.chain l n):=by
  induction l with
  | zero=>
    let i':Fin (T.p (n+1)):=⟨i,hi⟩
    have G:=(S.terminal n).base.proper
    have hF:Continuous ((criticalIter d c)^[i]):=
      (continuous_id.pow d |>.add continuous_const).iterate _
    have hNo:MapsTo ((criticalIter d c)^[i]∘(S.terminal n).base.g) (Ico 0 1) (finitePostcritical d c M)ᶜ:=by
      intro t ht he
      have h:((criticalIter d c)^[i]∘(S.terminal n).base.g) t∈
        finitePostcritical d c (T.p (n+1)):=by
        obtain ⟨k,hk,heq⟩:=he
        exact ⟨k,⟨hk.1,hk.2.trans hM⟩,heq⟩
      exact horizonPunctures_iff.1 (G.2.1 ht) i hi h
    exact Lnd.refl (hF.comp_continuousOn G.1) hNo
  | succ l ih=>
    exact ih.trans (actual_variable_depth_terminal_stability S l n i M hi
      (hM.trans (actual_terminal_period_mono T (by omega))))

end GeneralMultibrot.ActualNormalizedFilledEnd
