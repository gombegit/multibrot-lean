/- SOURCE ONLY. One deep comparison F may transport a finite
ordered stable bridge chain using its actual constituent
Lnd classes. Restrict to Side's own prefix and recover the
original FIXED terminal class on both sides. No all-depth
physical fixed terminal path is claimed to avoid all horizons. -/
module
public import GeneralMultibrot.ActualB13FiniteHorizonTerminalClassStable
public import GeneralMultibrot.ActualB13LandedPrefixCmp
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 4000000

theorem actual_stable_chain_start
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}(S:StableRankTerminalFamily V)
    (l n:ℕ):S.chain l n 0=(T.cell (n+2)).y:=by
  cases l with
  | zero=>exact (S.terminal n).base.proper.2.2.1
  | succ l=>exact (join_zero _ _).trans (S.path n).2.2.1

theorem actual_one_F_stable_chain_transport
    {d:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb Hphys m H C:ℝ}
    {Ta:Tower hd a bound Ba}{Tb:Tower hd b bound Bb}
    {ha:a∈RepellingInfinite d}{hb:b∈RepellingInfinite d}
    {Va:RetainedB8Tower Ta ha Hphys m H C}{Vb:RetainedB8Tower Tb hb Hphys m H C}
    (Sa:StableRankTerminalFamily Va)(Sb:StableRankTerminalFamily Vb)
    (F:ℂ→ℂ)(n l i M:ℕ)
    (hB:∀k<l,Lnd (finitePostcritical d b M)ᶜ
      (F∘(criticalIter d a)^[i]∘Sa.bridge (n+k))
      ((criticalIter d b)^[i]∘Sb.bridge (n+k)))
    (hTail:Lnd (finitePostcritical d b M)ᶜ
      (F∘(criticalIter d a)^[i]∘(Sa.terminal (n+l)).base.g)
      ((criticalIter d b)^[i]∘(Sb.terminal (n+l)).base.g)):
    Lnd (finitePostcritical d b M)ᶜ
      (F∘(criticalIter d a)^[i]∘Sa.chain l n)
      ((criticalIter d b)^[i]∘Sb.chain l n):=by
  induction l generalizing n with
  | zero=>simpa[StableRankTerminalFamily.chain] using hTail
  | succ l ih=>
    have hTail':Lnd (finitePostcritical d b M)ᶜ
      (F∘(criticalIter d a)^[i]∘(Sa.terminal (n+1+l)).base.g)
      ((criticalIter d b)^[i]∘(Sb.terminal (n+1+l)).base.g):=by
      rw [show n+1+l = n+(l+1) by omega]
      exact hTail
    have hB':∀k<l,Lnd (finitePostcritical d b M)ᶜ
      (F∘(criticalIter d a)^[i]∘Sa.bridge (n+1+k))
      ((criticalIter d b)^[i]∘Sb.bridge (n+1+k)):=by
      intro k hk
      simpa only[Nat.add_assoc,Nat.add_comm 1 k] using hB (k+1) (by omega)
    have hClass:=ih (n+1) hB' hTail'
    have hHead:=hB 0 (by omega)
    simp only[Nat.add_zero] at hHead
    have hJoin:(F∘(criticalIter d a)^[i]∘Sa.bridge n) 1=
      (F∘(criticalIter d a)^[i]∘Sa.chain l (n+1)) 0:=by
      change F ((criticalIter d a)^[i] (Sa.bridge n 1))=
        F ((criticalIter d a)^[i] (Sa.chain l (n+1) 0))
      rw[(Sa.path n).2.2.2,actual_stable_chain_start]
    have h:=hHead.cat hClass hJoin
    simpa only[StableRankTerminalFamily.chain,comp_join_eq] using h

theorem actual_fixed_terminal_Cmp_via_one_deep_rank_chain
    {d:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb Hphys m H C:ℝ}
    {Ta:Tower hd a bound Ba}{Tb:Tower hd b bound Bb}
    {ha:a∈RepellingInfinite d}{hb:b∈RepellingInfinite d}
    {Va:RetainedB8Tower Ta ha Hphys m H C}{Vb:RetainedB8Tower Tb hb Hphys m H C}
    (Sa:StableRankTerminalFamily Va)(Sb:StableRankTerminalFamily Vb)
    (F:ℂ→ℂ)(hFc:Continuous F)(n l i M₀ M:ℕ)
    (hia:i<Ta.p (n+1))(hib:i<Tb.p (n+1))
    (hMa:M₀≤Ta.p (n+1))(hMb:M₀≤Tb.p (n+1))(hM:M₀≤M)
    (hMap:MapsTo F (finitePostcritical d a M₀)ᶜ (finitePostcritical d b M₀)ᶜ)
    (hB:∀k<l,Lnd (finitePostcritical d b M)ᶜ
      (F∘(criticalIter d a)^[i]∘Sa.bridge (n+k))
      ((criticalIter d b)^[i]∘Sb.bridge (n+k)))
    (hTail:Lnd (finitePostcritical d b M)ᶜ
      (F∘(criticalIter d a)^[i]∘(Sa.terminal (n+l)).base.g)
      ((criticalIter d b)^[i]∘(Sb.terminal (n+l)).base.g)):
    Lnd (finitePostcritical d b M₀)ᶜ
      (F∘(criticalIter d a)^[i]∘(Sa.terminal n).base.g)
      ((criticalIter d b)^[i]∘(Sb.terminal n).base.g):=by
  have hSub:finitePostcritical d b M₀⊆finitePostcritical d b M:=by
    rintro _ ⟨k,hk,rfl⟩
    exact ⟨k,⟨hk.1,hk.2.trans hM⟩,rfl⟩
  have hC:=(actual_one_F_stable_chain_transport Sa Sb F n l i M hB hTail).mono (compl_subset_compl.2 hSub)
  have hA:=actual_fixed_terminal_equals_all_finite_chains Sa n l i M₀ hia hMa
  have hB':=actual_fixed_terminal_equals_all_finite_chains Sb n l i M₀ hib hMb
  exact ((hA.comp hFc hMap).trans hC).trans hB'.symm

end GeneralMultibrot.ActualNormalizedFilledEnd
