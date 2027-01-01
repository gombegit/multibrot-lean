/- Stable terminal and native rank choices at a specified common
model seed before the original finite comparison. -/
module
public import GeneralMultibrot.ActualB13FiniteHorizonTerminalClassStable
public import GeneralMultibrot.ActualB13CommonSeedAllNativeRotations
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 6500000

theorem actual_choose_stable_rank_terminal_family_with_seed
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    (hm:0<m)(hH:0<H)(hC:0≤C)(A:ℕ→ℝ)
    (hA:∀n,A n∈landingAngles d hd c (T.cell (n+2)).y):
    ∃S:StableRankTerminalFamily V,S.seedAngle=A:=by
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
  exact ⟨⟨G,β,A,hA,Meta,hPhase,hβ,fun n i=>(hF n i).1,fun n i=>(hF n i).2⟩,rfl⟩


theorem actual_paired_stable_native_rank_families
    {d:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb Hphys m H C Hlink C' Cx:ℝ}
    {Ta:Tower hd a bound Ba}{Tb:Tower hd b bound Bb}{ha:a∈RepellingInfinite d}{hb:b∈RepellingInfinite d}
    {Va:RetainedB8Tower Ta ha Hphys m H C}{Vb:RetainedB8Tower Tb hb Hphys m H C}
    (XA:RetainedB8Cross Va Hlink C' Cx)(XB:RetainedB8Cross Vb Hlink C' Cx)
    (hm:0<m)(hH:0<H)(hC:0≤C)(hCx:0≤Cx)
    (hp:∀n,Ta.p n=Tb.p n)(hq:∀n,Ta.q n=Tb.q n)
    (A:ℕ→ℝ)(hA:∀n,A n∈landingAngles d hd a (Ta.cell (n+2)).y)
    (hB:∀n,A n∈landingAngles d hd b (Tb.cell (n+2)).y):
    ∃(Sa:StableRankTerminalFamily Va)(Sb:StableRankTerminalFamily Vb),
      Sa.seedAngle=A∧Sb.seedAngle=A∧
      ∃EmaxA KshiftA EmaxB KshiftB:ℝ,0≤EmaxA∧0≤KshiftA∧0≤EmaxB∧0≤KshiftB∧
        ∃v:∀n,ℕ→Fin (Ta.q (n+1)),
        (∀n κ,κ<Ta.p (n+2)→(v n κ).val=κ/Ta.p (n+1))∧
        Nonempty (∀n κ,CommonAngleNativeRankStage XA EmaxA KshiftA n (rotatedCommonSeed Ta Sa.seedAngle n (v n κ)))∧
        Nonempty (∀n κ,CommonAngleNativeRankStage XB EmaxB KshiftB n
          (rotatedCommonSeed Tb Sb.seedAngle n (Fin.cast (hq (n+1)) (v n κ))))∧
        Nonempty (∀n,CommonAngleNativeRankStage XA EmaxA KshiftA n (Sa.seedAngle n))∧
        Nonempty (∀n,CommonAngleNativeRankStage XB EmaxB KshiftB n (Sb.seedAngle n)):=by
  obtain ⟨Sa,hSa⟩:=actual_choose_stable_rank_terminal_family_with_seed XA hm hH hC A hA
  obtain ⟨Sb,hSb⟩:=actual_choose_stable_rank_terminal_family_with_seed XB hm hH hC A hB
  obtain ⟨EA,KA,hEA,hKA,⟨RA⟩⟩:=actual_common_seed_all_rotation_rank_families XA hm hH hC hCx Sa.seedAngle Sa.seedLand
  obtain ⟨EB,KB,hEB,hKB,⟨RB⟩⟩:=actual_common_seed_all_rotation_rank_families XB hm hH hC hCx Sb.seedAngle Sb.seedLand
  let v:=fun n κ=> (⟨(κ/Ta.p (n+1))%Ta.q (n+1),Nat.mod_lt _ (by have h:2≤Ta.q (n+1):=(Ta.qBound (n+1)).1;omega)⟩
    :Fin (Ta.q (n+1)))
  have hv:∀n κ,κ<Ta.p (n+2)→(v n κ).val=κ/Ta.p (n+1):=by
    intro n κ hk
    have h:κ/Ta.p (n+1)<Ta.q (n+1):=(Nat.div_lt_iff_lt_mul (Ta.p_pos _)).2
      (by rw [Nat.mul_comm]; exact hk)
    exact Nat.mod_eq_of_lt h
  refine ⟨Sa,Sb,hSa,hSb,EA,KA,EB,KB,hEA,hKA,hEB,hKB,v,hv,
    ⟨fun n κ=>RA n (v n κ)⟩,⟨fun n κ=>RB n (Fin.cast (hq (n+1)) (v n κ))⟩,⟨?_⟩,⟨?_⟩⟩
  · intro n
    let z:Fin (Ta.q (n+1)):=⟨0,by have h:2≤Ta.q (n+1):=(Ta.qBound (n+1)).1;omega⟩
    simpa only[rotatedCommonSeed,z,Nat.mul_zero,pow_zero,one_mul] using RA n z
  · intro n
    let z:Fin (Tb.q (n+1)):=⟨0,by have h:2≤Tb.q (n+1):=(Tb.qBound (n+1)).1;omega⟩
    simpa only[rotatedCommonSeed,z,Nat.mul_zero,pow_zero,one_mul] using RB n z

end GeneralMultibrot.ActualNormalizedFilledEnd
