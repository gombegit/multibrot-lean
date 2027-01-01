/- All actual Side combinatorics use the literal tower absolute
period and relative child count. No separate integer schedule
or branch choice is introduced. -/
module
public import GeneralMultibrot.ActualB13CoarseMetricsFromPhysicalData
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
namespace GeneralMultibrot.ActualNormalizedFilledEnd

theorem actual_side_combinatorics_from_tower
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)
    {l:ℕ}(hl:0<l){δ:ℝ}(hδ:0<δ):
    ActualSideCombinatorics T.p l b δ:=by
  have hMono:StrictMono T.p:=by
    apply strictMono_nat_of_lt_succ
    intro n
    change T.p n<T.p n*T.q n
    have hq:1<T.q n:=lt_of_lt_of_le (by omega) (T.qBound n).1
    simpa only[mul_one] using Nat.mul_lt_mul_of_pos_left hq (T.p_pos n)
  have hD:∀n,T.p n∣T.p (n+1):=fun n=>dvd_mul_right _ _
  have hBound:∀n,T.p (n+1)≤b*T.p n:=by
    intro n
    change T.p n*T.q n≤b*T.p n
    rw[mul_comm b (T.p n)]
    exact Nat.mul_le_mul_left _ (T.qBound n).2
  refine ⟨hl,T.p_pos 0,hMono,hD,hBound,hδ,?_⟩
  intro j k hk
  exact ⟨Nat.mod_lt _ (T.p_pos _),Nat.mod_mod_of_dvd k (hD (l*j))⟩

theorem actual_paired_side_combinatorics_from_towers
    {d:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb:ℝ}
    (Ta:Tower hd a bound Ba)(Tb:Tower hd b bound Bb)
    (hp:∀n,Ta.p n=Tb.p n){l:ℕ}(hl:0<l){δ:ℝ}(hδ:0<δ):
    ActualSideCombinatorics Ta.p l bound δ∧ActualSideCombinatorics Tb.p l bound δ:=
  ⟨actual_side_combinatorics_from_tower Ta hl hδ,
    actual_side_combinatorics_from_tower Tb hl hδ⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
