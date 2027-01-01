/-  The block address word is the literal fine ancestor word
of the final full access. Internal addresses are determined by
the physical descendant, while the last native rotation remains
the full absolute access. This yields equality (not a class
approximation) of the expanded fine Ref and coarse-block word. -/
module
public import GeneralMultibrot.ActualB13SharedMetricExitNativePin
public import GeneralMultibrot.ActualB13SharedBoundedBlockConcatenation
public import GeneralMultibrot.ActualB13LiteralEauxRegistryAtAllHorizons
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPhaseAB10 (tower_period_dvd)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4000000

def actualFineBlockAccess
    {d:ℕ}{hd:2≤d}{c:ℂ}{bound:ℕ}{B:ℝ}(T:Tower hd c bound B)
    (n l κ t:ℕ):ℕ:=if t=l then κ else κ%T.p (n+t+1)

theorem actual_fine_block_access_zero
    {d:ℕ}{hd:2≤d}{c:ℂ}{bound:ℕ}{B:ℝ}(T:Tower hd c bound B)(n l κ:ℕ)(hl:0<l):
    actualFineBlockAccess T n l κ 0=κ%T.p (n+1):=by
  simp[actualFineBlockAccess,(Nat.ne_of_gt hl).symm]

theorem actual_fine_block_access_end
    {d:ℕ}{hd:2≤d}{c:ℂ}{bound:ℕ}{B:ℝ}(T:Tower hd c bound B)(n l κ:ℕ):
    actualFineBlockAccess T n l κ l=κ:=by simp[actualFineBlockAccess]

theorem actual_fine_block_access_next
    {d:ℕ}{hd:2≤d}{c:ℂ}{bound:ℕ}{B:ℝ}(T:Tower hd c bound B)(n l κ t:ℕ):
    actualFineBlockAccess T n l κ (t+1)=actualBlockNextAccess T n l κ t:=by
  simp[actualFineBlockAccess,actualBlockNextAccess,Nat.add_assoc]

theorem actual_fine_block_access_parent
    {d:ℕ}{hd:2≤d}{c:ℂ}{bound:ℕ}{B:ℝ}(T:Tower hd c bound B)(n l κ t:ℕ)(ht:t<l):
    actualFineBlockAccess T n l κ (t+1)%T.p (n+t+1)=actualFineBlockAccess T n l κ t:=by
  rw[actual_fine_block_access_next,actualBlockNextAccess_physical_child T n l κ t ht]
  simp[actualFineBlockAccess,ht.ne]

theorem actual_fine_block_access_valid
    {d:ℕ}{hd:2≤d}{c:ℂ}{bound:ℕ}{B:ℝ}(T:Tower hd c bound B)(n l κ t:ℕ)
    (hk:κ<T.p (n+l+1))(ht:t≤l):
    actualFineBlockAccess T n l κ t<T.p (n+t+1):=by
  by_cases h:t=l
  · simpa[actualFineBlockAccess,h] using hk
  · rw[actualFineBlockAccess,if_neg h]
    exact Nat.mod_lt _ (T.p_pos _)

theorem actual_fine_block_departure_residue
    {d:ℕ}{hd:2≤d}{c:ℂ}{bound:ℕ}{B:ℝ}(T:Tower hd c bound B)(n l κ t:ℕ)(ht:t<l):
    actualFineBlockAccess T n l κ t=(actualPhysicalBlockDescendant T n l κ).val%T.p (n+t+1):=by
  have hD:T.p (n+t+1)∣T.p (n+l):=by
    have h:=tower_period_dvd T (n+t+1) (l-(t+1))
    simpa only[show n+t+1+(l-(t+1))=n+l by omega] using h
  rw[actualFineBlockAccess,if_neg ht.ne]
  exact (Nat.mod_mod_of_dvd κ hD).symm

theorem actual_fine_block_physical_vertex
    {d:ℕ}{hd:2≤d}{c:ℂ}{bound:ℕ}{B:ℝ}(T:Tower hd c bound B)(n l κ t:ℕ)(ht:t≤l):
    actualFineBlockAccess T n l κ t%T.p (n+t)=(T.residue n l (actualPhysicalBlockDescendant T n l κ) t).val:=by
  have hD:T.p (n+t)∣T.p (n+l):=by
    have h:=tower_period_dvd T (n+t) (l-t)
    simpa only[show n+t+(l-t)=n+l by omega] using h
  change actualFineBlockAccess T n l κ t%T.p (n+t)=(κ%T.p (n+l))%T.p (n+t)
  rw[Nat.mod_mod_of_dvd κ hD]
  by_cases h:t=l
  · rw[actualFineBlockAccess,if_pos h]
  · rw[actualFineBlockAccess,if_neg h]
    exact Nat.mod_mod_of_dvd _ (show T.p (n+t)∣T.p (n+t+1) from dvd_mul_right _ _)

/-- Restrict the infinite fine recursion to one genuine ancestry
block. Equality is literal including parent and final seed. -/
theorem actual_literal_ref_block_restriction
    {d:ℕ}{hd:2≤d}{c:ℂ}{bound:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c bound B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift δ:ℝ}{A:ℕ→ℕ→ℝ}
    (R:∀n κ,CommonAngleNativeRankStage X Emax Kshift n (A n κ))
    (init:ℕ→ℝ→ℂ)(n l κ:ℕ)(hl:0<l):
    let k:=actualFineBlockAccess T n l κ
    let Hi:=fun t=>actualDirectHighAccessBridge hd c 0 0 ((d:ℝ)^(k (t+1))*δ) ((d:ℝ)^(k t)*δ)
    let β:=fun t=>actualCommonStageBridgePath (R (n+t) (k (t+1)))
      ⟨k (t+1)%T.p (n+t+1),Nat.mod_lt _ (T.p_pos _)⟩
    let H:=actualLiteralAllAccessRef (δ:=δ) R init n (κ%T.p (n+1))
    ∀t≤l,actualLiteralAllAccessRef (δ:=δ) R init (n+t) (k t)=
      branchedLiteralReference (fun _ _=>0) (fun _=>H) (fun t _=>Hi t) (fun t _=>β t) t 0:=by
  intro k Hi β H
  intro t
  induction t with
  | zero=>
    intro ht
    simp only[Nat.add_zero,branchedLiteralReference]
    rw[show k 0=κ%T.p (n+1) from actual_fine_block_access_zero T n l κ hl]
  | succ t ih=>
    intro ht
    have hlt:t<l:=by omega
    have hp:k (t+1)%T.p (n+t+1)=k t:=actual_fine_block_access_parent T n l κ t hlt
    have h:=ih hlt.le
    rw[show n+(t+1)=n+t+1 by omega]
    change join (actualDirectHighAccessBridge hd c 0 0 ((d:ℝ)^(k (t+1))*δ)
      ((d:ℝ)^(k (t+1)%T.p (n+t+1))*δ))
      (join (actualLiteralAllAccessRef (δ:=δ) R init (n+t) (k (t+1)%T.p (n+t+1)))
        (β t))=_
    rw[hp,h]
    rfl

end GeneralMultibrot.ActualNormalizedFilledEnd
