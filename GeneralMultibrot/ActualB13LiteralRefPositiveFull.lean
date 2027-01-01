/-  Every literal fine reference is a full path outside the
WHOLE positive critical orbit, independent of any finite Q/F.
The proof keeps the exact ancestor sequence and all actual
full/partial ranked bridges. -/
module
public import GeneralMultibrot.ActualB13LiteralRootRegistryInit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2800000

theorem actual_literal_ref_positive_full
    {d:ℕ}{hd:2≤d}{c:ℂ}{bound:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c bound B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {Emax Kshift δ:ℝ}{A:ℕ→ℕ→ℝ}
    (R:∀n κ,CommonAngleNativeRankStage X Emax Kshift n (A n κ))(hδ:0<δ)
    (init:ℕ→ℝ→ℂ)
    (hInit:∀k<T.p 1,FullPath (positivePostcritical d c)ᶜ (actualSideStart hd c δ k)
      (phaseDivider T 0 ⟨k%T.p 0,Nat.mod_lt _ (T.p_pos _)⟩) (init k)):
    ∀n k,k<T.p (n+1)→FullPath (positivePostcritical d c)ᶜ (actualSideStart hd c δ k)
      (phaseDivider T n ⟨k%T.p n,Nat.mod_lt _ (T.p_pos _)⟩)
      (actualLiteralAllAccessRef (δ:=δ) R init n k):=by
  have hHeight(k:ℕ):δ≤(d:ℝ)^k*δ:=by
    have hd1:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
    simpa only[one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hd1) hδ.le
  intro n
  induction n with
  | zero=>intro k hk;exact hInit k hk
  | succ n ih=>
    intro k hk
    let v:Fin (T.p (n+1)):=⟨k%T.p (n+1),Nat.mod_lt _ (T.p_pos _)⟩
    have hOld:=ih v.val v.isLt
    have hHigh:FullPath (positivePostcritical d c)ᶜ (actualSideStart hd c δ k)
        (actualSideStart hd c δ v.val)
        (actualDirectHighAccessBridge hd c 0 0 ((d:ℝ)^k*δ) ((d:ℝ)^v.val*δ)):=
      (actual_high_join_path hd hc.1 hδ (hHeight k) (hHeight v.val)).mono inter_subset_right
    have hβ:=actualCommonStageBridgePath_safe (R n k) v
    exact hHigh.cat (hOld.cat hβ)

end GeneralMultibrot.ActualNormalizedFilledEnd
