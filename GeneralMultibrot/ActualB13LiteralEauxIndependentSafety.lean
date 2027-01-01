/-  The literal Eaux family is well-defined and safe independently
of the paired finite dictionary. Its complete rank prefix avoids
all positive critical marks; only the fixed terminal connector
requires the actual own finite prefix. -/
module
public import GeneralMultibrot.ActualB13LiteralRefPositiveFull
public import GeneralMultibrot.ActualB13StableTrueESideSafety
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3200000

theorem actual_literal_Eaux_independent_safety
    {d:ℕ}{hd:2≤d}{c:ℂ}{bound:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c bound B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    (S:StableRankTerminalFamily V)
    {Emax Kshift δ:ℝ}{A:ℕ→ℕ→ℝ}
    (R:∀n κ,CommonAngleNativeRankStage X Emax Kshift n (A n κ))
    (RT:∀n,CommonAngleNativeRankStage X Emax Kshift n (S.seedAngle n))
    (hδ:0<δ)(init:ℕ→ℝ→ℂ)
    (hInit:∀k<T.p 1,FullPath (positivePostcritical d c)ᶜ (actualSideStart hd c δ k)
      (phaseDivider T 0 ⟨k%T.p 0,Nat.mod_lt _ (T.p_pos _)⟩) (init k)):
    ∀n k,k<T.p (n+1)→LandedPath (finitePostcritical d c (T.p (n+1)))ᶜ
      (actualSideStart hd c δ k) (actualSideMark d c k)
      (actualLiteralAllAccessEaux (δ:=δ) S R RT init n k):=by
  intro n k hk
  let N:=T.p (n+1)
  let v:Fin N:=⟨k,hk⟩
  let i:=actualChildParent T n v
  let β:=actualCommonStageBridgePath (RT n) v
  have hSub:(positivePostcritical d c)ᶜ⊆(finitePostcritical d c N)ᶜ:=
    compl_subset_compl.2 (finitePostcritical_subset_positive _ _ _)
  have hRef:=actual_literal_ref_positive_full R hδ init hInit n k hk
  have hp:FullPath (finitePostcritical d c N)ᶜ (actualSideStart hd c δ k)
      (phaseDivider T n i) (actualLiteralAllAccessRef (δ:=δ) R init n k):=hRef.mono hSub
  have hβ:FullPath (finitePostcritical d c N)ᶜ (phaseDivider T n i) (phaseDivider T (n+1) v) β:=
    (actualCommonStageBridgePath_safe (RT n) v).mono hSub
  let h:ℝ→ℂ:=(criticalIter d c)^[k]∘(S.terminal n).base.g
  have hFamily:=actual_forward_access_family (S.terminal n).base.proper.1
    (S.terminal n).base.proper.2.1 (S.terminal n).base.proper.2.2.1 (S.terminal n).base.proper.2.2.2
  have hTail:LandedPath (finitePostcritical d c N)ᶜ (phaseDivider T (n+1) v)
      (actualSideMark d c k) h:=by
    simpa only[h,phaseDivider,v,forwardAccess,actualSideMark,Nat.add_sub_cancel] using
      hFamily.1 (k+1) ⟨by omega,by omega⟩
  have hCon:=hp.cat hβ
  have hClass:=hCon.refl_class.cat (Lnd.refl hTail.1 hTail.2.1)
    (hCon.2.2.2.trans hTail.2.2.1.symm)
  have hPath:LandedPath (finitePostcritical d c N)ᶜ (actualSideStart hd c δ k) (actualSideMark d c k)
      (join (join (actualLiteralAllAccessRef (δ:=δ) R init n k) β) h):=
    ⟨hClass.left_path.1,hClass.left_path.2.1,(join_zero _ _).trans hCon.2.2.1,(join_one _ _).trans hTail.2.2.2⟩
  simpa only[actualLiteralAllAccessEaux,v,β,h,N,Nat.mod_eq_of_lt hk] using hPath

end GeneralMultibrot.ActualNormalizedFilledEnd
