/- Root collars and the finite model QC comparison must share
ONE high cutoff. Enlarge the already fixed patch cutoff once,
choosing the actual reference point with the required norm.
The original patch and twists, their low regions and all marked
data remain unchanged. -/
module
public import GeneralMultibrot.ActualB13FixedRankPatchControl
public import GeneralMultibrot.ActualB13PairedHighCutoffBeforeCharts
@[expose] public section
noncomputable section
open Set Metric Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualNormalizedFilledEnd

theorem actual_fixed_rank_patch_control_enlarge_cutoff
    {d:ℕ}(hd:2≤d){a b a₀ b₀:ℂ}(ha₀:a₀∈multibrotSet d)
    {Ja Jb:ℂ≃ₜℂ}{C:ℝ}(Control:FixedRankPatchControl hd a b a₀ b₀ Ja Jb C)(Hmin:ℝ):
    ∃Q:FixedRankPatchControl hd a b a₀ b₀ Ja Jb C,
      Control.δ≤Q.δ∧Hmin≤Q.δ∧Q.W=Control.W∧Q.R=Control.R∧
        Q.H₀=Control.H₀∧Q.twistLow=Control.twistLow∧Q.twistHigh=Control.twistHigh:=by
  obtain ⟨δ,hδ,hGe,hRef⟩:=actual_choose_outer_reference_point hd ha₀ (Homeomorph.refl ℂ)
    0 Control.R (max Control.δ Hmin)
  have hOld:Control.δ≤δ:=(le_max_left _ _).trans hGe
  have hMin:Hmin≤δ:=(le_max_right _ _).trans hGe
  let Q:FixedRankPatchControl hd a b a₀ b₀ Ja Jb C:={
    Control with
    δ:=δ
    hδ:=hδ
    modelRef:=by simpa using hRef
    patch:=by
      intro F βF hF hMap
      obtain ⟨P,βP,hQP,hEq,hHigh⟩:=Control.patch F βF hF hMap
      exact ⟨P,βP,hQP,hEq,fun t ht θ=>hHigh t (hOld.trans ht) θ⟩
    hTwδ:=Control.hTwδ.trans (Real.exp_le_exp.2 hOld)
    }
  exact ⟨Q,hOld,hMin,rfl,rfl,rfl,rfl,rfl⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
