/-  Complete scalar cutoff after all loss/horizon/lag parameters have
been fixed. In contrast to the earlier cutoff, this also pays the
stronger additive-corner bound εK used by the complete same-record
selection, and a supplied uniform outer collar cost. No scale or
path comparison enters this purely numerical argument. -/
module
public import GeneralMultibrot.ActualALNoncircularConstants
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ActualALNoncircularConstants
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1600000

theorem actual_complete_AL_record_absolute_cutoff {d b:ℕ}(hd:2≤d)(hb:2≤b)
    {δ:ℝ}(hδ:0<δ)(P:Parameters d b δ)(V:ℝ):
    ∃K₀:ℝ,0<K₀∧∀K≥K₀,
      0<K∧4*P.C/P.ε≤K∧424*(d:ℝ)≤K∧V≤K∧
      additiveLight P≤P.ε*K∧
      additiveCorner P≤P.ε*K∧
      additiveCorner P≤P.«λ»*wideFraction d*K∧
      (b:ℝ)^2*((additiveDegree P:ℝ)/2)≤wideFraction d*K/4∧
      6/δ≤wideFraction d*K/(2*(b:ℝ)^2):=by
  obtain ⟨R,hR,hCut⟩:=actual_last_width_cut hd hb hδ P
  let K₀:=max R (max V (additiveCorner P/P.ε))
  refine ⟨K₀,hR.trans_le (le_max_left _ _),?_⟩
  intro K hK
  obtain ⟨hPos,hC,hLarge,hLight,hCorner,hDegree,hBig⟩:=hCut K ((le_max_left _ _).trans hK)
  have hV:V≤K:=((le_max_left _ _).trans (le_max_right R _)).trans hK
  have he:additiveCorner P/P.ε≤K:=((le_max_right _ _).trans (le_max_right R _)).trans hK
  have hCorner':additiveCorner P≤P.ε*K:=by
    rw[mul_comm]
    exact (div_le_iff₀ P.εpos).1 he
  exact ⟨hPos,hC,hLarge,hV,hLight,hCorner',hCorner,hDegree,hBig⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
