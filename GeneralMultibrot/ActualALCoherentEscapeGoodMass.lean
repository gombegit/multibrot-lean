/- Recovery source: literal horizontal complement of the escaping
labels on the same chosen original measured rectangle family.
No assumption that a complete positive-height lift has a compact
terminal unless the true Borel terminal selector holds. -/
module
public import GeneralMultibrot.ActualALCoherentEscapeInitialData
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical ENNReal
open GeneralMultibrot.ActualALCoherentEscapeInitialData GeneralMultibrot.ActualALIncompletePrefix
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
namespace GeneralMultibrot.ActualALCoherentEscapeGoodMass
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {Y Y' K K':Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' K')(Inc:NestedInclusion A B)
variable {p m:ℕ}[NeZero p](C:Fin p→Set ℂ)
variable {X:Fin m→ℝ}{q:Fin m→ℂ→ℂ}(e f:Fin m→Option (Fin p))
variable (Q:HorizontalInitialData A B Inc C e f (X:=X) (q:=q))
def hLabels:Set (Fin m×ℝ):={ell|horizontal e f ell.1∧ell∈Lv X}
def hGood:Set (Fin m×ℝ):=hLabels (X:=X) e f\horizontalBad A B Inc C e f Q

theorem actual_horizontal_labels_meas:MeasurableSet (hLabels (X:=X) e f):=
  ((Set.toFinite {i:Fin m|horizontal e f i}).measurableSet.preimage measurable_fst).inter meas_Lv
theorem actual_horizontal_bad_sub:horizontalBad A B Inc C e f Q⊆hLabels (X:=X) e f:=
  fun ell h=>⟨h.1,h.2.1⟩

theorem actual_horizontal_good_selector(ell:Fin m×ℝ):
    ell∈hGood A B Inc C e f Q↔horizontal e f ell.1∧ell∈Lv X∧
      ell.2∈(Q.Lift ell.1).terminalSelector (terminal A C f ell.1):=by
  simp only[hGood,hLabels,horizontalBad,escapingLabels,Lv,mem_diff,mem_setOf_eq]
  tauto

theorem actual_horizontal_good_meas:MeasurableSet (hGood A B Inc C e f Q):=
  (actual_horizontal_labels_meas e f).diff (actual_horizontal_bad_meas A B Inc C e f Q)

theorem actual_horizontal_labels_mass(hX:∀i,0≤X i):
    (lm X).real (hLabels (X:=X) e f)=∑ i:Fin m,if horizontal e f i then X i else 0:=by
  have h:lm X (hLabels (X:=X) e f)=ENNReal.ofReal (∑i:Fin m,if horizontal e f i then X i else 0):=by
    rw[lm_apply (actual_horizontal_labels_meas e f),ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro i _
      by_cases hi:horizontal e f i
      · have hName:{x:ℝ|(i,x)∈hLabels (X:=X) e f}=Ioo 0 (X i):=by ext x;simp[hLabels,Lv,hi]
        rw[hName,inter_self,Real.volume_Ioo,sub_zero,if_pos hi]
      · have hName:{x:ℝ|(i,x)∈hLabels (X:=X) e f}=∅:=by ext x;simp[hLabels,Lv,hi]
        rw[hName,empty_inter,measure_empty,if_neg hi,ENNReal.ofReal_zero]
    · intro i _
      split_ifs with hi
      · exact hX i
      · exact le_rfl
  rw[measureReal_def,h,ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun i _=>by split_ifs <;> simp[hX i]

/-- True retained complete-label transverse mass. The a.e.
physical endpoint completion can be added separately by the
already checked actual partial-lift landing theorem. -/
theorem actual_horizontal_good_mass(hX:∀i,0≤X i){η:ℝ}
    (hBad:(lm X).real (horizontalBad A B Inc C e f Q)≤η):
    (∑i:Fin m,if horizontal e f i then X i else 0)-η≤
      (lm X).real (hGood A B Inc C e f Q):=by
  rw[hGood,measureReal_sdiff (actual_horizontal_bad_sub A B Inc C e f Q)
    (actual_horizontal_bad_meas A B Inc C e f Q),actual_horizontal_labels_mass e f hX]
  linarith

end GeneralMultibrot.ActualALCoherentEscapeGoodMass
