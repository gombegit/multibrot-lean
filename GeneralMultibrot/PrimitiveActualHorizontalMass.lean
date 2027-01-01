/- Exact half-of-oriented horizontal support weight equals the full
transverse mass of its one-orientation physical rectangle family.
This fills the numeric mass identification before actual measure
trimming; no discarded leaf mass is hidden in the definition. -/
module
public import GeneralMultibrot.PrimitiveActualArcBookkeeping
public import GeneralMultibrot.FoliatedRectangleFlow
@[expose] public section
noncomputable section
open Set Finset MeasureTheory
open scoped Classical BigOperators ENNReal
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveActualArcBookkeeping
open GeneralMultibrot.FoliatedRectangleFlow
namespace GeneralMultibrot.PrimitiveActualHorizontalMass
set_option maxHeartbeats 1300000

variable {p m:ℕ}[NeZero p]
variable (e f:Fin m→Option (ZMod p))(X:Fin m→ℝ)

theorem exact_horizontal_weight_sum (hX:∀k,0≤X k):
    (∑a:Oriented e f X,weight e f X a)/2=
      ∑k,if e k=none∨f k=none then 0 else X k:=by
  rw [Fintype.sum_prod_type]
  have hEach(k:Horizontal e f X):(∑b:Bool,weight e f X (k,b))=2*X k.val:=by
    rw [Fintype.sum_bool];simp [weight];ring
  simp_rw [hEach]
  rw [←Finset.sum_subtype (Finset.univ.filter (inner e f X)) (fun k=>by simp) (fun k=>2*X k)]
  rw [Finset.sum_filter]
  have hEq:∀k:Fin m,(if inner e f X k then 2*X k else 0)=2*(if e k=none∨f k=none then 0 else X k):=by
    intro k
    by_cases hk:inner e f X k
    · have hnone:¬(e k=none∨f k=none):=fun h=>h.elim hk.1.1 hk.1.2
      simp [hk,hnone]
    · by_cases hnone:e k=none∨f k=none
      · simp [hk,hnone]
      · have hzero:X k=0:=le_antisymm (not_lt.mp (fun h=>hk ⟨not_or.mp hnone,h⟩)) (hX k)
        simp [hk,hnone,hzero]
  simp_rw [hEq]
  rw [←Finset.mul_sum]
  ring

/-- The exact actual finite transverse measure is the horizontal weight
before physical pruning/trim; its atoms vanish independently. -/
theorem actual_horizontal_transverse_mass (hX:∀k,0≤X k):
    let W:Fin m→ℝ:=fun k=>if e k=none∨f k=none then 0 else X k
    (lm W).real univ=(∑ a:Oriented e f X,weight e f X a)/2:=by
  intro W
  have hW:∀k,0≤W k:=fun k=>by dsimp [W];split_ifs;exact le_rfl;exact hX k
  rw [measureReal_def,lm_univ hW,ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _=>hW k)]
  exact (exact_horizontal_weight_sum e f X hX).symm

end GeneralMultibrot.PrimitiveActualHorizontalMass
