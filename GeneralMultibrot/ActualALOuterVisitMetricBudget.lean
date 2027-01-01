/- AL outer-star repeated visits, measured on the literal original
leaf. The selected sheet count is linear in the number r of actual
separator visits; no exponential global return degree is used here.
Physical S2/S4 must supply the actual local metric atlas. -/
module
public import GeneralMultibrot.ActualALLiteralDepthMetricTests
@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory
open scoped Classical ENNReal BigOperators
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.FoliatedRectangleFlow.Flow
open GeneralMultibrot.ActualALFullMeasuredLiftFlow GeneralMultibrot.ActualALLiteralDepthMetricTests
namespace GeneralMultibrot.ActualALOuterVisitMetricBudget
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {m:ℕ}{X:Fin m→ℝ}{q:Fin m→ℂ→ℂ}{ι:ℂ→ℂ}{D:Set ℂ}
variable (L:∀i,MarkedInitialLift (X i) (q i) ι D)
variable {Star:Type}(G:Set (Fin m×ℝ))(A:LiteralGaps (Star:=Star) L G)
variable (F:ActualOriginalFlow L)

local notation "Ipar"=>Ioo (0:ℝ) 1

include F in
/-- The same r distinct genuine contact gaps have r units of
length in one accumulated physical metric. The true selected
sheet area is at most r*C*W; its ratio C is local. -/
theorem actual_outer_star_mass_of_visits {r:ℕ}(hr:0<r){W C:ℝ}(hW:0≤W)(hC:0≤C)
    {ρ:ℂ→ℝ≥0∞}(hρ:Measurable ρ)
    {E:Set (Fin m×ℝ)}(hE:E⊆G)
    (hArea:∫⁻z,ρ z^2 ∂volume.restrict D≤ENNReal.ofReal ((r:ℝ)*C*W))
    (hVisit:∀ell∈E,∃g:Fin r→ℝ×ℝ,Injective g∧
      (∀i,g i∈A.gaps ell)∧∀i,gapUnit L ρ ell (g i)):
    (lm X).real E≤C*W/(r:ℝ):=by
  have hL:∀ell∈E,(r:ℝ≥0∞)≤F.F.len ρ ell Ipar:=by
    intro ell he
    obtain ⟨g,hInj,hG,hLen⟩:=hVisit ell he
    let J:=fun i:Fin r=>Ioo (g i).1 (g i).2
    apply F.F.actual_disjoint_segment_length_bound ρ ell J
    · exact fun _=>measurableSet_Ioo
    · intro i j hne
      exact A.disjoint ell (hE he) _ (hG i) _ (hG j) (hInj.ne hne)
    · intro i
      have hb:=A.bounds ell (hE he) _ (hG i)
      exact Ioo_subset_Ioo hb.1 hb.2.2
    · intro i
      obtain ⟨hs,hst,ht⟩:=A.bounds ell (hE he) _ (hG i)
      exact actual_original_gap_gain L F (A.complete ell (hE he)) hs hst ht hρ (hLen i)
  have hM:=F.F.length_area hρ hL
  have hM':(r:ℝ≥0∞)^2*(lm X) E≤ENNReal.ofReal ((r:ℝ)*C*W):=hM.trans (by simpa using hArea)
  have he:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hM'
  have hnn:0≤(r:ℝ)*C*W:=by positivity
  rw[ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,ENNReal.toReal_ofReal hnn] at he
  have hrR:0<(r:ℝ):=by exact_mod_cast hr
  apply (le_div_iff₀ hrR).2
  apply le_of_mul_le_mul_left ?_ hrR
  simpa only[measureReal_def,pow_two,mul_assoc,mul_comm,mul_left_comm] using he

end GeneralMultibrot.ActualALOuterVisitMetricBudget
