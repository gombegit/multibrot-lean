/- AL9.2 genuine outer-star separator area, corrected for
general degree: distinct h+1 inverse separator centers may
return to DIFFERENT old stars. Choose the finite union of all
actual selected separator centers (at most r times 14p), use
at most b actual incident target flower labels per center,
and one true regular sheet per class at that center. The
accumulated physical metric has area ≤14*r*p*b*K; r distinct
literal visits imply mass ≤14*b*p*K/r. No d^r or single-target-
star assumption. Source-only, actual S2 routes pending. -/
module
public import GeneralMultibrot.ActualALPrimaryAuxiliaryTestAssembly
public import GeneralMultibrot.ActualALOuterVisitMetricBudget
public import GeneralMultibrot.ActualALModelSeparatorVisit
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical ENNReal BigOperators
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.ActualALSheetMetricAggregate GeneralMultibrot.ActualALStarWeightCapacity
open GeneralMultibrot.ActualALMeasuredStarSelection GeneralMultibrot.ActualALLiteralDepthMetricTests
open GeneralMultibrot.ActualALFullMeasuredLiftFlow GeneralMultibrot.ActualALOuterVisitMetricBudget
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve)
namespace GeneralMultibrot.ActualALGlobalOuterSeparatorMetric
set_option autoImplicit false
set_option maxHeartbeats 2700000

variable {p m e:ℕ}{Y:Set ℂ}{N:Option (Fin p)→Filter ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable {H:Sys Y N P h}(a:Fin m→Arc P h)(D:MeasuredCanonicalFamily H a)
variable (J:Finset (Fin m))(B:SheetAtlas (X:=D.X) (J:=J×Fin e))
variable (hLabel:∀j,B.label j=j.1.val)
variable {Center:Type}(sep:Fin m→Finset Center)
def centers:Finset Center:=Finset.univ.biUnion sep
local notation "R"=>centers sep

theorem actual_selected_separator_union_count {r:ℕ}(hSep:∀i,(sep i).card≤r):
    (centers sep).card≤m*r:=by
  unfold centers
  simpa using Finset.card_biUnion_le_card_mul Finset.univ sep r (fun i _=>hSep i)

variable (Pr:(centers sep)→Finset (J×Fin e)) (Ar:(centers sep)→Finset (Fin m))(Holes:(centers sep)→Finset (Fin p))

/-- Each selected actual center has a different possible target
star. Ar z is its genuine target class list and Holes z is the
finite incident target palette. Pr z consists of the primary
actual inverse sheets for that center. Its uniqueness per
original class follows from physical disk sheet marking. -/
theorem actual_selected_center_metric_area (b:ℕ)
    {K:ℝ}(hK:0≤K)(hScale:∀i:Fin p,1/h (some i)≤2*K)
    (hInc:∀i,∑k,incid a k i*D.X k≤1/h i)
    (hHol:∀z:R,(Holes z).card≤b)
    (hEnds:∀z:R,∀k∈Ar z,∃i∈Holes z,∃j∈Holes z,(a k).e=some i∧(a k).f=some j)
    (hPr:∀z:R,∀j∈Pr z,B.label j∈Ar z)
    (hOne:∀z:R,∀k∈Ar z,((Pr z).filter (fun j=>B.label j=k)).card≤1):
    ∀z:R,∫⁻w,(metric B (Pr z) w)^2≤ENNReal.ofReal ((b:ℝ)*K):=by
  intro z
  have h0:=actual_metric_local_area B (fun k=>D.rect.nonneg k) (Pr z) (Ar z) 1 (hPr z) (hOne z)
  have h1:=actual_star_weight_le a D (Ar z) (Holes z) (hEnds z) hK
    (fun i _=>hScale i) hInc
  simp only [Nat.cast_one,one_mul] at h0
  refine h0.trans (ENNReal.ofReal_le_ofReal ?_)
  exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hHol z) hK)

def outerMetric(w:ℂ):ℝ≥0∞:=(∑z:R,(metric B (Pr z) w)^2)^(1/2:ℝ)

theorem actual_outer_metric_meas:Measurable (outerMetric a D J B sep Pr):=
  (Finset.measurable_fun_sum Finset.univ (fun z _=>(actual_metric_meas B (Pr z)).pow_const 2)).pow_const _

theorem actual_outer_metric_area:
    ∫⁻w,(outerMetric a D J B sep Pr w)^2=∑z:R,∫⁻w,(metric B (Pr z) w)^2:=by
  have hSq(w:ℂ):(outerMetric a D J B sep Pr w)^2=∑z:R,(metric B (Pr z) w)^2:=by
    unfold outerMetric
    rw[←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
    norm_num
  simp_rw[hSq]
  exact lintegral_finsetSum _ (fun z _=>(actual_metric_meas B (Pr z)).pow_const 2)

theorem actual_outer_metric_dominates(z:R)(j:J×Fin e)(hj:j∈Pr z)(w:ℂ):
    B.ρ j w≤outerMetric a D J B sep Pr w:=by
  refine (actual_metric_dominates B (Pr z) j hj w).trans ?_
  calc
    metric B (Pr z) w=((metric B (Pr z) w)^2)^(1/2:ℝ):=by
      rw[←ENNReal.rpow_natCast,←ENNReal.rpow_mul];norm_num
    _≤outerMetric a D J B sep Pr w:=ENNReal.rpow_le_rpow
      (Finset.single_le_sum (f:=fun z:R=>(metric B (Pr z) w)^2) (fun _ _=>bot_le) (Finset.mem_univ z)) (by norm_num)

variable {S:Set ℂ}{ι:ℂ→ℂ}(L:∀i,MarkedInitialLift (D.X i) (D.q i) ι S)
variable {Star:Type}(G:Set (Fin m×ℝ))(A:LiteralGaps (Star:=Star) L G)(Flow₀:ActualOriginalFlow L)

include Flow₀ in
/-- One global outer mask, one common physical metric. The
selected center set may include preimages of different targets.
The hVisit field is the exact distinct literal separator-gap
output of actual_AL_model_separator_visit and
actual_AL_distinct_selected_visits, with the same sheet
registered by the actual physical proper-reference theorem.
The length gain uses that very same literal original path. -/
theorem actual_global_outer_separator_mass
    {r b:ℕ}(hr:0<r)(hm:m≤14*p)(hSep:∀i,(sep i).card≤r)
    {K:ℝ}(hK:0<K)(hScale:∀i:Fin p,1/h (some i)≤2*K)
    (hInc:∀i,∑k,incid a k i*D.X k≤1/h i)
    (hHol:∀z:R,(Holes z).card≤b)
    (hEnds:∀z:R,∀k∈Ar z,∃i∈Holes z,∃j∈Holes z,(a k).e=some i∧(a k).f=some j)
    (hPr:∀z:R,∀j∈Pr z,B.label j∈Ar z)
    (hOne:∀z:R,∀k∈Ar z,((Pr z).filter (fun j=>B.label j=k)).card≤1)
    {E:Set (Fin m×ℝ)}(hE:E⊆G)
    (hVisit:∀ell∈E,∃g:Fin r→ℝ×ℝ,Injective g∧(∀i,g i∈A.gaps ell)∧
      ∀i,∃z:R,∃j∈Pr z,gapUnit L (B.ρ j) ell (g i)):
    (lm D.X).real E≤(14*(b:ℝ))*((p:ℝ)*K)/(r:ℝ):=by
  have hA:=actual_selected_center_metric_area a D J B sep Pr Ar Holes b hK.le hScale hInc hHol hEnds hPr hOne
  have hCard:(centers sep).card≤14*p*r:=(actual_selected_separator_union_count sep hSep).trans (Nat.mul_le_mul_right _ hm)
  have hCardR:((centers sep).card:ℝ)≤14*(p:ℝ)*(r:ℝ):=by exact_mod_cast hCard
  have hArea:∫⁻w,(outerMetric a D J B sep Pr w)^2≤ENNReal.ofReal ((r:ℝ)*(14*(b:ℝ))*((p:ℝ)*K)):=by
    rw[actual_outer_metric_area a D J B sep Pr]
    refine (Finset.sum_le_sum fun z _=>hA z).trans ?_
    rw[Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    rw[←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (show 0≤((centers sep).card:ℝ) by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _≤(14*(p:ℝ)*(r:ℝ))*((b:ℝ)*K):=mul_le_mul_of_nonneg_right hCardR (by positivity)
      _=_:=by ring
  have hAr:∫⁻w,(outerMetric a D J B sep Pr w)^2 ∂volume.restrict S≤
    ENNReal.ofReal ((r:ℝ)*(14*(b:ℝ))*((p:ℝ)*K)):=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans hArea
  refine actual_outer_star_mass_of_visits L G A Flow₀ hr (by positivity) (by positivity)
    (actual_outer_metric_meas a D J B sep Pr) hE hAr ?_
  intro ell he
  obtain ⟨g,hi,hg,hUnit⟩:=hVisit ell he
  refine ⟨g,hi,hg,?_⟩
  intro i
  obtain ⟨z,j,hj,gd,hGain⟩:=hUnit i
  refine ⟨gd,hGain.trans ?_⟩
  unfold length
  exact lintegral_mono fun t=>actual_outer_metric_dominates a D J B sep Pr z j hj _

end GeneralMultibrot.ActualALGlobalOuterSeparatorMetric
