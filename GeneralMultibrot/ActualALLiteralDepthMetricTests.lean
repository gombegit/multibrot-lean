/- Reconstructed actual AL8--10 tests on the very same original
measured labels. Two visits and excursions are defined from the
literal physical gap registry, not from separately assigned
scalar bad families. Positive-height metric lengths are those
of the chosen actual holomorphic source lift. Fresh checker pending. -/
module
public import GeneralMultibrot.ActualALCoherentMeasuredTimeFlow
public import GeneralMultibrot.ActualALMeasuredStarSelection
public import GeneralMultibrot.ActualALSheetMetricAggregate
public import GeneralMultibrot.CanonicalActualThresholdGoodMass
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical ENNReal BigOperators
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.FoliatedRectangleFlow.Flow GeneralMultibrot.CanonicalActualCompleteLiftSegment
open GeneralMultibrot.ActualALFullMeasuredLiftFlow GeneralMultibrot.ActualALMeasuredStarSelection
open GeneralMultibrot.RectangularTrimming (smoothCurve)
open GeneralMultibrot.ParametricWidth
namespace GeneralMultibrot.ActualALLiteralDepthMetricTests
set_option autoImplicit false
set_option maxHeartbeats 2800000

variable {m:ℕ}{X:Fin m→ℝ}{q:Fin m→ℂ→ℂ}{ι:ℂ→ℂ}{D:Set ℂ}
variable (L:∀i,MarkedInitialLift (X i) (q i) ι D)
variable {Star:Type} (G:Set (Fin m×ℝ))
local notation "Λ"=>Fin m×ℝ
local notation "Ipar"=>Ioo (0:ℝ) 1
local notation "μ"=>lm X

/-- Actual contact gap registry is supplied by the genuine complete
physical path and its compact contact set. The tag is the actual
star of the essential piece; none is precisely trivial/hop in the
physical application. Every interval is in the original heights. -/
structure LiteralGaps where
  complete:∀ell∈G,∀t∈Ipar,linePt ell.2 t∈(L ell.1).Good
  gaps:Λ→Set (ℝ×ℝ)
  bounds:∀ell∈G,∀g∈gaps ell,0≤g.1∧g.1<g.2∧g.2≤1
  disjoint:∀ell∈G,∀g∈gaps ell,∀h∈gaps ell,g≠h→Disjoint (Ioo g.1 g.2) (Ioo h.1 h.2)
  tag:Λ→(ℝ×ℝ)→Option Star

variable (A:LiteralGaps (Star:=Star) L G)(x:Star)
def twice:Set Λ:={ell|ell∈G∧∃g∈A.gaps ell,∃h∈A.gaps ell,g≠h∧A.tag ell g=some x∧A.tag ell h=some x}
def excursion:Set Λ:={ell|ell∈G∧∃g∈A.gaps ell,A.tag ell g≠none∧A.tag ell g≠some x}

def gapUnit(ρ:ℂ→ℝ≥0∞)(ell:Λ)(g:ℝ×ℝ):Prop:=
  ∃sd:DifferentiableOn ℝ (fun u=>actualLiftedLeaf L ell (g.1+u*(g.2-g.1))) Ipar,
    1≤length (smoothCurve (fun u=>actualLiftedLeaf L ell (g.1+u*(g.2-g.1))) sd.continuousOn) ρ

/-- The main metric comes from one actual primary trim sheet per
selected marked class. The auxiliary metric uses a finite local
sheet palette, on support disjoint from the main one. W is the
true sum of original star rectangle weights. -/
structure DepthTest (W C:ℝ) where
  F:ActualOriginalFlow L
  corner:Set Λ
  ρ:ℂ→ℝ≥0∞
  σ:ℂ→ℝ≥0∞
  measρ:Measurable ρ
  measσ:Measurable σ
  areaρ:∫⁻z,ρ z^2 ∂volume.restrict D≤ENNReal.ofReal W
  areaσ:∫⁻z,σ z^2 ∂volume.restrict D≤ENNReal.ofReal (C*W)
  disj:∀z,ρ z=0∨σ z=0
  one:∀ell∈G\corner,∃g∈A.gaps ell,A.tag ell g=some x
  gainρ:∀ell∈G\corner,∀g∈A.gaps ell,A.tag ell g=some x→ gapUnit L ρ ell g
  -- Only the first actual departure from the finite incident
  -- palette needs a counted auxiliary sheet. Distant later
  -- excursions are NOT charged to this local density.
  gainσ:∀ell∈excursion L G A x\corner,∃g∈A.gaps ell,
    A.tag ell g≠none∧A.tag ell g≠some x∧gapUnit L σ ell g

variable {W C:ℝ}(T:DepthTest L G A x W C)

theorem actual_main_gap_len(ell:Λ)(he:ell∈G\T.corner)(g:ℝ×ℝ)(hg:g∈A.gaps ell)(hTag:A.tag ell g=some x):
    1≤T.F.F.len T.ρ ell (Ioo g.1 g.2):=by
  obtain ⟨hs,hst,ht⟩:=A.bounds ell he.1 g hg
  exact actual_original_gap_gain L T.F (A.complete ell he.1) hs hst ht T.measρ (T.gainρ ell he g hg hTag)

theorem actual_other_gap_len(ell:Λ)(he:ell∈G\T.corner)(g:ℝ×ℝ)(hg:g∈A.gaps ell)
    (hGain:gapUnit L T.σ ell g):
    1≤T.F.F.len T.σ ell (Ioo g.1 g.2):=by
  obtain ⟨hs,hst,ht⟩:=A.bounds ell he.1 g hg
  exact actual_original_gap_gain L T.F (A.complete ell he.1) hs hst ht T.measσ hGain

theorem actual_main_full_len(ell:Λ)(he:ell∈G\T.corner):1≤T.F.F.len T.ρ ell Ipar:=by
  obtain ⟨g,hg,hTag⟩:=T.one ell he
  have hB:=A.bounds ell he.1 g hg
  exact (actual_main_gap_len L G A x T ell he g hg hTag).trans (T.F.F.len_mono_set
    (Ioo_subset_Ioo hB.1 hB.2.2))

theorem actual_twice_full_len(ell:Λ)(he:ell∈twice L G A x\T.corner):2≤T.F.F.len T.ρ ell Ipar:=by
  obtain ⟨hG,g,hg,k,hk,hne,hTag,hTag'⟩:=he.1
  let J:Fin 2→Set ℝ:=![Ioo g.1 g.2,Ioo k.1 k.2]
  have hgB:=A.bounds ell hG g hg
  have hkB:=A.bounds ell hG k hk
  have hL:∀i:Fin 2,1≤T.F.F.len T.ρ ell (J i):=by
    intro i
    fin_cases i
    · exact actual_main_gap_len L G A x T ell ⟨hG,he.2⟩ g hg hTag
    · exact actual_main_gap_len L G A x T ell ⟨hG,he.2⟩ k hk hTag'
  have hDis:Pairwise fun i j:Fin 2=>Disjoint (J i) (J j):=by
    intro i j h
    fin_cases i <;> fin_cases j
    · exact False.elim (h rfl)
    · exact A.disjoint ell hG g hg k hk hne
    · exact (A.disjoint ell hG g hg k hk hne).symm
    · exact False.elim (h rfl)
  have hSub:∀i:Fin 2,J i⊆Ipar:=by
    intro i
    fin_cases i
    · exact Ioo_subset_Ioo hgB.1 hgB.2.2
    · exact Ioo_subset_Ioo hkB.1 hkB.2.2
  have hMeas:∀i:Fin 2,MeasurableSet (J i):=by intro i;fin_cases i <;> exact measurableSet_Ioo
  exact_mod_cast T.F.F.actual_disjoint_segment_length_bound T.ρ ell J hMeas hDis hSub hL

theorem actual_excursion_full_len(ell:Λ)(he:ell∈excursion L G A x\T.corner):1≤T.F.F.len T.σ ell Ipar:=by
  have hG:ell∈G:=he.1.1
  obtain ⟨g,hg,_,_,hGain⟩:=T.gainσ ell he
  have hB:=A.bounds ell hG g hg
  exact (actual_other_gap_len L G A x T ell ⟨hG,he.2⟩ g hg hGain).trans
    (T.F.F.len_mono_set (Ioo_subset_Ioo hB.1 hB.2.2))

/-- Actual nonmeasurable repeated-visit and excursion losses.
All unit lengths were derived from literal physical pieces. -/
theorem actual_depth_measured_defects {S:Set Λ}(hS:MeasurableSet S)(hG:G⊆S)
    (hW:0≤W)(hC:0≤C){θ:ℝ}(hθ:0<θ):
    2*(lm X).real (twice L G A x)≤W-(lm X).real G+3*(lm X).real T.corner∧
    2*θ*(lm X).real (excursion L G A x)≤W-(lm X).real G+θ^2*C*W+(1+2*θ)*(lm X).real T.corner:=by
  have hTwo:=T.F.F.actual_good_two_visit_defect (E:=twice L G A x) (B:=T.corner) (X:=ENNReal.ofReal W) T.measρ hS hG (fun _ he=>he.1)
    ENNReal.ofReal_ne_top (by simpa using T.areaρ) (actual_main_full_len L G A x T)
    (actual_twice_full_len L G A x T)
  have hExc:=T.F.F.actual_good_excursion_defect (E:=excursion L G A x) (B:=T.corner)
    (X:=ENNReal.ofReal W) (D:=ENNReal.ofReal (C*W)) T.measρ T.measσ (θ:=ENNReal.ofReal θ)
    ENNReal.ofReal_ne_top T.disj hS hG (fun _ he=>he.1)
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (by simpa using T.areaρ) (by simpa using T.areaσ)
    (actual_main_full_len L G A x T) (actual_excursion_full_len L G A x T)
  refine ⟨?_,?_⟩
  · simpa only[ENNReal.toReal_ofReal hW,measureReal_def] using hTwo
  · rw[ENNReal.toReal_ofReal hW,ENNReal.toReal_ofReal (mul_nonneg hC hW),ENNReal.toReal_ofReal hθ.le] at hExc
    simpa only[measureReal_def,mul_assoc] using hExc

/-- Excluding exactly the two literal masks yields exactly one
nontrivial gap, in the selected main star. All remaining contact
gaps have the actual trivial/hop tag. -/
theorem actual_unique_essential_gap(ell:Λ)(he:ell∈G)(hB:ell∉T.corner)
    (hT:ell∉twice L G A x)(hE:ell∉excursion L G A x):
    ∃g∈A.gaps ell,A.tag ell g=some x∧
      ∀k∈A.gaps ell,k≠g→A.tag ell k=none:=by
  obtain ⟨g,hg,hTag⟩:=T.one ell ⟨he,hB⟩
  refine ⟨g,hg,hTag,?_⟩
  intro k hk hne
  by_contra hn
  have he':A.tag ell k=some x:=by
    by_contra hother
    exact hE ⟨he,k,hk,hn,hother⟩
  exact hT ⟨he,g,hg,k,hk,hne.symm,hTag,he'⟩

end GeneralMultibrot.ActualALLiteralDepthMetricTests
