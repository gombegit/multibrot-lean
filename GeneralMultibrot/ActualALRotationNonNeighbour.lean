/- AL9.3 actual non-neighbour weight via genuine linked marked
canonical widths. The surviving one-piece rotated family is
measured by the actual geometric source trim metric, not a
separately postulated scalar mass. Fresh checker pending. -/
module
public import GeneralMultibrot.ActualALLiteralDepthMetricTests
public import GeneralMultibrot.ActualALStarWeightCapacity
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical ENNReal BigOperators
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualALMeasuredStarSelection GeneralMultibrot.ActualALLiteralDepthMetricTests
open GeneralMultibrot.ActualALStarSelectionScalar GeneralMultibrot.ActualALFullMeasuredLiftFlow
open GeneralMultibrot.FoliatedRectangleFlow.Flow
namespace GeneralMultibrot.ActualALRotationNonNeighbour
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {p m:ℕ}{Y:Set ℂ}{N:Option (Fin p)→Filter ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable {H:Sys Y N P h}(a:Fin m→Arc P h)(D:MeasuredCanonicalFamily H a)
variable {U:Set ℂ}{ι:ℂ→ℂ}(L:∀i,MarkedInitialLift (D.X i) (D.q i) ι U)
variable {Star:Type}(G:Set (Fin m×ℝ))(A:LiteralGaps (Star:=Star) L G)(x:Star)
variable (J Non:Finset (Fin m))

local notation "Ipar"=>Ioo (0:ℝ) 1
variable {C:ℝ}(T:DepthTest L G A x (starWeight D J) C)

/-- Each true non-neighbour original class has an actual rotated
canonical class, linked on the common physical universal cover.
The per-class selected metric is the true local sheet metric of
that rotated class. All tested pieces are literal original gaps. -/
structure RotationTest (B:ℝ) where
  rot:Non→Arc P h
  wide:∀k:Non,D.X k.val=(a k.val).wid-2
  linked:∀k:Non,(a k.val).wid*(rot k).wid≤1
  pos:∀k:Non,0≤(rot k).wid
  ρ:Non→ℂ→ℝ≥0∞
  meas:∀k,Measurable (ρ k)
  area:∀k,∫⁻z,(ρ k z)^2 ∂volume.restrict U≤ENNReal.ofReal (B*(rot k).wid)
  route:∀k:Non,∀ell∈G,ell.1=k.val→ell∉T.corner→ell∉twice L G A x→
    ∃g∈A.gaps ell,gapUnit L (ρ k) ell g

variable {B:ℝ}(R:RotationTest a D L G A x J Non T B)

def onePiece(k:Non):Set (Fin m×ℝ):={ell|ell∈G∧ell.1=k.val∧ell∉T.corner∧ell∉twice L G A x}

include R

theorem actual_linked_one_piece_mass(k:Non)(hB:0≤B):
    (lm D.X).real (onePiece a D L G A x J Non T k)≤B/2:=by
  let E:=onePiece a D L G A x J Non T k
  have hL:∀ell∈E,1≤T.F.F.len (R.ρ k) ell Ipar:=by
    intro ell he
    obtain ⟨g,hg,hGain⟩:=R.route k ell he.1 he.2.1 he.2.2.1 he.2.2.2
    obtain ⟨hs,hst,ht⟩:=A.bounds ell he.1 g hg
    exact (actual_original_gap_gain L T.F (A.complete ell he.1) hs hst ht (R.meas k) hGain).trans
      (T.F.F.len_mono_set (Ioo_subset_Ioo hs ht))
  have hArea:(lm D.X) E≤ENNReal.ofReal (B*(R.rot k).wid):=by
    have hLen:=T.F.F.length_area (R.meas k) hL
    simpa using hLen.trans (by simpa using R.area k)
  have hMass:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hArea
  rw[ENNReal.toReal_ofReal (mul_nonneg hB (R.pos k))] at hMass
  have hw:2≤(a k.val).wid:=by linarith [D.rect.nonneg k.val,R.wide k]
  have hr:(R.rot k).wid≤1/2:=by
    have hm:=mul_le_mul_of_nonneg_right hw (R.pos k)
    linarith [hm.trans (R.linked k)]
  exact hMass.trans (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hr hB)

/-- Weight of all original non-neighbour classes, charged to the
true star deficit, corner/second-visit masks and actual linked
one-piece families. The additive term is only the finite local
number of classes times B/2. -/
theorem actual_non_neighbour_weight (hNon:Non⊆J)(hG:G⊆starLeaves D J)
    (hB:0≤B):
    starWeight D Non≤(starWeight D J)-(lm D.X).real G+(lm D.X).real T.corner+(lm D.X).real (twice L G A x)+(Non.card:ℝ)*(B/2):=by
  have hCover:G∩starLeaves D Non⊆T.corner∪(twice L G A x∪⋃k:Non,onePiece a D L G A x J Non T k):=by
    intro ell he
    by_cases hb:ell∈T.corner
    · exact Or.inl hb
    · by_cases ht:ell∈twice L G A x
      · exact Or.inr (Or.inl ht)
      · let k:Non:=⟨ell.1,he.2.1⟩
        exact Or.inr (Or.inr (mem_iUnion.2 ⟨k,he.1,rfl,hb,ht⟩))
  have hM:=Flow.actual_real_mass_cover (μ:=(lm D.X)) hCover
  have hM₂:=Flow.actual_real_mass_cover (μ:=(lm D.X))
    (show twice L G A x∪⋃k:Non,onePiece a D L G A x J Non T k⊆twice L G A x∪⋃k:Non,onePiece a D L G A x J Non T k from subset_rfl)
  have hFin:=actual_finite_outer_mass a D (fun k:Non=>onePiece a D L G A x J Non T k)
  have hSum:∑k:Non,(lm D.X).real (onePiece a D L G A x J Non T k)≤(Non.card:ℝ)*(B/2):=by
    calc
      _≤∑_k:Non,B/2:=Finset.sum_le_sum fun k _=>actual_linked_one_piece_mass a D L G A x J Non T R k hB
      _=_:=by simp[nsmul_eq_mul]
  have hDef:=actual_subset_class_deficit a D J Non hNon (G:=G)
  have he:G∩starLeaves D J=G:=inter_eq_left.mpr hG
  rw[he] at hDef
  simp only [measureReal_def] at hDef hSum hFin ⊢
  linarith

/-- The true linked non-neighbour weight cannot comprise half of
an unspoiled wide inner star once the additive finite costs have
been made small by the record cutoff. -/
theorem actual_wide_neighbour {b:ℕ}(hb:0<b)(hW:0<(starWeight D J))
    (hNon:Non⊆J)(hG:G⊆starLeaves D J)(hJ:J.card≤b*b)
    (hB:0≤B)(hC:0≤C){«λ»:ℝ}(hLambdaArg:0≤«λ»)(hLambdaArg':«λ»≤1/16)
    (hLost:(starWeight D J)-(lm D.X).real G≤«λ»*(starWeight D J))(hCorner:(lm D.X).real T.corner≤«λ»*(starWeight D J))
    (hAdd:(b:ℝ)^2*(B/2)≤(starWeight D J)/4):
    ∃k∈J\Non,(starWeight D J)/(2*(b:ℝ)^2)≤D.X k:=by
  have hDef:=actual_depth_measured_defects L G A x T
    (actual_star_leaves_meas a D J) hG hW.le hC (θ:=1) (by norm_num)
  have hT:(lm D.X).real (twice L G A x)≤2*«λ»*(starWeight D J):=by linarith [hDef.1,hLost,hCorner]
  have hCard:(Non.card:ℝ)≤(b:ℝ)^2:=by
    exact_mod_cast (Finset.card_le_card hNon).trans (by simpa[pow_two] using hJ)
  have hNonW:=actual_non_neighbour_weight a D L G A x J Non T R hNon hG hB
  have hNonW':starWeight D Non≤(starWeight D J)/2:=by
    have hF:=mul_le_mul_of_nonneg_right hCard (by positivity :0≤B/2)
    nlinarith [mul_le_mul_of_nonneg_right hLambdaArg' hW.le]
  have hSum:starWeight D (J\Non)+starWeight D Non=(starWeight D J):=by
    unfold starWeight
    exact Finset.sum_sdiff hNon
  exact actual_choose_wide_neighbour hW D.X (J\Non) ((Finset.card_le_card Finset.sdiff_subset).trans hJ) hb
    (by unfold starWeight at hSum hNonW' ⊢;linarith)

end GeneralMultibrot.ActualALRotationNonNeighbour
