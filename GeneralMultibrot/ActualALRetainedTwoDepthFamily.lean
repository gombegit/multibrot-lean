/- Actual same-label AL9--10 two-depth loss. Does not assume
measurability of the good family, the selected star paths or the
corner masks. All lengths and masks refer to literal gaps of
one original label in two true nested inclusion lifts. Recovered
source: fresh kernel validation pending. -/
module
public import GeneralMultibrot.ActualALRotationNonNeighbour
public import GeneralMultibrot.ActualALSelectionLossConstants
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical ENNReal BigOperators
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualALMeasuredStarSelection GeneralMultibrot.ActualALLiteralDepthMetricTests
open GeneralMultibrot.FoliatedRectangleFlow.Flow
namespace GeneralMultibrot.ActualALRetainedTwoDepthFamily
set_option autoImplicit false
set_option maxHeartbeats 2700000

variable {p m:ℕ}{Y:Set ℂ}{N:Option (Fin p)→Filter ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable {H:Sys Y N P h}(a:Fin m→Arc P h)(D:MeasuredCanonicalFamily H a)

variable {U₀ U₁:Set ℂ}{ι₀ ι₁:ℂ→ℂ}
variable (L₀:∀k,MarkedInitialLift (D.X k) (D.q k) ι₀ U₀)
variable (L₁:∀k,MarkedInitialLift (D.X k) (D.q k) ι₁ U₁)
variable {Star:Type}(G:Set (Fin m×ℝ))
variable (A₀:LiteralGaps (Star:=Star) L₀ G)(A₁:LiteralGaps (Star:=Star) L₁ G)(x:Star)
variable (J:Finset (Fin m))
variable {C:ℝ}(T₀:DepthTest L₀ G A₀ x (starWeight D J) C)(T₁:DepthTest L₁ G A₁ x (starWeight D J) C)

def depthBad₀:Set (Fin m×ℝ):=T₀.corner∪twice L₀ G A₀ x∪excursion L₀ G A₀ x
def depthBad₁:Set (Fin m×ℝ):=T₁.corner∪twice L₁ G A₁ x∪excursion L₁ G A₁ x
def retained (k:Fin m):Set (Fin m×ℝ):=(G∩starLeaves D {k})\
    (depthBad₀ a D L₀ G A₀ x J T₀∪depthBad₁ a D L₁ G A₁ x J T₁)

/-- Loss from a single physical depth test, including its actual
corner family. A positive θ on the auxiliary density avoids
paying the full multiplicative sheet count. -/
theorem actual_depth_bad_budget {U:Set ℂ}{ι:ℂ→ℂ}
    (L:∀k,MarkedInitialLift (D.X k) (D.q k) ι U)
    (A:LiteralGaps (Star:=Star) L G)
    (T:DepthTest L G A x (starWeight D J) C)
    (hG:G⊆starLeaves D J)(hW:0≤(starWeight D J))(hC:0≤C){θ «λ»:ℝ}
    (hθ:0<θ)(hθ':θ≤1)(hLambdaArg:0≤«λ»)
    (hLost:(starWeight D J)-(lm D.X).real G≤«λ»*(starWeight D J))(hCorner:(lm D.X).real T.corner≤«λ»*(starWeight D J)):
    (lm D.X).real (T.corner∪twice L G A x∪excursion L G A x)≤
      (3*«λ»+2*«λ»/θ+θ*C/2)*(starWeight D J):=by
  obtain ⟨hT,hE⟩:=actual_depth_measured_defects L G A x T
    (actual_star_leaves_meas a D J) hG hW hC hθ
  have hT':(lm D.X).real (twice L G A x)≤2*«λ»*(starWeight D J):=by linarith
  have hCorner':(1+2*θ)*(lm D.X).real T.corner≤3*«λ»*(starWeight D J):=by
    calc
      _≤(1+2*θ)*(«λ»*(starWeight D J)):=mul_le_mul_of_nonneg_left hCorner (by positivity)
      _≤3*(«λ»*(starWeight D J)):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _=3*«λ»*(starWeight D J):=by ring
  have hE':(lm D.X).real (excursion L G A x)≤(2*«λ»/θ+θ*C/2)*(starWeight D J):=by
    apply (le_of_mul_le_mul_left ?_ (show 0<2*θ by positivity))
    calc
      _≤4*«λ»*(starWeight D J)+θ^2*C*(starWeight D J):=by linarith[hE,hCorner']
      _=2*θ*((2*«λ»/θ+θ*C/2)*(starWeight D J)):=by field_simp [hθ.ne'];ring
  have hU:=actual_real_mass_cover (μ:=(lm D.X)) (A:=T.corner∪twice L G A x)
    (B:=T.corner) (C:=twice L G A x) subset_rfl
  have hU':(lm D.X).real (T.corner∪twice L G A x∪excursion L G A x)≤
    (lm D.X).real (T.corner∪twice L G A x)+(lm D.X).real (excursion L G A x):=
    actual_real_mass_cover (μ:=(lm D.X)) subset_rfl
  simp only[measureReal_def] at hU' hCorner hT' hE' ⊢
  nlinarith only[hU,hU',hCorner,hT',hE']

/-- Both depths select the same original rectangle and original
vertical labels. Exclusion of the exact literal masks supplies
the unique actual main-star gap at each depth, not merely an
inequality for a different family. -/
theorem actual_retained_two_depths {b:ℕ}(hb:0<b)
    {k:Fin m}(hk:k∈J)(hG:G⊆starLeaves D J)(hW:0<(starWeight D J))(hC:0≤C)
    (hR:(starWeight D J)/(2*(b:ℝ)^2)≤D.X k){δ θ «λ»:ℝ}
    (hθ:0<θ)(hθ':θ≤1)(hLambdaArg:0≤«λ»)(hδ:0<δ)
    (hLoss:2*(b:ℝ)^2*(7*«λ»+4*«λ»/θ+θ*C)≤δ)
    (hLost:(starWeight D J)-(lm D.X).real G≤«λ»*(starWeight D J))
    (hCorner₀:(lm D.X).real T₀.corner≤«λ»*(starWeight D J))(hCorner₁:(lm D.X).real T₁.corner≤«λ»*(starWeight D J)):
    let R:=retained a D L₀ L₁ G A₀ A₁ x J T₀ T₁ k
    (1-δ)*D.X k≤(lm D.X).real R ∧ R⊆G∩starLeaves D {k} ∧
      ∀ell∈R,
      (∃g∈A₀.gaps ell,A₀.tag ell g=some x∧
        ∀r∈A₀.gaps ell,r≠g→A₀.tag ell r=none)∧
      (∃g∈A₁.gaps ell,A₁.tag ell g=some x∧
        ∀r∈A₁.gaps ell,r≠g→A₁.tag ell r=none):=by
  dsimp
  let B₀:=depthBad₀ a D L₀ G A₀ x J T₀
  let B₁:=depthBad₁ a D L₁ G A₁ x J T₁
  let R:=retained a D L₀ L₁ G A₀ A₁ x J T₀ T₁ k
  have hb₀:(lm D.X).real B₀≤(3*«λ»+2*«λ»/θ+θ*C/2)*(starWeight D J):=
    actual_depth_bad_budget a D G x J L₀ A₀ T₀ hG hW.le hC hθ hθ' hLambdaArg hLost hCorner₀
  have hb₁:(lm D.X).real B₁≤(3*«λ»+2*«λ»/θ+θ*C/2)*(starWeight D J):=
    actual_depth_bad_budget a D G x J L₁ A₁ T₁ hG hW.le hC hθ hθ' hLambdaArg hLost hCorner₁
  have hB:(lm D.X).real (B₀∪B₁)≤(lm D.X).real B₀+(lm D.X).real B₁:=actual_real_mass_cover (μ:=(lm D.X)) subset_rfl
  have hCover:G∩starLeaves D {k}⊆R∪(B₀∪B₁):=by
    intro ell he
    by_cases hh:ell∈B₀∪B₁
    · exact Or.inr hh
    · exact Or.inl ⟨he,hh⟩
  have hM:=actual_real_mass_cover (μ:=(lm D.X)) hCover
  have hK:=actual_one_class_deficit a D J k hk (G:=G)
  rw[inter_eq_left.mpr hG] at hK
  have hReal:0<2*(b:ℝ)^2:=by positivity
  have hWr:(starWeight D J)≤(2*(b:ℝ)^2)*D.X k:=by
    simpa[mul_comm] using (div_le_iff₀ hReal).1 hR
  have hPos:0≤7*«λ»+4*«λ»/θ+θ*C:=by positivity
  have hQ:(7*«λ»+4*«λ»/θ+θ*C)*(starWeight D J)≤δ*D.X k:=by
    calc
      _≤(7*«λ»+4*«λ»/θ+θ*C)*(2*(b:ℝ)^2*D.X k):=
        mul_le_mul_of_nonneg_left hWr hPos
      _=(2*(b:ℝ)^2*(7*«λ»+4*«λ»/θ+θ*C))*D.X k:=by ring
      _≤δ*D.X k:=mul_le_mul_of_nonneg_right hLoss (D.rect.nonneg k)
  have hBig:(1-δ)*D.X k≤(lm D.X).real R:=by
    simp only[measureReal_def] at hB hM hK hb₀ hb₁ hLost ⊢
    simp only [div_eq_mul_inv] at hb₀ hb₁ hQ
    nlinarith only[hB,hM,hK,hb₀,hb₁,hLost,hQ]
  refine ⟨hBig,fun _ he=>he.1,?_⟩
  intro ell he
  have h0:ell∉B₀:=fun hh=>he.2 (Or.inl hh)
  have h1:ell∉B₁:=fun hh=>he.2 (Or.inr hh)
  have h0B:ell∉T₀.corner:=fun hh=>h0 (Or.inl (Or.inl hh))
  have h0T:ell∉twice L₀ G A₀ x:=fun hh=>h0 (Or.inl (Or.inr hh))
  have h0E:ell∉excursion L₀ G A₀ x:=fun hh=>h0 (Or.inr hh)
  have h1B:ell∉T₁.corner:=fun hh=>h1 (Or.inl (Or.inl hh))
  have h1T:ell∉twice L₁ G A₁ x:=fun hh=>h1 (Or.inl (Or.inr hh))
  have h1E:ell∉excursion L₁ G A₁ x:=fun hh=>h1 (Or.inr hh)
  exact ⟨actual_unique_essential_gap L₀ G A₀ x T₀ ell he.1.1 h0B h0T h0E,
    actual_unique_essential_gap L₁ G A₁ x T₁ ell he.1.1 h1B h1T h1E⟩

end GeneralMultibrot.ActualALRetainedTwoDepthFamily
