/- AL9.1 global mean on the literal original D. Actual
complete-label escaping mask, time-light mask and genuine
null endpoint/cusp exclusions feed one same G. Actual outer
star masks are estimated by their true repeated-visit metrics
on this same original flow. Source-only recovery. -/
module
public import GeneralMultibrot.ActualALOuterVisitMetricBudget
public import GeneralMultibrot.ActualALCoherentEscapeGoodMass
public import GeneralMultibrot.ActualALMeasuredStarSelection
public import GeneralMultibrot.ActualALSelectionLossConstants
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical ENNReal BigOperators
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.FoliatedRectangleFlow.Flow GeneralMultibrot.CanonicalActualALHorizontalMass
open GeneralMultibrot.ActualALMeasuredStarSelection GeneralMultibrot.ActualALLiteralDepthMetricTests
open GeneralMultibrot.ActualALFullMeasuredLiftFlow GeneralMultibrot.ActualALOuterVisitMetricBudget
namespace GeneralMultibrot.ActualALGlobalGoodMassSelection
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {p m:ℕ}{Y:Set ℂ}{N:Option (Fin p)→Filter ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable {H:Sys Y N P h}(a:Fin m→Arc P h)(D:MeasuredCanonicalFamily H a)

local notation "Λ"=>Fin m×ℝ

/-- The genuine original horizontal transverse measure is at
most pK if all actual inner peripheral widths are at most 2K. -/
theorem actual_horizontal_total_upper {K:ℝ}
    (hScale:∀i:Fin p,1/h (some i)≤2*K)
    (hInc:∀i,∑k,incid a k i*D.X k≤1/h i):
    (lm D.X).real (horizontalLeaves a D)≤(p:ℝ)*K:=by
  classical
  let J:=Finset.univ.filter (innerHorizontal a)
  have hS:starLeaves D J=horizontalLeaves a D:=by ext ell;simp[starLeaves,horizontalLeaves,J]
  have hEq:(2:ℝ)*starWeight D J=∑i:Fin p,∑k∈J,incid a k (some i)*D.X k:=by
    unfold starWeight
    rw[Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw[←Finset.sum_mul]
    have hH:innerHorizontal a k:=(Finset.mem_filter.1 hk).2
    rw[actual_inner_incidence_split a k,if_pos hH]
    have hn:¬innerVertical a k:=by
      rcases hH with ⟨he,hf⟩
      rintro (⟨he',_⟩|⟨_,hf'⟩)
      · exact he he'
      · exact hf hf'
    rw[if_neg hn];ring
  have hI:∀i:Fin p,∑k∈J,incid a k (some i)*D.X k≤2*K:=fun i=>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _=>
      mul_nonneg (incid_nonneg _ _ _) (D.rect.nonneg k))).trans ((hInc _).trans (hScale i))
  have hTotal:(∑i:Fin p,∑k∈J,incid a k (some i)*D.X k)≤2*(p:ℝ)*K:=by
    calc
      _≤∑_i:Fin p,2*K:=Finset.sum_le_sum fun i _=>hI i
      _=2*(p:ℝ)*K:=by simp;ring
  rw[←hS,actual_star_leaves_mass a D J]
  linarith

variable {U:Set ℂ}{ι:ℂ→ℂ}
variable (L:∀k,MarkedInitialLift (D.X k) (D.q k) ι U)
variable {Star:Type}(G:Set (Fin m×ℝ))(A:LiteralGaps (Star:=Star) L G)(F:ActualOriginalFlow L)

include F in
/-- Actual finite outer star masks and their total measured
weight. All repeated visits use the same original leaf and
their actual distinct height intervals. The number r of
physical separator stars is chosen before lag. -/
theorem actual_total_outer_star_mass {n r:ℕ}(hr:0<r)
    (J:Fin n→Finset (Fin m))(hDis:Pairwise (Disjoint on J))
    (hHoriz:∀i k,k∈J i→innerHorizontal a k)
    (O:Fin n→Set Λ)(hO:∀i,O i⊆G)
    {K C ε:ℝ}(hK:0<K)(hC:0≤C)(hε:0≤ε)(hRatio:C/(r:ℝ)≤ε)
    (hScale:∀i:Fin p,1/h (some i)≤2*K)
    (hInc:∀i,∑k,incid a k i*D.X k≤1/h i)
    (ρ:Fin n→ℂ→ℝ≥0∞)(hρ:∀i,Measurable (ρ i))
    (hArea:∀i,∫⁻z,(ρ i z)^2 ∂volume.restrict U≤ENNReal.ofReal ((r:ℝ)*C*starWeight D (J i)))
    (hVisit:∀i,∀ell∈O i,∃g:Fin r→ℝ×ℝ,Injective g∧
      (∀i,g i∈A.gaps ell)∧∀l,gapUnit L (ρ i) ell (g l)):
    (lm D.X).real (⋃i,O i)≤ε*(p:ℝ)*K:=by
  have hMass:∀i,(lm D.X).real (O i)≤ε*starWeight D (J i):=by
    intro i
    have hW:0≤starWeight D (J i):=Finset.sum_nonneg fun k _=>D.rect.nonneg k
    have h:=actual_outer_star_mass_of_visits L G A F hr hW hC (hρ i) (hO i) (hArea i) (hVisit i)
    calc
      _≤(C/(r:ℝ))*starWeight D (J i):=by rw[div_mul_eq_mul_div];exact h
      _≤ε*starWeight D (J i):=mul_le_mul_of_nonneg_right hRatio hW
  have hJ:∑i,starWeight D (J i)≤(p:ℝ)*K:=
    (actual_star_total_weight a D J hDis hHoriz).trans (actual_horizontal_total_upper a D hScale hInc)
  calc
    _≤∑i,(lm D.X).real (O i):=actual_finite_outer_mass a D O
    _≤∑i,ε*starWeight D (J i):=Finset.sum_le_sum fun i _=>hMass i
    _=ε*(∑i,starWeight D (J i)):=by rw[Finset.mul_sum]
    _≤ε*((p:ℝ)*K):=mul_le_mul_of_nonneg_left hJ hε
    _=ε*(p:ℝ)*K:=by ring

/-- Once the actual same-label escape, time-light, cusp and
outer visit masks are paid for, the unspoiled inner-star choice
is purely finite measure allocation. No measure equality for
nonmeasurable G is used. All lost sets are actual subsets of
the original labeled rectangle family; no independent leaf
measure is introduced. -/
theorem actual_select_good_inner_star {n:ℕ}(J:Fin n→Finset (Fin m))
    (hDis:Pairwise (Disjoint on J))(hHoriz:∀i k,k∈J i→innerHorizontal a k)
    (hn:n≤p)(hp:0<p)
    (Escape Light Null Outer:Set Λ)
    (hRoute:(horizontalLeaves a D\(Escape∪Light∪Null))⊆Outer∪⋃i,starLeaves D (J i))
    {K a₀ «λ» ε:ℝ}(hK:0<K)(ha:0<a₀)(hLambdaArg:0<«λ»)(hLambdaArg1:«λ»≤1/16)
    (hε:0≤ε)(hEps:8*ε≤«λ»*a₀)
    (hH:4*a₀*(p:ℝ)*K≤(lm D.X).real (horizontalLeaves a D))
    (hEsc:(lm D.X).real Escape≤ε*(p:ℝ)*K)
    (hLight:(lm D.X).real Light≤ε*(p:ℝ)*K)
    (hNull:(lm D.X).real Null=0)
    (hOut:(lm D.X).real Outer≤ε*(p:ℝ)*K):
    let G₀:=horizontalLeaves a D\(Escape∪Light∪Null)
    ∃i:Fin n,a₀*K≤starWeight D (J i)∧
      starWeight D (J i)-(lm D.X).real (G₀∩starLeaves D (J i))≤«λ»*starWeight D (J i):=by
  dsimp only
  let G₀:=horizontalLeaves a D\(Escape∪Light∪Null)
  have hCover:horizontalLeaves a D⊆G₀∪(Escape∪Light∪Null):=by
    intro ell he
    by_cases hh:ell∈Escape∪Light∪Null
    · exact Or.inr hh
    · exact Or.inl ⟨he,hh⟩
  have h0:(lm D.X).real (horizontalLeaves a D)≤(lm D.X).real G₀+(lm D.X).real (Escape∪Light∪Null):=actual_real_mass_cover (μ:=(lm D.X)) hCover
  have h1:(lm D.X).real (Escape∪Light)≤(lm D.X).real Escape+(lm D.X).real Light:=actual_real_mass_cover (μ:=(lm D.X)) subset_rfl
  have h2:(lm D.X).real (Escape∪Light∪Null)≤(lm D.X).real (Escape∪Light)+(lm D.X).real Null:=actual_real_mass_cover (μ:=(lm D.X)) subset_rfl
  have h3:(lm D.X).real (horizontalLeaves a D)-(lm D.X).real G₀+(lm D.X).real Outer≤3*ε*(p:ℝ)*K:=by linarith
  have h4:3*ε*(p:ℝ)*K≤«λ»*a₀*(p:ℝ)*K/2:=by
    have h':3*ε≤«λ»*a₀/2:=by linarith
    nlinarith[mul_le_mul_of_nonneg_right h' (by positivity :0≤(p:ℝ)*K)]
  have hLoss:=h3.trans h4
  have hLarge:2*a₀*(p:ℝ)*K≤(lm D.X).real G₀-(lm D.X).real Outer:=by
    have hh:=mul_le_mul_of_nonneg_right hLambdaArg1 (show 0≤a₀*(p:ℝ)*K by positivity)
    nlinarith only[hH,hLoss,hh,show 0≤a₀*(p:ℝ)*K by positivity]
  exact actual_select_unspoiled_star a D J hDis hHoriz hn hp
    (G:=G₀) (outer:=Outer) (fun _ he=>he.1) hRoute hK ha hLambdaArg hLarge hLoss

end GeneralMultibrot.ActualALGlobalGoodMassSelection
