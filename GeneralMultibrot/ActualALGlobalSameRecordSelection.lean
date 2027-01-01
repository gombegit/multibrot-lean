/- Actual same normalized fixed-lag global AL9--10 selection. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualALGlobalOuterRoute
public import GeneralMultibrot.ActualALActualTwoDepthSelection
public import GeneralMultibrot.ActualALFixedLagCornerCut
public import GeneralMultibrot.ActualALAllLabelOuterMetric
public import GeneralMultibrot.ActualALGlobalGoodMassSelection
public import GeneralMultibrot.ActualALActualTimeTestLoss
public import GeneralMultibrot.ActualALGlobalClassCapacity
public import GeneralMultibrot.ActualALLagS5FixedLabelExclusion
public import GeneralMultibrot.ActualALNoncircularConstants
public import GeneralMultibrot.ActualALStarSelectionScalar
public import GeneralMultibrot.ActualALActualTimeDepthTest
public import GeneralMultibrot.ActualALOriginalStarTimeVisit
public import GeneralMultibrot.ActualALGlobalCanonicalStarDictionary
public import GeneralMultibrot.ActualALRelativePartialPhysicalS4Atlas
public import GeneralMultibrot.ActualALActualFirstOtherMetricRoute
public import GeneralMultibrot.ActualALOrientedPrimaryAuxiliaryTests
public import GeneralMultibrot.ActualALFirstOtherStarGap
public import GeneralMultibrot.ActualALGlobalOuterSeparatorMetric
public import GeneralMultibrot.ActualALZeroTimeDistinctPrimary
public import GeneralMultibrot.ActualALOldStarHostCapacity
public import GeneralMultibrot.ActualALInnerFixedStarHost
public import GeneralMultibrot.ActualALRelativePalettePrimary
public import GeneralMultibrot.ActualDLH4PhysicalRingTransports
public import GeneralMultibrot.ActualALModelSeparatorVisit
public import GeneralMultibrot.ActualALFixedRegistryLiteralMetricRoute
public import GeneralMultibrot.ActualALMeasuredH1GapDispatch
public import GeneralMultibrot.ActualALMeasuredOrientedLiteralIdentity
public import GeneralMultibrot.ActualALFixedCanonicalStarRegistry
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex unitInterval MeasureTheory
open scoped ENNReal BigOperators
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.ActualALWideSheetMiddleLines GeneralMultibrot.ActualALWideSheetEndCensus
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.CanonicalActualALClassType GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.ActualALWideSheetAtlas GeneralMultibrot.ActualALPhysicalCornerMass
open GeneralMultibrot.ActualALCoherentEscapeInitialData
open GeneralMultibrot.ActualALLiteralDepthMetricTests
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualALModelSeparatorVisit
open GeneralMultibrot.ActualALModelInverseStarGeometry GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualSeparatorPullback GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualCutCellSetup
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAStarPathClassification
open GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualALInnerFixedStarHost GeneralMultibrot.ActualALSheetMetricAggregate
open GeneralMultibrot.ActualPhaseAStarVisits GeneralMultibrot.ActualPhaseAOrbitCellIncidence
open GeneralMultibrot.ActualOuterCellSeparators GeneralMultibrot.ActualALFirstOtherStarGap
open GeneralMultibrot.ActualALPrimaryAuxiliaryTestAssembly GeneralMultibrot.ActualALStarWeightCapacity
open GeneralMultibrot.ActualALMeasuredStarSelection GeneralMultibrot.ActualALFullMeasuredLiftFlow
open GeneralMultibrot.ActualALIncidentAuxiliaryMetric
open GeneralMultibrot.ActualPhaseAStarDiskSetup GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualALStarSelectionScalar GeneralMultibrot.ActualALNoncircularConstants
open GeneralMultibrot.FoliatedRectangleFlow.Flow
open GeneralMultibrot.ActualALFixedLagCornerCut GeneralMultibrot.ActualALBoundedLagLightBudget
open GeneralMultibrot.CanonicalActualALHorizontalMass GeneralMultibrot.ActualALSelectionLossConstants
open GeneralMultibrot.RepellingLandingMotion (RepellingInfinite)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 4100000
local notation "Ipar" => Ioo (0:ℝ) 1

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (P:RelativePhysicalMarkGeometry A M)(Z:CoarseMarkAtlas A M P)(B:ActualCoarseAtlas A M P Z)
    (U:RelativeFineTimeData A M 1)(C₁:ArbitraryTimeFineMarkAtlas A M P 1 U)
    (hp:3≤towerPeriod 1 T'.relative (i+1))
    {l m:ℕ}{a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h}
    (D:MeasuredCanonicalFamily M.marked.B.S.S a)
    (Mrect:∀k,FullMarkedFlower M.marked.B.S.S (a k))
local notation "p₀" => towerPeriod 1 T'.relative (i+1)
local notation "P₀" => M.marked.B.S.P
local notation "h₀" => M.marked.B.S.h
local notation "B₀" => A.time.A 0
local notation "B_l" => A.time.A l
local notation "K_b" => relativeCoarsePhysical A M
variable [NeZero (towerPeriod 1 T'.relative (i+1))]
variable (Q₂:HorizontalInitialData (A.time.A l) (A.time.A 0) (A.time.incAt 0 l (Nat.zero_le _))
      (relativeCoarsePhysical A M) (fun k=>(a k).e) (fun k=>(a k).f) (X:=D.X) (q:=D.q))
    (R:∀w:Fin (l+1),AllTimePieceReturn A M l w.val)
    (H1:MeasuredActualH1Family A M P Z B U C₁ hp D Q₂.Lift R)
variable (Good:Set (Fin m×ℝ))
    (Leaf:∀ell:Good,CompleteTimeGoodLeaf A M P Z B D Q₂.Lift R ell.val)
    (Wset:Finset (Fin m))
local notation "g" => criticalIter d A.support.a
local notation "Xm" => (GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.X (M.Z i))
local notation "St" => (GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.cell (M.Z i))

variable (GC:GlobalCanonicalStarDictionary A M P Z B U C₁ hp D Q₂ R H1 Wset)

local notation "r₀" => towerPeriod 1 T'.relative i
local notation "reserve" => 18*m*b^2+3*(p₀+1)*b^2
local notation "Gmeasure" => lm D.X


local notation "Jlist" => globalOriginalStarList A M P Z B U C₁ hp D Q₂ R H1 Wset GC
local notation "Wstar" => fun x=>starWeight D (Jlist x)

/-- Finite actual unspoiled INNER star choice. Global OUTER
separator and corner masks have already been paid on the
same original complete Good, not subtracted independently
from each eventual selected star. -/
theorem actual_AL_allocate_inner_star {K δ:ℝ}
    (hK:0<K)(Par:Parameters d b δ)
    (hGood:Good⊆horizontalLeaves a D)
    (hHoriz:∀k:Wset,(a k.val).e≠none∧(a k.val).f≠none)
    (hH:4*wideFraction d*(p₀:ℝ)*K≤(lm D.X).real (horizontalLeaves a D))
    (hLost:(lm D.X).real (horizontalLeaves a D)-(lm D.X).real Good≤2*Par.ε*(p₀:ℝ)*K)
    (Outer:Set (Fin m×ℝ))(hOuter:(lm D.X).real Outer≤2*Par.ε*(p₀:ℝ)*K)
    (hRoute:∀ell∈Good,ell∈Outer∨∃x∈modelInnerCenters A M,ell∈starLeaves D (Jlist x)):
    ∃x∈modelInnerCenters A M,
      K/(16*(d:ℝ))≤Wstar x∧Wstar x-(lm D.X).real (Good∩starLeaves D (Jlist x))≤Par.«λ»*Wstar x:=by
  classical
  let innerCenters:=modelInnerCenters A M
  let n:=innerCenters.card
  let e:Fin n≃innerCenters:=(Fintype.equivFinOfCardEq (by simp[innerCenters,n])).symm
  let J:Fin n→Finset (Fin m):=fun k=>Jlist (e k).val
  have hDis:Pairwise (Disjoint on J):=by
    intro k r hkr
    refine Finset.disjoint_left.2 ?_
    intro j hj hj'
    obtain ⟨u,hu,hu'⟩:=Finset.mem_image.1 hj
    obtain ⟨v,hv,hv'⟩:=Finset.mem_image.1 hj'
    have he:u=v:=Subtype.ext (hu'.trans hv'.symm)
    have hne:(e k).val≠(e r).val:=fun he=>hkr (e.injective (Subtype.ext he))
    exact Finset.disjoint_left.1
      (actual_AL_global_star_class_disjoint A M P Z B U C₁ hp D Q₂ R H1 Wset GC hne) hu (he.symm ▸ hv)
  have hHor:∀i k,k∈J i→innerHorizontal a k:=by
    intro i k hk
    obtain ⟨u,_,rfl⟩:=Finset.mem_image.1 hk
    exact hHoriz u
  have hN:n≤p₀:=actual_AL_model_inner_count A M
  have hCover:Good⊆Outer∪⋃i,starLeaves D (J i):=by
    intro ell he
    rcases hRoute ell he with h|⟨x,hx,hl⟩
    · exact Or.inl h
    · exact Or.inr (mem_iUnion.2 ⟨e.symm ⟨x,hx⟩,by simpa[J] using hl⟩)
  have hA:0<wideFraction d:=by unfold wideFraction;positivity
  have hBudget:(lm D.X).real (horizontalLeaves a D)-(lm D.X).real Good+(lm D.X).real Outer
      ≤Par.«λ»*wideFraction d*(p₀:ℝ)*K/2:=by
    have h:=mul_le_mul_of_nonneg_right Par.εsmall (show 0≤(p₀:ℝ)*K by positivity)
    nlinarith only[hLost,hOuter,h]
  have hLarge:2*wideFraction d*(p₀:ℝ)*K≤(lm D.X).real Good-(lm D.X).real Outer:=by
    have h:=mul_le_mul_of_nonneg_right Par.«λle» (show 0≤wideFraction d*(p₀:ℝ)*K by positivity)
    nlinarith only[hBudget,hH,h,show 0≤wideFraction d*(p₀:ℝ)*K by positivity]
  obtain ⟨i,hi,hDef⟩:=actual_select_unspoiled_star a D J hDis hHor hN (lt_of_lt_of_le (by decide:0<2) M.pPos)
    hGood hCover hK hA Par.«λpos» hLarge hBudget
  refine ⟨(e i).val,(e i).property,?_,hDef⟩
  simpa [J,wideFraction,one_div,mul_comm,mul_left_comm,mul_assoc,div_eq_mul_inv] using hi

/-- Combine the actual outer and inner tests with the TRUE
fixed normalized lag. The absolute degree of the original
plane polynomial is nowhere a cutoff parameter. All corner
bounds follow from m≤14p, p≤b^lag and actual time≤S*p;
the local exponent for the two retained depths is ≤10b.
The only upstream measured deficit here is the true common
escape/light/null loss, which is estimated separately on D. -/
theorem actual_AL_select_same_record_family
    (hc:c∈RepellingInfinite d)(hVb:Bornology.IsBounded V)
    (hR:∀k,D.R k=(Mrect k).M.R)
    (hLo:∀i x,x∈Ioo 0 (D.X i)→∀O∈physicalF (A.time.A 0).D (fun k=>(A.time.A 0).H ''K_b k) (a i).e,
      (D.q i)⁻¹'O∈𝓝[Bx (D.X i)] (x:ℂ))
    (hw:∀k:Wset,5<(Mrect k.val).M.R.W)
    (hWset:∀k:Fin m,5<(Mrect k).M.R.W→(a k).e≠none→(a k).f≠none→k∈Wset)
    (hHoriz:∀k:Wset,(a k.val).e≠none∧(a k.val).f≠none)
    (hHor:∀ell∈Good,horizontal (fun k=>(a k).e) (fun k=>(a k).f) ell.1)
    (hGood:Good⊆Lv D.X)
    (hComplete:∀a':Arc P₀ h₀,2<a'.wid→∃k,a'.Rel M.marked.B.S.S.pos (a k))
    (hNe:∀k l,k≠l→¬(a k).Rel M.marked.B.S.S.pos (a l))
    (hm:m≤14*p₀)
    {K δ:ℝ}(hK:0<K)(hδ:0<δ)(hδ':δ<1/8)(Par:Parameters d b δ)
    (hLag:i+1=Par.lag)(hDepth:l=Par.S*p₀)
    (hLarge:424*(d:ℝ)≤K)
    (hInner:∀j:Fin p₀,K/(d:ℝ)≤1/h₀ (some j))
    (hOuter:1/h₀ none≤K)
    (hScale:∀j:Fin p₀,1/h₀ (some j)≤2*K)
    (hInc:∀e,∑k,incid a k e*D.X k≤1/h₀ e)
    (hErr:∑i,(1/h₀ i-∑k,incid a k i*D.X k)≤53*p₀)
    (hLost:(lm D.X).real (horizontalLeaves a D)-(lm D.X).real Good≤2*Par.ε*(p₀:ℝ)*K)
    (hCorner₀:additiveCorner Par≤Par.ε*K)
    (hCorner₁:additiveCorner Par≤Par.«λ»*wideFraction d*K)
    (hBig:6/δ≤wideFraction d*K/(2*(b:ℝ)^2)):
    ∃x∈modelInnerCenters A M,Nonempty (ActualTwoDepthSelection A M P Z B U C₁ hp D Mrect Q₂ R H1 Good Leaf Wset GC x δ K):=by
  classical
  have hpBound:p₀≤lagPeriodBound Par:=by
    unfold lagPeriodBound
    rw [←hLag]
    exact (actual_bounded_lag_period b T'.relative T'.bound (i+1)).2
  have hLower:2^Par.lag≤p₀:=by rw[←hLag];exact (actual_bounded_lag_period b T'.relative T'.bound (i+1)).1
  have hPower(n:ℕ):n≤2^n:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [pow_succ]
      have hpow : 0 < 2 ^ n := by positivity
      omega
  have hpLarge:8*d≤p₀:=Par.lagBig.trans ((hPower Par.lag).trans hLower)
  have hRes:reserve≤258*b^2*p₀:=actual_pruning_horizon hm (by omega)
  have hS₀:Par.r*p₀+reserve≤l:=by
    rw [hDepth]
    calc
      _≤(Par.r+258*b^2)*p₀:=by rw [Nat.add_mul];omega
      _≤_:=Nat.mul_le_mul_right _ (by have:=Par.horizon;omega)
  have hS₁:10*b*p₀+reserve≤l:=by
    rw [hDepth]
    calc
      _≤(10*b+258*b^2)*p₀:=by rw [Nat.add_mul];omega
      _≤_:=Nat.mul_le_mul_right _ (by have:=Par.horizon;omega)
  have hC(t:ℕ)(ht:t≤Par.S*p₀):6*(Wset.card:ℝ)*(d:ℝ)^t≤additiveCorner Par:=
    actual_AL_fixed_lag_corner_bound hd Par hpBound hm Wset t ht
  have hRatio:14*(b:ℝ)/((Par.r+1:ℕ):ℝ)≤Par.ε:=by
    apply le_trans ?_ Par.outerRatio
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast Par.rpos) (by exact_mod_cast Nat.le_succ Par.r)
  obtain ⟨Outer,hOut,hRoute⟩:=actual_AL_global_outer_route A M P Z B U C₁ hp D Mrect Q₂ R H1 Good Leaf Wset GC
    hc hVb hR hLo hw hWset hHoriz hHor hGood hComplete Par.r hS₀ hm hK Par.εpos.le hRatio
    ((hC _ (Nat.mul_le_mul_right _ (by have:=Par.horizon;omega))).trans hCorner₀) hScale hInc
  have hH:= (actual_horizontal_mass_degree a D hd hK hpLarge hLarge hInner hOuter hInc hErr).2
  have hH':4*wideFraction d*(p₀:ℝ)*K≤(lm D.X).real (horizontalLeaves a D):=by
    have h:4*wideFraction d*(p₀:ℝ)*K=(p₀:ℝ)*K/(4*(d:ℝ)):=by unfold wideFraction;ring
    rwa [h]
  have hGood':Good⊆horizontalLeaves a D:=by
    intro ell he
    refine ⟨?_,hGood he⟩
    unfold horizontal at hHor
    exact ⟨Option.isSome_iff_ne_none.1 (hHor ell he).1,Option.isSome_iff_ne_none.1 (hHor ell he).2⟩
  obtain ⟨x,hx,hW,hDef⟩:=actual_AL_allocate_inner_star A M P Z B U C₁ hp D Q₂ R H1 Good Wset GC
    hK Par hGood' hHoriz hH' hLost Outer hOut hRoute
  have hNewest:x.val∈range (fun k:Fin r₀=>g^[k.val] (M.Z i).y):=by
    obtain ⟨k,_,hk⟩:=Finset.mem_image.1 hx
    exact ⟨k,congrArg Subtype.val hk⟩
  have hCorner(t:ℕ)(ht:t≤10*b*p₀):6*(Wset.card:ℝ)*(d:ℝ)^t≤Par.«λ»*Wstar x:=by
    have ht':t≤Par.S*p₀:=ht.trans (Nat.mul_le_mul_right _ (by have:=Par.horizon;omega))
    have hW':wideFraction d*K≤Wstar x:=by simpa[wideFraction,div_eq_mul_inv,mul_comm] using hW
    exact (hC t ht').trans (hCorner₁.trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hW' Par.«λpos».le))
  have hBig':6/δ≤K/(16*(d:ℝ))/(2*(b:ℝ)^2):=by simpa[wideFraction,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hBig
  exact ⟨x,hx,actual_AL_choose_neighbour_two_depths A M P Z B U C₁ hp D Mrect Q₂ R H1 Good Leaf Wset GC x
    hc hVb hR hLo hw hWset hHoriz hHor hGood hComplete hS₁ hNewest hNe hK hW hScale hInc hδ hδ' Par hDef hCorner hBig'⟩

end GeneralMultibrot.ActualALMeasuredSelection
