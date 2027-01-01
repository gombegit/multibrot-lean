/- Genuine actual all-time local test provider. At each chosen
finite t, construct the actual earlier lift, actual normalized
relative fine palette, true analytic same-sheet atlas, actual
literal gaps and global fixed center tests, all on the SAME
original deepest marked diagram. Actual whole degree only
appears in the additive corner threshold. Source-only. -/
module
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
    (time:ℕ)
local notation "p₀" => towerPeriod 1 T'.relative (i+1)
local notation "t" => time
local notation "P₀" => M.marked.B.S.P
local notation "h₀" => M.marked.B.S.h
local notation "B₀" => A.time.A 0
local notation "Bₛ" => A.time.A t
local notation "B_l" => A.time.A l
local notation "K_b" => relativeCoarsePhysical A M
variable [NeZero (towerPeriod 1 T'.relative (i+1))]
variable (ht:(time)≤l)
    (Q₂:HorizontalInitialData (A.time.A l) (A.time.A 0) (A.time.incAt 0 l (Nat.zero_le _))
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
variable (x:↥((M.Z i).X))
local notation "J" => globalStarClasses A M P Z B U C₁ hp D Q₂ R H1 Wset GC x
local notation "J₀" => Finset.image (fun k:Wset=>k.val) J
local notation "W" => starWeight D J₀
local notation "Gs" => Set.inter Good (starLeaves D J₀)
local notation "Initial" => HorizontalInitialData Bₛ B₀ (A.time.incAt 0 t (Nat.zero_le _)) K_b
  (fun k=>CanonicalIdeal.Arc.e (a k)) (fun k=>CanonicalIdeal.Arc.f (a k)) (X:=D.X) (q:=D.q)

/-- Actual test packet preserves the literal earlier source path,
the selected exact atlas, tags, physical names and all measured
tests for the SAME original label set. -/
structure ActualTimeTestPacket (u:ℕ) where
  initial:Initial
  S:RelativeFineTimeData A M t
  Bsheet:WideSheetFamily (X:=actualSewnFineDomain A M t S) (F:=S.R.G) (e:=d^t) a Mrect Wset
  Mid:∀k:Wset,MiddleLines (Mrect k.val)
  Ends:SheetEndLabels a Mrect Wset Bsheet Mid (fun j=>actualSewnFineHole A M t S j) S.P.index
  At:DepthClassAtlas A M P Z B U C₁ hp D Mrect t ht initial Q₂ R H1 S Good Leaf Wset Bsheet
  Tag:ActualDepthTaggedFamily A M P Z B U C₁ hp D Mrect t ht initial Q₂ R H1 S Good Leaf Wset Bsheet At Mid Ends
  Test:DepthTest initial.Lift Gs (restrictedTimeRegistry A M P Z B U C₁ hp D Mrect t ht initial Q₂ R H1 S Good Leaf
    Wset Bsheet At Mid Ends Tag GC x) x.val W (32*(d:ℝ)*(b:ℝ)*(d:ℝ)^u)
  cornerEq:Test.corner=cornerBadOriented (X:=actualSewnFineDomain A M t S) (F:=S.R.G) a D Mrect Wset initial.Lift Good At.Reg0
  cornerMass:(lm D.X).real Test.corner≤6*(Wset.card:ℝ)*(d:ℝ)^t

/-- Exact finite subtype fiber count of the actual sewn proper
return, including w outside its target domain. -/
theorem actual_AL_time_return_fiber_bound (S:RelativeFineTimeData A M t)(w:ℂ):
    ((fun z:actualSewnFineDomain A M t S=>S.R.G z)⁻¹'{w}).encard≤d^t:=by
  by_cases hw:w∈physicalDomain (A.time.A 0).D (fun k=>(A.time.A 0).H ''K_b k)
  · obtain ⟨hFin,hCard⟩:=S.fibers w hw
    have he:((↑):actualSewnFineDomain A M t S→ℂ) '' ((fun z:actualSewnFineDomain A M t S=>S.R.G z)⁻¹'{w})=
        {z:ℂ|z∈actualSewnFineDomain A M t S∧S.R.G z=w}:=by
      ext v;constructor
      · rintro ⟨z,hz,rfl⟩;exact ⟨z.property,hz⟩
      · rintro ⟨hv,hG⟩;exact ⟨⟨v,hv⟩,hG,rfl⟩
    rw [←Subtype.val_injective.encard_image,he]
    exact Set.encard_le_coe_iff_finite_ncard_le.mpr ⟨hFin,hCard.le⟩
  · have he:((fun z:actualSewnFineDomain A M t S=>S.R.G z)⁻¹'{w})=∅:=by
      ext v
      simp only [mem_preimage,mem_singleton_iff,mem_empty_iff_false,iff_false]
      intro e
      exact hw (e ▸ S.f v.property)
    rw [he,encard_empty]
    exact zero_le

/-- Construct the entire local test at any true selected t
with local degree cap d^u. All inputs besides the actual
common H1 invariant and physical marked diagrams are
explicit bounded-relative-time and numeric width inequalities. -/
theorem actual_AL_actual_time_test_provider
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
    (hEarly:t+(18*m*b^2+3*(p₀+1)*b^2)≤l)
    (jx:Fin p₀)(hx:x.val=g^[jx.val] (M.Z i).cell.y)(hFix:g^[t] x.val=x.val)
    (u:ℕ)(hTime:t≤u*p₀)
    {K:ℝ}(hK:0<K)(hW:K/(16*(d:ℝ))≤W)
    (hScale:∀j:Fin p₀,1/h₀ (some j)≤2*K)
    (hInc:∀e,∑k,incid a k e*D.X k≤1/h₀ e):
    Nonempty (ActualTimeTestPacket A M P Z B U C₁ hp D Mrect t ht Q₂ R H1 Good Leaf Wset GC x u):=by
  classical
  let Inc:=A.time.incAt 0 t (Nat.zero_le _)
  have hInit:Nonempty Initial:=by
    apply actual_horizontal_initial_data Bₛ B₀ Inc K_b M.marked.coarseSub (fun k=>(a k).e) (fun k=>(a k).f) D.rect.hol
    intro i k hk x hx O hO
    exact hLo i x hx O (by rw [hk];exact hO)
  obtain ⟨Q₁⟩:=hInit
  obtain ⟨S⟩:=actual_AL_relative_lag_fine_time A M t
  obtain ⟨Lt⟩:=actual_AL_lag_embedded_disk A hVb t
  obtain ⟨Bsheet,Mid,Ends,Ecount⟩:=actual_AL_relative_partial_physical_S4_atlas A M P u t S a D Mrect hR Wset hw hHoriz hTime hc
  obtain ⟨At⟩:=actual_AL_depth_class_atlas A M P Z B U C₁ hp D Mrect t ht Q₁ Q₂ R H1 S
    Good Leaf Wset hw hWset Bsheet Lt hEarly hComplete hHor
  obtain ⟨Tag⟩:=actual_AL_concrete_depth_tags A M P Z B U C₁ hp D Mrect t ht Q₁ Q₂ R H1 S
    Good Leaf Wset hw hWset Bsheet At Mid Ends
  obtain ⟨Pr⟩:=actual_AL_primary_time_palette A M t S
  obtain ⟨Flow⟩:=actual_original_flow Q₁.Lift (A.time.A t).Dopen D.rect.inj D.rect.disj
  have hEarly0:18*m*b^2+3*(p₀+1)*b^2≤l:=by omega
  obtain ⟨Test,hEq⟩:=actual_AL_actual_time_depth_test A M P Z B U C₁ hp D Mrect t ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet
    At Mid Ends Tag Pr GC x jx hx hFix Lt hR hw hEarly0 u hTime Ecount Flow hK hW hScale hInc
  let X:=actualSewnFineDomain A M t S
  have hXo:IsOpen X:=(A.time.A t).Dopen.sdiff ((isCompact_iUnion fun j=>(S.P.compact j).image (A.time.A t).H.continuous).isClosed)
  have hCorner:=actual_oriented_corner_bad_mass (X:=X) (F:=S.R.G) a D Mrect Wset Q₁.Lift Good At.Reg0
    hGood hw hXo (Inc.diff.mono sdiff_subset) (fun _ hz=>Inc.regular _ hz.1)
    (S.R.diff.mono sdiff_subset) S.reg (e:=d^t) (by positivity:0<d^t)
    (actual_AL_time_return_fiber_bound A M t S)
  have hMass:(lm D.X).real Test.corner≤6*(Wset.card:ℝ)*(d:ℝ)^t:=by
    rw [hEq]
    have hL:=ENNReal.toReal_mono (by finiteness) hCorner
    simp [ENNReal.toReal_mul,ENNReal.toReal_pow,mul_assoc] at hL
    exact hL.trans_eq (by ring)
  exact ⟨⟨Q₁,S,Bsheet,Mid,Ends,At,Tag,Test,hEq,hMass⟩⟩

end GeneralMultibrot.ActualALMeasuredSelection
