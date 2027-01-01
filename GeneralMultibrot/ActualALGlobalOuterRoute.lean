/- Actual global AL9.2 outer routes and finite newest-star image. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualALAllLabelOuterMetric
public import GeneralMultibrot.ActualALGlobalGoodMassSelection
public import GeneralMultibrot.ActualALFixedLagCornerCut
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
open GeneralMultibrot.ActualShortestPortraitSector (orbitPoint_mod_period)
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

/-- Actual newest centers, as a finite IMAGE of the actual
periodic points, rather than a count of abstract markers. -/
theorem actual_AL_newest_model_center_mem (k:Fin r₀):
    g^[k.val] (M.Z i).y∈Xm:=by
  rcases Nat.eq_zero_or_pos i with h|h
  · subst i
    have hk:k.val=0:=by have:=k.isLt;change k.val<1 at this;omega
    rw [M.X0,hk,iterate_zero,Function.id_def]
    exact mem_singleton _
  · obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero h.ne'
    rw [M.Xstep]
    exact Or.inr ⟨k,rfl⟩

def modelInnerCenter (k:Fin r₀):↥Xm:=⟨g^[k.val] (M.Z i).y,actual_AL_newest_model_center_mem A M k⟩
def modelInnerCenters:Finset ↥Xm:=Finset.univ.image (modelInnerCenter A M)

theorem actual_AL_model_inner_count:(modelInnerCenters A M).card≤p₀:=by
  have h: (modelInnerCenters A M).card≤r₀:=by
    unfold modelInnerCenters
    exact Finset.card_image_le.trans (by simp)
  apply h.trans
  change r₀≤r₀*T'.relative i
  simpa using Nat.mul_le_mul_left r₀ (show 1≤T'.relative i from (by have:2≤T'.relative i:=(T'.bound i).1;omega))

theorem actual_AL_newest_cell_orbit_in_inner (k:Fin p₀)(x:↥Xm)
    (hx:x.val=g^[k.val] (M.Z i).cell.y):x∈modelInnerCenters A M:=by
  obtain ⟨u,hu⟩:=actual_AL_cell_divider_new_orbit A M i
  let v:Fin r₀:=⟨(k.val+u.val)%r₀,Nat.mod_lt _ (M.Z i).per.1⟩
  have hEq:g^[k.val+u.val] (M.Z i).y=x.val:=by
    change (criticalIter d A.support.a)^[u.val] (M.Z i).y=(M.Z i).cell.y at hu
    rw [iterate_add_apply,hu,←hx]
  have hV:g^[v.val] (M.Z i).y=x.val:=by
    change orbitPoint d A.support.a (M.Z i).y ((k.val+u.val)%r₀)=x.val
    rw [←orbitPoint_mod_period (M.Z i).per.periodic]
    exact hEq
  exact Finset.mem_image.2 ⟨v,Finset.mem_univ _,Subtype.ext hV⟩

def globalOriginalStarList (x:↥Xm):Finset (Fin m):=
  (globalStarClasses A M P Z B U C₁ hp D Q₂ R H1 Wset GC x).image Subtype.val

include Leaf in
/-- Independent actual outer atlas at the genuine s*p test,
before selecting any inner main star. The SAME original
canonical D, full lifted labels, and global class dictionary
are used. The outer-corner labels are counted once in this
outer mask and not erased from the original Good. -/
theorem actual_AL_global_outer_route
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
    (s:ℕ)(hEarly:s*p₀+reserve≤l)
    (hm:m≤14*p₀){K ε:ℝ}(hK:0<K)(hε:0≤ε)
    (hRatio:14*(b:ℝ)/((s+1:ℕ):ℝ)≤ε)
    (hCorner:6*(Wset.card:ℝ)*(d:ℝ)^(s*p₀)≤ε*K)
    (hScale:∀j:Fin p₀,1/h₀ (some j)≤2*K)
    (hInc:∀e,∑k,incid a k e*D.X k≤1/h₀ e):
    ∃Outer:Set (Fin m×ℝ),
      (lm D.X).real Outer≤2*ε*(p₀:ℝ)*K∧
      ∀ell∈Good,ell∈Outer∨∃x∈modelInnerCenters A M,
        ell∈starLeaves D (globalOriginalStarList A M P Z B U C₁ hp D Q₂ R H1 Wset GC x):=by
  classical
  let t:=s*p₀
  have ht:t≤l:=by dsimp[t];omega
  have hl:reserve≤l:=by omega
  let Inc:=A.time.incAt 0 t (Nat.zero_le _)
  obtain ⟨Q₁⟩:Nonempty (HorizontalInitialData (A.time.A t) B₀ Inc K_b
      (fun k=>(a k).e) (fun k=>(a k).f) (X:=D.X) (q:=D.q)):=by
    apply actual_horizontal_initial_data (A.time.A t) B₀ Inc K_b M.marked.coarseSub (fun k=>(a k).e) (fun k=>(a k).f) D.rect.hol
    intro i k hk x hx O hO
    exact hLo i x hx O (by rw [hk];exact hO)
  obtain ⟨S⟩:=actual_AL_relative_lag_fine_time A M t
  obtain ⟨Lt⟩:=actual_AL_lag_embedded_disk A hVb t
  obtain ⟨Bsheet,Mid,Ends,Ecount⟩:=actual_AL_relative_partial_physical_S4_atlas A M P s t S a D Mrect hR Wset hw hHoriz le_rfl hc
  obtain ⟨At⟩:=actual_AL_depth_class_atlas A M P Z B U C₁ hp D Mrect t ht Q₁ Q₂ R H1 S
    Good Leaf Wset hw hWset Bsheet Lt hEarly hComplete hHor
  obtain ⟨Tag⟩:=actual_AL_concrete_depth_tags A M P Z B U C₁ hp D Mrect t ht Q₁ Q₂ R H1 S
    Good Leaf Wset hw hWset Bsheet At Mid Ends
  obtain ⟨F0⟩:=actual_AL_original_class_star_family A M P Z B U C₁ hp D Mrect Q₂ R H1 Good Leaf hR hl hHor
  obtain ⟨F⟩:=actual_AL_outer_center_family A M P Z B U C₁ hp D s Q₂ R H1 Good F0
  obtain ⟨Flow₀⟩:=actual_original_flow Q₁.Lift (A.time.A t).Dopen D.rect.inj D.rect.disj
  let X:=actualSewnFineDomain A M t S
  let Corner:=cornerBadOriented (X:=X) (F:=S.R.G) a D Mrect Wset Q₁.Lift Good At.Reg0
  let O:={ell:Fin m×ℝ|ell∈Good\Corner∧∃k:F0.Active,k.val=ell.1∧IsOuter A M P Z B U C₁ hp D Q₂ R H1 Good F0 k}
  let Outer:=O∪Corner
  have hO:=actual_AL_outer_fixed_family_mass A M P Z B U C₁ hp D Mrect s ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At Mid Ends Tag F0 F
    Lt hR hw hl Flow₀ hm hK hScale hInc
  have hXo:IsOpen X:=(A.time.A t).Dopen.sdiff ((isCompact_iUnion fun j=>(S.P.compact j).image (A.time.A t).H.continuous).isClosed)
  have hCM:=actual_oriented_corner_bad_mass (X:=X) (F:=S.R.G) a D Mrect Wset Q₁.Lift Good At.Reg0
    hGood hw hXo (Inc.diff.mono sdiff_subset) (fun _ hz=>Inc.regular _ hz.1)
    (S.R.diff.mono sdiff_subset) S.reg (e:=d^t) (by positivity:0<d^t)
    (actual_AL_time_return_fiber_bound A M t S)
  have hCM':(lm D.X).real Corner≤6*(Wset.card:ℝ)*(d:ℝ)^t:=by
    have h:=ENNReal.toReal_mono (by finiteness) hCM
    simp [ENNReal.toReal_mul,ENNReal.toReal_pow,mul_assoc] at h
    exact h.trans_eq (by ring)
  have hO':(lm D.X).real O≤ε*(p₀:ℝ)*K:=by
    calc
      _≤(14*(b:ℝ))*((p₀:ℝ)*K)/((s+1:ℕ):ℝ):=hO
      _=(14*(b:ℝ)/((s+1:ℕ):ℝ))*((p₀:ℝ)*K):=by ring
      _≤ε*((p₀:ℝ)*K):=mul_le_mul_of_nonneg_right hRatio (by positivity)
      _=_:=by ring
  have hC':(lm D.X).real Corner≤ε*(p₀:ℝ)*K:=by
    have hp':1≤(p₀:ℝ):=by exact_mod_cast (show 1≤p₀ by omega)
    have h:=mul_le_mul_of_nonneg_right hp' (mul_nonneg hε hK.le)
    nlinarith only[hCM'.trans hCorner,h]
  have hMass:(lm D.X).real Outer≤2*ε*(p₀:ℝ)*K:=by
    have h:=Flow.actual_real_mass_cover (μ:=Gmeasure) (A:=Outer) (B:=O) (C:=Corner) (by dsimp[Outer];exact subset_rfl)
    exact (h.trans (add_le_add hO' hC')).trans_eq (by ring)
  refine ⟨Outer,hMass,?_⟩
  intro ell he
  by_cases hC:ell∈Corner
  · exact Or.inl (Or.inr hC)
  let k:F0.Active:=⟨ell.1,F0.active ell he⟩
  by_cases ho:IsOuter A M P Z B U C₁ hp D Q₂ R H1 Good F0 k
  · exact Or.inl (Or.inl ⟨⟨he,hC⟩,k,rfl,ho⟩)
  have hInner:(F0.ref k).x∈modelInnerCenters A M:=
    actual_AL_newest_cell_orbit_in_inner A M (F0.ref k).near (F0.ref k).x (of_not_not ho)
  obtain ⟨j,hj,src,hsrc,hEqv,Ref,hStar,he₀,hf₀⟩:=
    actual_AL_global_original_class_membership A M P Z B U C₁ hp D Mrect Q₂ R H1 Good Leaf Wset GC
      hR hWset hComplete hl he (hHor ell he)
  let Cref:CanonicalStarReference A M P U Z C₁ H1.L₀ H1.L₁ H1.J H1.C a ell.1:=hj ▸ (GC.ref j).ref
  let Qref:OriginalWholeStar A M P Z B U C₁ hp D Q₂ R H1 ell.1:=
    ⟨Cref.near,Cref.far,Cref.nearEq,Cref.farEq,Cref.distinct,Cref.x,Cref.host0,Cref.host1,
      Cref.ξm,Cref.model0,Cref.model1,Cref.star⟩
  have hX:Qref.x=(F0.ref k).x:=actual_AL_original_whole_star_unique A M P Z B U C₁ hp D Q₂ R H1 Qref (F0.ref k)
  have hCast {q r:Fin m} (e:q=r) (X:CanonicalStarReference A M P U Z C₁ H1.L₀ H1.L₁ H1.J H1.C a q) :
      X.x=(show CanonicalStarReference A M P U Z C₁ H1.L₀ H1.L₁ H1.J H1.C a r from e ▸ X).x:=by
    subst r
    rfl
  have hCref:(GC.ref j).ref.x=Qref.x:=hCast hj (GC.ref j).ref
  have hJ:j.val∈globalStarClasses A M P Z B U C₁ hp D Q₂ R H1 Wset GC (F0.ref k).x:=
    Finset.mem_filter.2 ⟨j.property,j,rfl,hCref.trans hX⟩
  exact Or.inr ⟨(F0.ref k).x,hInner,Finset.mem_image.2 ⟨j.val,hJ,hj⟩,hGood he⟩

end GeneralMultibrot.ActualALMeasuredSelection
