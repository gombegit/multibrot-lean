/- One fixed actual analytic metric sheet for each old
canonical class and each ACTUAL model inverse center.
No assumed global projection injectivity. The finite host
capacity and exact source metric labels are retained.
Source-only; pending kernel check. -/
module
public import GeneralMultibrot.ActualALConcreteDepthModelRoutes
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
open scoped ENNReal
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
    (Q₁:HorizontalInitialData (A.time.A (time)) (A.time.A 0) (A.time.incAt 0 (time) (Nat.zero_le _))
      (relativeCoarsePhysical A M) (fun k=>(a k).e) (fun k=>(a k).f) (X:=D.X) (q:=D.q))
    (Q₂:HorizontalInitialData (A.time.A l) (A.time.A 0) (A.time.incAt 0 l (Nat.zero_le _))
      (relativeCoarsePhysical A M) (fun k=>(a k).e) (fun k=>(a k).f) (X:=D.X) (q:=D.q))
    (R:∀w:Fin (l+1),AllTimePieceReturn A M l w.val)
    (H1:MeasuredActualH1Family A M P Z B U C₁ hp D Q₂.Lift R)
    (S:RelativeFineTimeData A M (time))
local notation "Xf" => actualSewnFineDomain A M t S
local notation "Kf" => fun j:Fin S.P.m=>actualSewnFineHole A M t S j

variable (Good:Set (Fin m×ℝ))
    (Leaf:∀ell:Good,CompleteTimeGoodLeaf A M P Z B D Q₂.Lift R ell.val)
    (Wset:Finset (Fin m))(hw:∀k:Wset,5<(Mrect k.val).M.R.W)
    (hW:∀k:Fin m,5<(Mrect k).M.R.W→k∈Wset)
    (Bsheet:WideSheetFamily (X:=(actualSewnFineDomain A M (time) S)) (F:=S.R.G) (e:=d^(time)) a Mrect Wset)

variable (At:DepthClassAtlas A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet)
  (Mid:∀k:Wset,MiddleLines (Mrect k.val))
  (Ends:SheetEndLabels a Mrect Wset Bsheet Mid (fun j:Fin S.P.m=>actualSewnFineHole A M (time) S j) S.P.index)
local notation "Mod" => A.support.J∘(GeneralMultibrot.ActualFilledEndData.FilledEnd.Q Bₛ)
local notation "Corner" => cornerBadOriented (X:=Xf) (F:=S.R.G) a D Mrect Wset Q₁.Lift Good At.Reg0



local notation "g" => criticalIter d A.support.a
local notation "Xm" => (GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.X (M.Z i))
local notation "St" => (GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.cell (M.Z i))
local notation "Disk" => actualStarDisk St H1.C

/-- Projection is injective on the whole relevant returned
star preimage in the actual embedded source disk. This is
precisely the checked local bijection, not global Q injectivity. -/
theorem actual_AL_fixed_class_center_injective (Lt:LagEmbeddedDisk A t)(k:At.Used):
    Injective (fun l:Fin (d^t)=>Mod ((At.fixed k).z l)):=by
  let Ref:=At.ref k
  let F:=At.fixed k
  let Δ:=Disk Ref.x
  let Ω:=H1.J.D₀.emb '' (A.support.J.symm '' Δ)
  obtain ⟨hx,hΔ⟩:=actual_AL_lag_H1_model_star_in_disk A M H1.C Ref.x
  obtain ⟨_,_,_,_,_,hΩY,_,_,_,_⟩:=
    actual_AL_lag_H1_physical_star_chart A M P U Z C₁ H1.L₀ H1.L₁ H1.J H1.C Ref.x Ref.ξm Ref.ξs Ref.star Ref.embed
  have hXeq:=actual_AL_selected_fine_domain_eq A M t S
  have hZ(l:Fin (d^t)):F.z l∈Xf∩S.R.G⁻¹'Ω:=by
    exact connectedComponentIn_subset _ _ ((F.geometry l).2.2.1 ▸ (F.geometry l).1)
  intro l r he
  obtain ⟨_,_,hBij,_,_⟩:=actual_AL_lag_H1_inverse_star_component A M P U Z C₁ H1.L₀ H1.L₁ H1.J t Lt S.R
    hΔ hΩY (hXeq ▸ (hZ l).1) hx (F.geometry l).2.1
  have hz:F.z l=F.z r:=hBij.injOn
    ⟨hXeq ▸ (hZ l).1,(hZ l).2⟩ ⟨hXeq ▸ (hZ r).1,(hZ r).2⟩ he
  obtain ⟨j,hj,hu⟩:=F.complete (F.z l) (hZ l)
  exact (hu l (F.geometry l).1).trans (hu r (hz.symm ▸ (F.geometry r).1)).symm

/-- Actual selected sheets at a specified normalized inverse
center. All tags use exactly this list, even if different
classes have different target stars. -/
def centerSheets (z:ℂ):Finset (Wset×Fin (d^t)):=by
  classical
  exact Finset.univ.filter (fun u=>∃k:At.Used,k.val=u.1∧Mod ((At.fixed k).z u.2)=z)

def centerClasses (x:↥Xm):Finset Wset:=by
  classical
  exact Wset.attach.filter (fun u=>∃k:At.Used,k.val=u∧(At.ref k).x=x)

def centerHosts (x:↥Xm):Finset (Fin p₀):=by
  classical
  exact Finset.univ.filter (fun j=>x.val∈frontier (cell d hd A.support.a Xm (lagModelHeight A) ((M.Z i).cell.sample j)))

theorem actual_AL_center_hosts_card (x:↥Xm): (centerHosts A M x).card≤b:=by
  have hE: (↑(centerHosts A M x):Set (Fin p₀))=
     {j:Fin p₀|x.val∈frontier (cell d hd A.support.a Xm (lagModelHeight A) ((M.Z i).cell.sample j))}:=by
    ext j
    simp [centerHosts]
  rw [←Set.ncard_coe_finset,hE]
  change Nat.card {j:Fin p₀|x.val∈frontier (cell d hd A.support.a Xm (lagModelHeight A) ((M.Z i).cell.sample j))}≤b
  exact actual_AL_old_star_incident_capacity A M x

/-- At most one actual physical sheet of each fixed canonical
class at each actual inverse center. -/
theorem actual_AL_center_sheet_one (Lt:LagEmbeddedDisk A t)(z:ℂ)(k:Fin m):
    ((centerSheets A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At z).filter
      (fun u=>u.1.val=k)).card≤1:=by
  classical
  apply Finset.card_le_one.2
  intro u hu v hv
  obtain ⟨ku,hku,hzu⟩:=(Finset.mem_filter.1 (Finset.mem_filter.1 hu).1).2
  obtain ⟨kv,hkv,hzv⟩:=(Finset.mem_filter.1 (Finset.mem_filter.1 hv).1).2
  have hUV:u.1=v.1:=Subtype.ext ((Finset.mem_filter.1 hu).2.trans (Finset.mem_filter.1 hv).2.symm)
  have hK:ku=kv:=Subtype.ext (hku.trans (hUV.trans hkv.symm))
  subst kv
  have hEq:u.2=v.2:=actual_AL_fixed_class_center_injective A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At Lt ku
    (hzu.trans hzv.symm)
  exact Prod.ext hUV hEq

theorem actual_AL_center_sheet_class {z:ℂ}{u:Wset×Fin (d^t)}
    (hu:u∈centerSheets A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At z):
    ∃k:At.Used,k.val=u.1∧g^[t] z=(At.ref k).x.val:=by
  obtain ⟨k,hk,hz⟩:=(Finset.mem_filter.1 hu).2
  exact ⟨k,hk,by rw [←hz];exact ((At.fixed k).geometry u.2).2.2.2.2.2⟩

theorem actual_AL_center_class_hosts (x:↥Xm)
    {k:Wset}(hk:k∈centerClasses A M P Z B U C₁ hp D Mrect time ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At x):
    ∃j∈centerHosts A M x,∃l∈centerHosts A M x,(a k.val).e=some j∧(a k.val).f=some l:=by
  obtain ⟨k',he,hx⟩:=(Finset.mem_filter.1 hk).2
  classical
  let Ref:=At.ref k'
  obtain ⟨j,hj⟩:=Ref.host0
  obtain ⟨l,hl⟩:=Ref.host1
  have hN:Ref.near∈centerHosts A M x:=Finset.mem_filter.2 ⟨Finset.mem_univ _,by rw [←show Ref.x=x from hx,←hj]; exact ((H1.C Ref.near).b j).2.2⟩
  have hF:Ref.far∈centerHosts A M x:=Finset.mem_filter.2 ⟨Finset.mem_univ _,by rw [←show Ref.x=x from hx,←hl]; exact ((H1.C Ref.far).b l).2.2⟩
  exact ⟨Ref.near,hN,Ref.far,hF,he ▸ Ref.nearEq,he ▸ Ref.farEq⟩

end GeneralMultibrot.ActualALMeasuredSelection
