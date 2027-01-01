/- Actual primary fine-island labels and first-other routes
for the SAME retained completed leaf and fixed analytic sheet
registry. All primary endpoints at an inner fixed center are
proved by the actual inverse host theorem, not inferred from
coarse labels alone. Auxiliary count charges only local
incident primary islands. Source-only recovery. -/
module
public import GeneralMultibrot.ActualALOriginalStarDepthVisits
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
open GeneralMultibrot.ActualPhaseAStarVisits GeneralMultibrot.ActualPhaseAOrbitCellIncidence
open GeneralMultibrot.ActualOuterCellSeparators GeneralMultibrot.ActualALFirstOtherStarGap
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
    (s:ℕ)
local notation "p₀" => towerPeriod 1 T'.relative (i+1)
local notation "t" => s*p₀
local notation "P₀" => M.marked.B.S.P
local notation "h₀" => M.marked.B.S.h
local notation "B₀" => A.time.A 0
local notation "Bₛ" => A.time.A t
local notation "B_l" => A.time.A l
local notation "K_b" => relativeCoarsePhysical A M
variable [NeZero (towerPeriod 1 T'.relative (i+1))]
variable (ht:(s*(towerPeriod 1 T'.relative (i+1)))≤l)
    (Q₁:HorizontalInitialData (A.time.A (s*(towerPeriod 1 T'.relative (i+1)))) (A.time.A 0) (A.time.incAt 0 (s*(towerPeriod 1 T'.relative (i+1))) (Nat.zero_le _))
      (relativeCoarsePhysical A M) (fun k=>(a k).e) (fun k=>(a k).f) (X:=D.X) (q:=D.q))
    (Q₂:HorizontalInitialData (A.time.A l) (A.time.A 0) (A.time.incAt 0 l (Nat.zero_le _))
      (relativeCoarsePhysical A M) (fun k=>(a k).e) (fun k=>(a k).f) (X:=D.X) (q:=D.q))
    (R:∀w:Fin (l+1),AllTimePieceReturn A M l w.val)
    (H1:MeasuredActualH1Family A M P Z B U C₁ hp D Q₂.Lift R)
    (S:RelativeFineTimeData A M (s*(towerPeriod 1 T'.relative (i+1))))
local notation "Xf" => actualSewnFineDomain A M t S
local notation "Kf" => fun j:Fin S.P.m=>actualSewnFineHole A M t S j

variable (Good:Set (Fin m×ℝ))
    (Leaf:∀ell:Good,CompleteTimeGoodLeaf A M P Z B D Q₂.Lift R ell.val)
    (Wset:Finset (Fin m))(hw:∀k:Wset,5<(Mrect k.val).M.R.W)
    (hW:∀k:Fin m,5<(Mrect k).M.R.W→k∈Wset)
    (Bsheet:WideSheetFamily (X:=(actualSewnFineDomain A M (s*(towerPeriod 1 T'.relative (i+1))) S)) (F:=S.R.G) (e:=d^(s*(towerPeriod 1 T'.relative (i+1)))) a Mrect Wset)

variable (At:DepthClassAtlas A M P Z B U C₁ hp D Mrect (s*(towerPeriod 1 T'.relative (i+1))) ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet)
  (Mid:∀k:Wset,MiddleLines (Mrect k.val))
  (Ends:SheetEndLabels a Mrect Wset Bsheet Mid (fun j:Fin S.P.m=>actualSewnFineHole A M (s*(towerPeriod 1 T'.relative (i+1))) S j) S.P.index)
local notation "Mod" => A.support.J∘(GeneralMultibrot.ActualFilledEndData.FilledEnd.Q Bₛ)
local notation "Corner" => cornerBadOriented (X:=Xf) (F:=S.R.G) a D Mrect Wset Q₁.Lift Good At.Reg0



local notation "g" => criticalIter d A.support.a
local notation "Xm" => (GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.X (M.Z i))
local notation "St" => (GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.cell (M.Z i))
local notation "Disk" => actualStarDisk St H1.C


local notation "Bmodel" => actualFlower (GeneralMultibrot.ActualGRLocalReturnShrink.MarkedReturnData.L (GeneralMultibrot.ActualALBoundedModelCellTower.ControlledStage.P (M.S (i+1))))



variable (Tag:ActualDepthTaggedFamily A M P Z B U C₁ hp D Mrect (s*(towerPeriod 1 T'.relative (i+1))) ht Q₁ Q₂ R H1 S Good Leaf Wset Bsheet At Mid Ends)

structure PrimaryDepthPalette where
  pri:Fin p₀→Fin S.P.m
  index:∀k,S.P.index (pri k)=k
  sub:∀k,relativeCoarsePhysical A M k⊆S.P.D (pri k)

/-- Choose the true periodic component of each named compact
once, from the full actual inverse palette. -/
theorem actual_AL_primary_depth_palette:Nonempty (PrimaryDepthPalette A M s S):=by
  obtain ⟨_,h⟩:=actual_AL_relative_palette_onto_primary A M s S.P
  choose p hp hsub using h
  exact ⟨⟨p,hp,hsub⟩⟩

variable (Pr:PrimaryDepthPalette A M s S)

def primaryIncident (x:↥Xm):Finset (Fin S.P.m):=(centerHosts A M x).image Pr.pri

theorem actual_AL_primary_incident_card (x:↥Xm):
    (primaryIncident A M s S Pr x).card≤b:=
  (Finset.card_image_le).trans (actual_AL_center_hosts_card A M x)

theorem actual_AL_primary_model_sub (k:Fin p₀):
    Bmodel k⊆S.P.L (Pr.pri k):=by
  rw [←M.packet.Cimg k,←S.P.image]
  exact image_mono (Pr.sub k)

theorem actual_AL_primary_name_unique {k:Fin p₀}{l:Fin S.P.m}
    (hl:relativeCoarsePhysical A M k⊆S.P.D l):l=Pr.pri k:=by
  obtain ⟨z,hz⟩:=(M.marked.coarse.nontrivial k).nonempty
  by_contra hn
  exact disjoint_left.1 (S.P.disjoint hn) (hl hz) (Pr.sub k hz)

/-- One actual endpoint of any complete path on the genuine
fixed-star inverse branch is in the uniquely selected primary
fine compact for that host. Both directions use the exact same
component of the physical polynomial preimage. -/
theorem actual_AL_inner_model_endpoint_primary (x:↥Xm)
    (k:Fin p₀)(hx:x.val=g^[k.val] (M.Z i).cell.y)
    (hj:∃j:Fin (H1.C k).m,((H1.C k).b j:ℂ)=x.val)
    (ψ:C(I,ℂ)){l:Fin S.P.m}(h0:ψ 0∈S.P.L l)(hl:S.P.index l=k)
    (hψ:∀r∈Ioo (0:I) 1,ψ r∈connectedComponentIn ((g^[t])⁻¹'Disk x) x.val):
    l=Pr.pri k:=by
  obtain ⟨j,hj⟩:=hj
  have hL(l:Fin S.P.m):S.P.L l=connectedComponentIn ((g^[t])⁻¹'Bmodel (S.P.index l)) (S.P.z l):=by
    rw [←M.packet.Cimg]
    exact (S.P.modelComp l).2
  have hF0:g^[t] (ψ 0)∈Bmodel k:=by
    rw [←hl]
    rw [hL l] at h0
    have hm:=connectedComponentIn_subset _ _ h0
    exact hm
  have hGeo:=actual_state_next_flowers hd (T'.bound (i+1)).1 A.support.ha
    (M.Z (i+1)).per (lagModelHeight_pos A) (M.S i).P.L (M.S (i+1)).P.L
    (M.S i).geom (M.S (i+1)).geom St M.New M.sub
  let z:=g^[k.val] M.New.y
  have hz:z∈Bmodel k:=(hGeo k).2.2.1
  have hzL:z∈S.P.L (Pr.pri k):=actual_AL_primary_model_sub A M s S Pr k hz
  have hSrc:=actual_AL_inner_fixed_star_endpoint hd (T'.bound (i+1)).1 A.support.ha
    (M.Z (i+1)).per (lagModelHeight_pos A) (M.S i).P.L (M.S (i+1)).P.L
    (M.S i).geom (M.S (i+1)).geom St M.New M.sub (M.S i).hybrid H1.C k s x hx j hj hz ψ hF0 hψ
  have hComp:S.P.L (Pr.pri k)=connectedComponentIn ((g^[t])⁻¹'Bmodel k) z:=by
    have he:=hL (Pr.pri k)
    rw [Pr.index k] at he
    exact he.trans (connectedComponentIn_eq (he ▸ hzL))
  rw [←hComp] at hSrc
  by_contra hn
  have hDis:Disjoint (S.P.L l) (S.P.L (Pr.pri k)):=by
    rw [←S.P.image,←S.P.image]
    exact Set.disjoint_image_of_injective A.support.J.injective (S.P.disjoint hn)
  exact disjoint_left.1 hDis h0 hSrc

/-- All actual selected main-tag endpoints are on the periodic
primary incident compact family. The per-occurrence orientation
is accounted for by the actual low/high sheet label. -/
theorem actual_AL_main_tag_primary_endpoints
    (x:↥Xm)(j₀:Fin p₀)(hx:x.val=g^[j₀.val] (M.Z i).cell.y)
    {ell:Fin m×ℝ}(he:ell∈Good\Corner)
    {st:I×I}(hst:st∈actualContactGaps ((At.γ ell)⁻¹'(⋃k,Kf k)))
    (hTag:Tag.reg.tag ell (realGap st)=some x.val):
    (∃l∈primaryIncident A M s S Pr x,At.γ ell st.1∈Kf l)∧
    (∃l∈primaryIncident A M s S Pr x,At.γ ell st.2∈Kf l):=by
  have hS:=Tag.spec ell he st hst
  rw [hTag] at hS
  obtain ⟨k,r,hz,hGain,l₀,l₁,hne,h0,h1,hEnds,ψ,hψ0,hψ1,hψ⟩:=hS
  have hFixAux:∀r:ℕ,(g^[p₀])^[r] x.val=x.val:=by
    intro r
    induction r with
    | zero=>rfl
    | succ r ih=>rw [iterate_succ_apply',ih,((M.Z i).cell.oldFullReturn _ x.property).1]
  have hFix:g^[t] x.val=x.val:=by rw [Nat.mul_comm,iterate_mul,hFixAux]
  let Q:=At.ref k
  have hxQ:Q.x=x:=Subtype.ext (by rw [←hFix,hz];exact ((At.fixed k).geometry r).2.2.2.2.2.symm)
  have hN:∃j:Fin (H1.C Q.near).m,((H1.C Q.near).b j:ℂ)=x.val:=hxQ ▸ Q.host0
  have hF:∃j:Fin (H1.C Q.far).m,((H1.C Q.far).b j:ℂ)=x.val:=hxQ ▸ Q.host1
  have hPh0:S.P.index (Ends.lo (k.val,r))=Q.near:=Option.some.inj
    ((Ends.lowPhase (k.val,r)).symm.trans Q.nearEq)
  have hPh1:S.P.index (Ends.hi (k.val,r))=Q.far:=Option.some.inj
    ((Ends.highPhase (k.val,r)).symm.trans Q.farEq)
  have hHosts(i:Fin S.P.m)(he:i=Ends.lo (k.val,r)∨i=Ends.hi (k.val,r)):
      ∃j:Fin (H1.C (S.P.index i)).m,((H1.C (S.P.index i)).b j:ℂ)=x.val:=by
    rcases he with rfl|rfl
    · rw [hPh0];exact hN
    · rw [hPh1];exact hF
  have hH0:=hHosts l₀ (hEnds.elim (fun he=>Or.inl he.1.symm) (fun he=>Or.inr he.1.symm))
  have hH1:=hHosts l₁ (hEnds.elim (fun he=>Or.inr he.2.symm) (fun he=>Or.inl he.2.symm))
  have hFr(l:Fin S.P.m)(h:∃j:Fin (H1.C (S.P.index l)).m,((H1.C (S.P.index l)).b j:ℂ)=x.val):
      x.val∈frontier (cell d hd A.support.a Xm (lagModelHeight A) ((M.Z i).cell.sample (S.P.index l))):=by
    obtain ⟨j,hj⟩:=h
    exact hj ▸ ((H1.C (S.P.index l)).b j).2.2
  have hx0:=actual_AL_inner_star_all_incident St A.support.ha j₀ (S.P.index l₀) hx ⟨x.property,hFr _ hH0⟩
  have hx1:=actual_AL_inner_star_all_incident St A.support.ha j₀ (S.P.index l₁) hx ⟨x.property,hFr _ hH1⟩
  have hPath:∀r∈Ioo (0:I) 1,ψ r∈connectedComponentIn ((g^[t])⁻¹'Disk x) x.val:=by
    simpa only [Q,hxQ] using hψ
  have hName0:=actual_AL_inner_model_endpoint_primary (A:=A) (M:=M) (P:=P) (Z:=Z) (B:=B) (U:=U) (C₁:=C₁) (hp:=hp) (D:=D) (s:=s) (Q₂:=Q₂) (R:=R) (H1:=H1) (S:=S) (Pr:=Pr) x
    (S.P.index l₀) hx0 hH0 ψ hψ0 rfl hPath
  let ψ':=actualALOrientPath true ψ
  have hStart:ψ' 0∈S.P.L l₁:=by simpa [ψ',actualALOrientPath,actualALOrientTime] using hψ1
  have hPath':∀r∈Ioo (0:I) 1,ψ' r∈connectedComponentIn ((g^[t])⁻¹'Disk x) x.val:=
    fun r hr=>hPath _ (actual_AL_orient_time_interior true hr)
  have hName1:=actual_AL_inner_model_endpoint_primary (A:=A) (M:=M) (P:=P) (Z:=Z) (B:=B) (U:=U) (C₁:=C₁) (hp:=hp) (D:=D) (s:=s) (Q₂:=Q₂) (R:=R) (H1:=H1) (S:=S) (Pr:=Pr) x
    (S.P.index l₁) hx1 hH1 ψ' hStart rfl hPath'
  classical
  refine ⟨⟨l₀,?_,h0⟩,⟨l₁,?_,h1⟩⟩
  · exact Finset.mem_image.2 ⟨S.P.index l₀,Finset.mem_filter.2 ⟨Finset.mem_univ _,hFr _ hH0⟩,hName0.symm⟩
  · exact Finset.mem_image.2 ⟨S.P.index l₁,Finset.mem_filter.2 ⟨Finset.mem_univ _,hFr _ hH1⟩,hName1.symm⟩

end GeneralMultibrot.ActualALMeasuredSelection
