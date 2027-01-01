/- Recovery reconstruction: the literal lower proper projection
from the exact chosen thin physical source to the original marked
target. Same full positive cut and same radial inverse, with actual
whole regular source/target restrictions and no separate chart. -/
module
public import GeneralMultibrot.ActualALRelativeCoreMetrics
public import GeneralMultibrot.ActualALSewnUpperSourceProjection
public import GeneralMultibrot.ActualALProperTrimCover
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRArbitraryPrefixGeometry
open GeneralMultibrot.ActualGRArbitraryBaseTower GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnRelativePaletteGeometry GeneralMultibrot.ActualALSewnRelativeThin
open GeneralMultibrot.ActualALRelativeAllTestTrim GeneralMultibrot.ActualALSewnRelativeTrim
open GeneralMultibrot.ActualALRelativeCoreMetrics GeneralMultibrot.ActualALFullTargetTrimRadial
open GeneralMultibrot.ActualALSewnUpperSourceProjection GeneralMultibrot.ActualALProperTrimCover
open GeneralMultibrot.ActualALProperThinComponents GeneralMultibrot.ActualALSewnPhysicalDiskLabels
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph GeneralMultibrot.PrimitiveQuantitative
namespace GeneralMultibrot.ActualALRelativeLowerEnvironment
set_option autoImplicit false
set_option maxHeartbeats 4100000
variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
variable {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
variable {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N level:ℕ}(A:PhysicalLagContext G V A₀ N)
variable {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A level T')
variable (s:ℕ)(U:RelativeFineTimeData A M (s*(towerPeriod 1 T'.relative (level+1))))
variable [NeZero (towerPeriod 1 T'.relative (level+1))]
variable (B:PaletteGeometry A M s U)(w₀:target U.R)
variable (L:LowSystem (M.marked.B.S).S)
variable {w Wout:ℝ}(Ar:Arcs (towerPeriod 1 T'.relative (level+1)) 1 w Wout 53)
variable (arc:Ar.Arc→Arc (M.marked.B.S).P (M.marked.B.S).h)
variable (Z:AllTestTrim A M s U B w₀ L Ar arc)
local notation "p₀"=>towerPeriod 1 T'.relative (level+1)

def cuts:Option (Fin p₀)→ℝ:=fullCut
  (fun j=>Z.thin.thin.r (ZMod.finEquiv p₀ j)) Z.trim.r₀
def sourceOuter:Set ℂ:=region (A.time.A (s*p₀)).D Z.trim.V U.R.G
def sourceHoles(j:Fin U.P.m):Set ℂ:=closedDisk B.D w₀ (Z.thin.thin.M) (Z.thin.F j)
def sourceThin:Set ℂ:=physicalDomain (sourceOuter A M s U B w₀ L Ar arc Z)
  (sourceHoles A M s U B w₀ L Ar arc Z)
local notation "a"=>cuts A M s U B w₀ L Ar arc Z
local notation "Xₜ"=>sourceThin A M s U B w₀ L Ar arc Z

theorem actual_source_thin_exact:
    Xₜ=(A.time.A (s*p₀)).D∩U.R.G⁻¹'(trimmed ((M.marked.B.S).S) L a):=by
  unfold sourceThin sourceOuter sourceHoles cuts
  rw[Z.trim.bundle.exactSource,Z.trim.thinTrimEq]
  exact actual_trim_source_exact B.D w₀ (Z.thin.thin.M) hd Z.thin.thin.hJ Z.thin.thin.hJV Z.thin.thin.hReg
theorem actual_source_thin_regular:Xₜ⊆source U.R:=
  subset_closure.trans Z.trim.regularClosure
theorem actual_target_thin_regular:trimmed ((M.marked.B.S).S) L a⊆target U.R:=by
  unfold cuts
  rw[Z.trim.thinTrimEq]
  intro z hz
  refine ⟨Z.trim.outerSub (subset_closure hz.1),?_⟩
  intro hP
  obtain ⟨j,hj⟩:=mem_iUnion.1 (B.punctureSub hP)
  let i:=ZMod.finEquiv p₀ j
  have hi:phase i=j:=(ZMod.finEquiv p₀).symm_apply_apply j
  have hV:(targetPalette A M) j⊆(Z.thin.thin.M).V i:=by rw[Z.thin.thin.hV,hi];exact subset_union_left
  exact hz.2 (mem_iUnion.2 ⟨i,subset_closure (hV hj)⟩)
theorem actual_source_thin_iff(z:source U.R):
    z.val∈Xₜ↔U.R.G z.val∈trimmed ((M.marked.B.S).S) L a:=by
  rw[actual_source_thin_exact A M s U B w₀ L Ar arc Z]
  exact ⟨fun h=>h.2,fun h=>⟨z.property.1,h⟩⟩

def physicalTrimMap:Xₜ→trimmed ((M.marked.B.S).S) L a:=
  (Homeomorph.setCongr Z.trim.thinTrimEq.symm)∘Z.trim.bundle.maps.restrict∘
    (Homeomorph.setCongr Z.trim.bundle.exactSource)
theorem actual_physical_trim_map(z:Xₜ):(physicalTrimMap A M s U B w₀ L Ar arc Z z:ℂ)=U.R.G z.val:=rfl
theorem actual_physical_trim_map_cover:
    IsCoveringMap (physicalTrimMap A M s U B w₀ L Ar arc Z)∧
      IsProperMap (physicalTrimMap A M s U B w₀ L Ar arc Z):=
  ⟨(Z.trim.bundle.cover.comp_homeomorph (Homeomorph.setCongr Z.trim.bundle.exactSource)).homeomorph_comp
      (Homeomorph.setCongr Z.trim.thinTrimEq.symm),
   (Homeomorph.setCongr Z.trim.thinTrimEq.symm).isProperMap.comp
    (Z.trim.bundle.proper.comp (Homeomorph.setCongr Z.trim.bundle.exactSource).isProperMap)⟩

def lowerQ:Xₜ→(physicalDomain (A.time.A 0).D (targetPalette A M)):=sourceQ ((M.marked.B.S).S) L a Z.trim.radial Z.trim.originalTrimEq (physicalTrimMap A M s U B w₀ L Ar arc Z)
theorem actual_lower_q_cover:IsCoveringMap (lowerQ A M s U B w₀ L Ar arc Z)∧IsProperMap (lowerQ A M s U B w₀ L Ar arc Z):=
  actual_sourceQ_cover ((M.marked.B.S).S) L a Z.trim.radial Z.trim.originalTrimEq (physicalTrimMap A M s U B w₀ L Ar arc Z)
    (actual_physical_trim_map_cover A M s U B w₀ L Ar arc Z).1
    (actual_physical_trim_map_cover A M s U B w₀ L Ar arc Z).2

def sourceInclude:Xₜ→source U.R:=fun x=>⟨x.val,actual_source_thin_regular A M s U B w₀ L Ar arc Z x.property⟩
def targetPush:(physicalDomain (A.time.A 0).D (targetPalette A M))→target U.R:=fun y=>
  ⟨(Z.trim.radial ((Homeomorph.setCongr Z.trim.originalTrimEq).symm y):ℂ),
    actual_target_thin_regular A M s U B w₀ L Ar arc Z (Z.trim.radial _).property⟩
theorem actual_source_include_cont:Continuous (sourceInclude A M s U B w₀ L Ar arc Z):=continuous_subtypeVal.subtype_mk _
theorem actual_source_include_inj:Injective (sourceInclude A M s U B w₀ L Ar arc Z):=
  fun x y he=>Subtype.ext (congrArg (fun z:source U.R=>z.val) he)
theorem actual_lower_projection_commute(x:Xₜ):
    proj U.R (sourceInclude A M s U B w₀ L Ar arc Z x)=targetPush A M s U B w₀ L Ar arc Z (lowerQ A M s U B w₀ L Ar arc Z x):=by
  apply Subtype.ext
  change U.R.G x.val=(Z.trim.radial ((Homeomorph.setCongr Z.trim.originalTrimEq).symm
    ((Homeomorph.setCongr Z.trim.originalTrimEq) (Z.trim.radial.symm
      (physicalTrimMap A M s U B w₀ L Ar arc Z x)))):ℂ)
  rw[Homeomorph.symm_apply_apply]
  exact (congrArg Subtype.val (Z.trim.radial.apply_symm_apply (physicalTrimMap A M s U B w₀ L Ar arc Z x))).symm
end GeneralMultibrot.ActualALRelativeLowerEnvironment
