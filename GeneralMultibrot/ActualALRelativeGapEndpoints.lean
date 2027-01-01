/- Recovery reconstruction: every exact completed raw physical
gap projects to the true strictly positive marked target contours,
including the outer contour. This is derived from actual regular
closure and literal source/target inverse geometry. -/
module
public import GeneralMultibrot.ActualALRelativeLowerEnvironment
public import GeneralMultibrot.ActualALPositiveTrimGapTails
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
open GeneralMultibrot.ActualALRelativeLowerEnvironment GeneralMultibrot.ActualALProperTrimCover
open GeneralMultibrot.ActualALProperThinComponents GeneralMultibrot.ActualALSewnPhysicalDiskLabels
open GeneralMultibrot.ActualALSewnPhysicalDiskFamily GeneralMultibrot.ActualALPositiveTrimGapTails
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.ActualPrimitiveProjectedNontrivial GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph (trimmed)
namespace GeneralMultibrot.ActualALRelativeGapEndpoints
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
local notation "a"=>cuts A M s U B w₀ L Ar arc Z
local notation "Xₜ"=>sourceThin A M s U B w₀ L Ar arc Z
local notation "Vₜ"=>sourceOuter A M s U B w₀ L Ar arc Z
local notation "Kₜ"=>sourceHoles A M s U B w₀ L Ar arc Z

/-- Every point of the completed physical gap is in the true regular
source: only its two endpoints were absent from the open thin
surface, and these are contained in its actual regular closure. -/
theorem actual_completed_gap_regular(γ:C(unitInterval,ℂ))
    (hγ:∀t:unitInterval,t≠0→t≠1→γ t∈Xₜ):
    ∀t:unitInterval,γ t∈source U.R:=by
  have hMap:MapsTo γ (Ioo (0:unitInterval) 1) Xₜ:=fun t ht=>hγ t ht.1.ne' ht.2.ne
  intro t
  have ht:t∈closure (Ioo (0:unitInterval) 1):=by rw[closure_Ioo zero_ne_one];exact ⟨t.property.1,t.property.2⟩
  exact Z.trim.regularClosure (hMap.closure γ.continuous ht)

def mark (j:Fin U.P.m):Fin p₀:=U.P.index j

theorem actual_gap_projected_positive_mark(γ:C(unitInterval,ℂ))
    (hγ:∀t:unitInterval,t≠0→t≠1→γ t∈Xₜ)
    (t:unitInterval)(j:Option (Fin U.P.m))(hj:γ t∈endBoundary Vₜ Kₜ j):
    AtPositiveEnd (P:=(M.marked.B.S).P) a (U.R.G (γ t)) (j.map (mark A M s U)):=by
  have hReg:=actual_completed_gap_regular A M s U B w₀ L Ar arc Z γ hγ
  let η:unitInterval→ℂ:=U.R.G∘γ
  have hη:Continuous η:=U.R.diff.continuousOn.comp_continuous γ.continuous (fun t=>(hReg t).1)
  have hMap:MapsTo η (Ioo (0:unitInterval) 1) (thinTarget B.D w₀ (Z.thin.thin.M) Z.trim.V):=by
    intro q hq
    have hx:=hγ q hq.1.ne' hq.2.ne
    have he:=actual_source_thin_exact A M s U B w₀ L Ar arc Z
    have hT:η q∈trimmed ((M.marked.B.S).S) L a:=(he.le hx).2
    exact Z.trim.thinTrimEq.le hT
  have ht:t∈closure (Ioo (0:unitInterval) 1):=by rw[closure_Ioo zero_ne_one];exact ⟨t.property.1,t.property.2⟩
  have hOut:η t∈closure Z.trim.V:=closure_mono diff_subset (hMap.closure hη ht)
  cases j with
  | none=>
    have hn:η t∉Z.trim.V:=fun h=>hj ⟨(hReg t).1,h⟩
    have hFr:η t∈frontier Z.trim.V:=by rw[frontier,Z.trim.jordan.isOpen.interior_eq];exact ⟨hOut,hn⟩
    rw[Z.trim.boundary] at hFr
    obtain ⟨r,hr,he⟩:=hFr
    exact ⟨(r:ℂ)+(Z.trim.r₀:ℂ)*Complex.I,by simp[cuts,fullCut],he⟩
  | some k=>
    let I₀:=Z.thin.F k
    let i:=ov B.D w₀ (Z.thin.thin.M) I₀
    have hI:phase i=U.P.index k:=by dsimp[i,I₀];rw[Z.thin.phaseLabel];exact (ZMod.finEquiv p₀).symm_apply_apply _
    change γ t∈closedDisk B.D w₀ (Z.thin.thin.M) I₀ at hj
    have hM:γ t∈region (A.time.A (s*p₀)).D (closure ((Z.thin.thin.M).V i)) U.R.G:=by
      have hU:γ t∈⋃I:{I:Disk B.D w₀ (Z.thin.thin.M)//ov B.D w₀ (Z.thin.thin.M) I=i},closedDisk B.D w₀ (Z.thin.thin.M) I.val:=
        mem_iUnion.2 ⟨⟨I₀,rfl⟩,hj⟩
      exact (actual_whole_closed_inverse B.D w₀ (Z.thin.thin.M) hd Z.thin.thin.hJ Z.thin.thin.hJV Z.thin.thin.hReg i).symm ▸ hU
    have hAvoid:MapsTo η (Ioo (0:unitInterval) 1) ((Z.thin.thin.M).V i)ᶜ:=by
      intro q hq hBad
      exact (hMap hq).2 (mem_iUnion.2 ⟨i,subset_closure hBad⟩)
    have hNot:η t∉(Z.thin.thin.M).V i:=by
      have hz:=hAvoid.closure hη ht
      rwa[(Z.thin.thin.hJ i).isOpen.isClosed_compl.closure_eq] at hz
    have hFr:η t∈frontier ((Z.thin.thin.M).V i):=by rw[frontier,(Z.thin.thin.hJ i).isOpen.interior_eq];exact ⟨hM.2,hNot⟩
    rw[Z.thin.thin.hFr i] at hFr
    obtain ⟨r,hr,he⟩:=hFr
    have hCut:a (some (U.P.index k))=Z.thin.thin.r i:=by
      rw[←hI];simp[cuts,fullCut,phase]
    exact ⟨(r:ℂ)+(Z.thin.thin.r i:ℂ)*Complex.I,by simp[mark,hCut],by simp only [Option.map_some,mark,←hI];exact he⟩

theorem actual_retained_gap_projection_nontrivial {g:ℝ→ℂ}{u v:ℝ}{j:Fin U.P.m}{k:Option (Fin U.P.m)}
    (S₀:RawGap (U:=Vₜ) (K:=Kₜ) g u v (some j) k):
    ¬PTriv (lowerQ A M s U B w₀ L Ar arc Z∘gapPath S₀.γ S₀.inner):=by
  intro h
  exact S₀.nontriv (covering_reflects_ptriv (actual_lower_q_cover A M s U B w₀ L Ar arc Z).1 S₀.proper.continuous h)
end GeneralMultibrot.ActualALRelativeGapEndpoints
