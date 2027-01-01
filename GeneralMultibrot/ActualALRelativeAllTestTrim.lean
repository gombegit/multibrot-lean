/- Recovered all-test trim draft, not reverified. -/
module
public import GeneralMultibrot.ActualALSewnRelativeTrim
public import GeneralMultibrot.ActualALSewnRelativeTrimDedup
public import GeneralMultibrot.ActualALEscapeAllEndTests
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric MeasureTheory
open scoped Classical ENNReal BigOperators
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRArbitraryPrefixGeometry
open GeneralMultibrot.ActualGRArbitraryBaseTower GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnRelativePaletteGeometry
open GeneralMultibrot.ActualALSewnRelativeThin GeneralMultibrot.ActualALSewnRelativeTrim
open GeneralMultibrot.ActualALEscapeAllEndTests GeneralMultibrot.ActualALFullTargetTrimRadial
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.ActualPrimitiveThinSystem
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.CanonicalPeriodicGapArea
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualALSewnRelativeTrimDedup
namespace GeneralMultibrot.ActualALRelativeAllTestTrim
set_option autoImplicit false
set_option maxHeartbeats 3600000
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

structure AllTestTrim where
  test:∀j:Tag Ar,Test Ar arc j
  δ:ℝ
  δpos:0<δ
  δlow:∀i,δ<(M.marked.B.S).h i/2∧δ≤L.k i
  δtest:∀j,δ≤(test j).ε*K (h:=(M.marked.B.S).h) Ar j
  far:∀j (i:j.2.val),∀z∈S ((M.marked.B.S).h (arc i.val).e),z.re∈Icc ((test j).l i) ((test j).r i)→
    (M.marked.B.S).h (arc i.val).e-δ<z.im→(arc i.val).T z∈S (L.k (arc i.val).f)
  small:LowSystem (M.marked.B.S).S
  smallδ:∀i,small.k i<δ
  smallHalf:∀i,small.k i≤L.k i/2
  avoid:∀i j z v,z∈S ((M.marked.B.S).h i)→v∈S (small.k j)→(M.marked.B.S).P i z=(M.marked.B.S).P j v→z.im<δ∨(M.marked.B.S).h i-δ<z.im
  cutUpper:ℝ
  cutUpperPos:0<cutUpper
  thin:RelativeThin A M s U B w₀ (fun j=>min (min (L.k (some j)/2) (small.k (some j))) cutUpper) δ
  trim:RelativeTrim A M s U B w₀ thin L (min (small.k none) cutUpper)
  fullPositive:∀e,0<fullCut (fun j=>thin.thin.r (ZMod.finEquiv (towerPeriod 1 T'.relative (level+1)) j)) trim.r₀ e
  fullHalf:∀e,fullCut (fun j=>thin.thin.r (ZMod.finEquiv (towerPeriod 1 T'.relative (level+1)) j)) trim.r₀ e<L.k e/2
  fullSmall:∀e,fullCut (fun j=>thin.thin.r (ZMod.finEquiv (towerPeriod 1 T'.relative (level+1)) j)) trim.r₀ e<small.k e
  fullUpper:∀e,fullCut (fun j=>thin.thin.r (ZMod.finEquiv (towerPeriod 1 T'.relative (level+1)) j)) trim.r₀ e<cutUpper
  contourC1:∀i u,ContDiffAt ℝ 1 (trim.bundle.Γ i) u
  contourRev:∀j x,trim.bundle.Γ j x∈(A.time.A (s*(towerPeriod 1 T'.relative (level+1)))).D∧∃I,
    trim.bundle.Γ j x∈trim.bundle.arch.isle I∧trim.bundle.Γ j x∉trim.bundle.arch.intr I
  contourSep:∀i j u v,u∈Ioo (0:ℝ) 1→v∈Ioo (0:ℝ) 1→trim.bundle.Γ i u=trim.bundle.Γ j v→i=j∧u=v

theorem actual_relative_all_test_trim
    (hneq:∀α β,α≠β→¬(arc α).Eqv (arc β))
    (hWt:∀α,Ar.X α=(arc α).wid-2)
    (hB:∀α,(arc α).e=some (phase (Ar.asrc α)))
    (hLw:∀i,Ar.lw i=1/(M.marked.B.S).h (some (phase i)))
    {ηupper:ℝ}(hηupper:0<ηupper){W₀:Set ℂ}(hW₀:IsCompact W₀)(hW₀B:W₀⊆(A.time.A 0).D):
    ∃Z:AllTestTrim A M s U B w₀ L Ar arc,Z.cutUpper=ηupper∧W₀⊆Z.trim.V:=by
  obtain ⟨test,δ,hδ,hδL,hδE,hFar,_,_,_⟩:=
    actual_all_end_tests Ar arc (M.marked.B.S).S L B.targetHoles (M.marked.B.S).exhaust hneq hWt hB hLw
  let δ':Option (Fin (towerPeriod 1 T'.relative (level+1)))→ℝ:=fun i=>min δ (L.k i/2)
  have hδ':∀i,0<δ' i∧δ' i<(M.marked.B.S).h i/2:=fun i=>
    ⟨lt_min hδ (half_pos (L.pos i)),(min_le_left _ _).trans_lt (hδL i).1⟩
  obtain ⟨Lsmall,hSmall',hAvoid'⟩:=actual_thin_ends_avoid_all_middle B.targetHoles
    (M.marked.B.S).S (M.marked.B.S).exhaust δ' hδ'
  have hSmall:∀i,Lsmall.k i<δ:=fun i=>(hSmall' i).trans_le (min_le_left _ _)
  have hSmallHalf:∀i,Lsmall.k i≤L.k i/2:=fun i=>(hSmall' i).le.trans (min_le_right _ _)
  have hAvoid:∀i j z v,z∈S ((M.marked.B.S).h i)→v∈S (Lsmall.k j)→
      (M.marked.B.S).P i z=(M.marked.B.S).P j v→z.im<δ∨(M.marked.B.S).h i-δ<z.im:=by
    intro i j z v hz hv he
    rcases hAvoid' i j z v hz hv he with h|h
    · exact Or.inl (h.trans_le (min_le_left _ _))
    · exact Or.inr (lt_of_le_of_lt (sub_le_sub_left (min_le_left δ (L.k i/2)) _) h)
  let ρ:Fin (towerPeriod 1 T'.relative (level+1))→ℝ:=fun j=>min (min (L.k (some j)/2) (Lsmall.k (some j))) ηupper
  have hρ:∀j,0<ρ j:=fun j=>lt_min (lt_min (half_pos (L.pos _)) (Lsmall.pos _)) hηupper
  obtain ⟨F⟩:=actual_relative_thin A M s U B w₀ ρ δ hρ hδ
  obtain ⟨Z,hW,hC1,hRev,hSep⟩:=actual_relative_trim_dedup A M s U B w₀ F L (min (Lsmall.k none) ηupper) (lt_min (Lsmall.pos none) hηupper)
    (fun _=>(min_le_left _ _).trans (min_le_left _ _)) hW₀ hW₀B
  have hi(j:Fin (towerPeriod 1 T'.relative (level+1))):phase (ZMod.finEquiv (towerPeriod 1 T'.relative (level+1)) j)=j:=(ZMod.finEquiv (towerPeriod 1 T'.relative (level+1))).symm_apply_apply j
  have hHalf(j:Fin (towerPeriod 1 T'.relative (level+1))):F.thin.r (ZMod.finEquiv (towerPeriod 1 T'.relative (level+1)) j)<L.k (some j)/2:=by
    have hh:=(F.thin.hR (ZMod.finEquiv (towerPeriod 1 T'.relative (level+1)) j)).2.2
    rw[hi] at hh
    exact hh.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hLS(j:Fin (towerPeriod 1 T'.relative (level+1))):F.thin.r (ZMod.finEquiv (towerPeriod 1 T'.relative (level+1)) j)<Lsmall.k (some j):=by
    have hh:=(F.thin.hR (ZMod.finEquiv (towerPeriod 1 T'.relative (level+1)) j)).2.2
    rw[hi] at hh
    exact hh.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hUP(j:Fin (towerPeriod 1 T'.relative (level+1))):F.thin.r (ZMod.finEquiv (towerPeriod 1 T'.relative (level+1)) j)<ηupper:=by
    have hh:=(F.thin.hR (ZMod.finEquiv (towerPeriod 1 T'.relative (level+1)) j)).2.2
    rw[hi] at hh
    exact hh.trans_le (min_le_right _ _)
  refine ⟨⟨test,δ,hδ,hδL,hδE,hFar,Lsmall,hSmall,hSmallHalf,hAvoid,ηupper,hηupper,F,Z,?_,?_,?_,?_,hC1,hRev,hSep⟩,rfl,hW⟩
  · rintro (_|j)
    · exact Z.r₀pos
    · exact (F.thin.hR (ZMod.finEquiv (towerPeriod 1 T'.relative (level+1)) j)).1
  · rintro (_|j)
    · exact Z.r₀low
    · exact hHalf j
  · rintro (_|j)
    · exact Z.r₀cut.trans_le (min_le_left _ _)
    · exact hLS j
  · rintro (_|j)
    · exact Z.r₀cut.trans_le (min_le_right _ _)
    · exact hUP j

end GeneralMultibrot.ActualALRelativeAllTestTrim
