/- The child projections in one actual parent reverse cycle are
genuine adjacent physical phases of the next return. Their based
inverse maps send the selected common dividing anchor to itself;
no independent chart or artificial cycle is introduced. -/
module
public import GeneralMultibrot.ActualPhaseACrossBasedInverse
public import GeneralMultibrot.ActualNextOuterAxisData
public import GeneralMultibrot.ActualReverseChildPhaseRotation
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000

theorem actual_next_axes_reverse_cross_cycle {d p q r s:ℕ}(hd:2≤d)(hq:2≤q)(hr:2≤r)(hs:2≤s)
    {c y y₂:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y (p*q))
    (hy₂:ExactPeriodicPoint d c y₂ ((p*q)*r)){X:Set ℂ}
    (Lmid:LittleReturn d c (p*q))(Lnext:LittleReturn d c ((p*q)*r))
    (Lfine:LittleReturn d c (((p*q)*r)*s))
    (Gmid:ReturnGeom Lmid)(Gnext:ReturnGeom Lnext)(Gfine:ReturnGeom Lfine)
    (N:CellSystem hd c 1 Lmid X)
    (Nnext:CellSystem hd c 1 Lnext (X∪range (fun i:Fin (p*q)=>(criticalIter d c)^[i.val] y)))
    (hSubNext:littleFill Lnext⊆littleFill Lmid)
    (Nfine:CellSystem hd c 1 Lfine ((X∪range (fun i:Fin (p*q)=>(criticalIter d c)^[i.val] y))∪
      range (fun i:Fin ((p*q)*r)=>(criticalIter d c)^[i.val] y₂)))
    (hSubFine:littleFill Lfine⊆littleFill Lnext)
    {δ C mOuter HOuter:ℝ}
    (M:∀i:Fin (p*q),ActualNextOuterAxisData hd c ((criticalIter d c)^[i.val] Nnext.y)
      (flowerComplement Lnext 1) (actualFlower Lnext i)
      (fun j:Fin r=>actualFlower Lfine (childPhase i j)) δ C mOuter HOuter)
    (i₀:Fin p):
    let k:=fun i:ℕ=>childPhase i₀ (reverseChildIndex hq i)
    let R:=fun i:ℕ=>(M (k i)).B.Q∘(M (k i)).D.φ∘(M (k i)).p
    ∃G':ℕ→ℂ→ℂ,
      (∀i<q,DifferentiableOn ℂ (G' i) (ball 0 1)∧MapsTo (G' i) (ball 0 1) (ball 0 1)∧G' i 0=0)∧
      ∀i<q,∀z∈ball (0:ℂ) 1,((criticalIter d c)^[p]) (R (i+1) (G' i z))=R i z:=by
  intro k R
  have hStep:∀i<q,∃G':ℂ→ℂ,DifferentiableOn ℂ G' (ball 0 1)∧MapsTo G' (ball 0 1) (ball 0 1)∧G' 0=0∧
      ∀z∈ball (0:ℂ) 1,((criticalIter d c)^[p]) (R (i+1) (G' z))=R i z:=by
    intro i hi
    have hRot:((finRotate (p*q):Fin (p*q)→Fin (p*q))^[p]) (k (i+1))=k i:=
      actual_reverse_childPhase_rotate hq i₀ hi
    have H:=actual_phase_A_cross_phase_based_inverse hd hr hs hc hy Lmid Lnext Lfine Gmid Gnext Gfine
      N Nnext hSubNext hy₂ Nfine hSubFine p (k (i+1))
    rw[hRot] at H
    exact H (M (k (i+1))).B (M (k i)).B (M (k (i+1))).D (M (k i)).D
      (M (k (i+1))).hp (M (k i)).hp (M (k (i+1))).hp0 (M (k i)).hp0
  classical
  let G':ℕ→ℂ→ℂ:=fun i=>if hi:i<q then Classical.choose (hStep i hi) else id
  have hg:∀i<q,DifferentiableOn ℂ (G' i) (ball 0 1)∧MapsTo (G' i) (ball 0 1) (ball 0 1)∧G' i 0=0∧
      ∀z∈ball (0:ℂ) 1,((criticalIter d c)^[p]) (R (i+1) (G' i z))=R i z:=by
    intro i hi
    simpa only[G',dif_pos hi] using Classical.choose_spec (hStep i hi)
  exact ⟨G',fun i hi=>⟨(hg i hi).1,(hg i hi).2.1,(hg i hi).2.2.1⟩,fun i hi=>(hg i hi).2.2.2⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
