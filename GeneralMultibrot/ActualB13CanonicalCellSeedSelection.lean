/- Canonical common model seeds are chosen from the LEFT
characteristic ray of each literal actual paired CellSystem.
Its paired circular phase is already part of the genuine
aligned-model data. The common real angle serves both towers
and the original root registry. -/
module
public import GeneralMultibrot.ActualB13SelectedRetainedPairFromWidths
@[expose] public section
noncomputable section
open Set Filter Function Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4200000

def actualCanonicalCellSeed {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)(n:ℕ):ℝ:=
  (T.cell (n+2)).A

def actualCanonicalRootSeed {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B):ℝ:=
  (T.cell 1).A

theorem actual_canonical_cell_seed_common_landing
    {d:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb:ℝ}
    (Ta:Tower hd a bound Ba)(Tb:Tower hd b bound Bb)
    (hPhA:∀n,phaseAngle (Ta.cell (n+1)).A=phaseAngle (Tb.cell (n+1)).A):
    (∀n,actualCanonicalCellSeed Ta n∈landingAngles d hd a (Ta.cell (n+2)).y)∧
    (∀n,actualCanonicalCellSeed Ta n∈landingAngles d hd b (Tb.cell (n+2)).y)∧
    actualCanonicalRootSeed Ta∈landingAngles d hd a (Ta.cell 1).y∧
    actualCanonicalRootSeed Ta∈landingAngles d hd b (Tb.cell 1).y:=by
  refine ⟨fun n=>(Ta.cell (n+2)).gap.1,?_,(Ta.cell 1).gap.1,?_⟩
  · intro n
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b
      (phaseAngle (Ta.cell (n+2)).A)) _ (𝓝 (Tb.cell (n+2)).y)
    rw[hPhA (n+1)]
    exact (Tb.cell (n+2)).gap.1
  · change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b
      (phaseAngle (Ta.cell 1).A)) _ (𝓝 (Tb.cell 1).y)
    rw[hPhA 0]
    exact (Tb.cell 1).gap.1

theorem actual_select_retained_pair_canonical_seed
    {d:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb:ℝ}
    (Ta:Tower hd a bound Ba)(Tb:Tower hd b bound Bb)(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hp:∀n,Ta.p n=Tb.p n)(hq:∀n,Ta.q n=Tb.q n)
    (hPhA:∀n,phaseAngle (Ta.cell (n+1)).A=phaseAngle (Tb.cell (n+1)).A)
    (hBA:0<Ba)(hBB:0<Bb){Ls:ℝ}(hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls):
    Nonempty (ActualSelectedRetainedPair Ta Tb ha hb hp hq (actualCanonicalCellSeed Ta)):=by
  have h:=actual_canonical_cell_seed_common_landing Ta Tb hPhA
  exact actual_select_retained_pair_from_widths Ta Tb ha hb hp hq hBA hBB hLs0 hLs
    (actualCanonicalCellSeed Ta) h.1 h.2.1

/-- Final sampled root angle and all stable seeds are the actual
canonical paired cell phases. The original finite producer uses
the selected pair literally, including the selected canonical
rank censuses. -/
theorem actual_canonical_selected_pair_rigidity
    {d:ℕ}{hd:2≤d}{a b aOrig bOrig:ℂ}{bound:ℕ}{Ba Bb:ℝ}
    {Ta:Tower hd a bound Ba}{Tb:Tower hd b bound Bb}{ha:a∈RepellingInfinite d}{hb:b∈RepellingInfinite d}
    {hp:∀n,Ta.p n=Tb.p n}{hq:∀n,Ta.q n=Tb.q n}
    (Q:ActualSelectedRetainedPair Ta Tb ha hb hp hq (actualCanonicalCellSeed Ta))
    (haB:a∈frontier (multibrotSet d))
    (hPhA:∀n,phaseAngle (Ta.cell (n+1)).A=phaseAngle (Tb.cell (n+1)).A)
    (hBA:0<Ba)(hBB:0<Bb){Ls:ℝ}(hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls)
    {Ja Jb:ℂ≃ₜℂ}{Ccap:ℝ}(Control:FixedRankPatchControl hd aOrig bOrig a b Ja Jb Ccap)
    (D:∀P:FixedRankPatchControl hd aOrig bOrig a b Ja Jb Ccap,
      Control.δ≤P.δ→P.W=Control.W→P.R=Control.R→P.H₀=Control.H₀→
        P.twistLow=Control.twistLow→P.twistHigh=Control.twistHigh→
      ∀n:ℕ,Nonempty (ActualCanonicalFiniteComparisonInput Q.Sa Q.Sb Q.TA Q.TB 1 n P.δ
        (actualCanonicalRootSeed Ta))):a=b:=by
  have h:=actual_canonical_cell_seed_common_landing Ta Tb hPhA
  exact Q.rigidity haB hBA hBB hLs0 hLs h.2.2.1 h.2.2.2 Control D

end GeneralMultibrot.ActualNormalizedFilledEnd
