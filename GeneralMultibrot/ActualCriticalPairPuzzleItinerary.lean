/-
All actual critical-orbit pair incidences in every finite true rational
ray graph are invariant under finite-cut parameter indistinguishability.
This packages the pointwise angular sample theorem into a puzzle
relation without assigning symbolic labels.
-/
module
public import GeneralMultibrot.ActualFinitePuzzleFaceCorrespondence

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.RepellingRayGraph
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualFinitePuzzleSampleCompleteness
open GeneralMultibrot.ActualFiniteCutCriticalItinerary GeneralMultibrot.ExteriorCovering
namespace GeneralMultibrot.ActualCriticalPairPuzzleItinerary
set_option maxHeartbeats 2600000

/-- Actual critical orbit points are in the filled set, since the
Green function of zero and all its true forward iterates vanishes. -/
theorem criticalOrbit_in_filled_of_connected {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d) (j:ℕ):
    criticalOrbit d c j∈filledJuliaSet d c:=(mem_filledJuliaSet_iff_green hd).2 (by
      rw [greenPotential_criticalOrbit d hd,greenPotential_zero_of_mem hd hc,mul_zero])

/-- The actual finite rational graph never hits a critical-orbit point
at a true all-repelling parameter with injective critical orbit. -/
theorem actual_criticalOrbit_off_canonicalGraph {d m n k:ℕ} (hd:2≤d) (hn:0<n)
    {c:ℂ} (hc:c∈RepellingInfinite d) {u:Fin k→ℂ} (hu:∀i,u i∈eventualPhaseSet d m n) (j:ℕ):
    criticalOrbit d c j∉canonicalGraph (fun p=>globalChi d hd p.1 p.2) u c:=by
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let N:Set ℂ:={c}
  let a:N:=⟨c,rfl⟩
  have hN:N⊆RepellingInfinite d:=by simpa [N] using hc
  obtain ⟨Y,_,hLand,hAvoid,_⟩:=exists_actual_graph_motion hd (globalChart d hd)
    (isPreconnected_singleton (x:=c)) hN (fun i=>(hu i).1)
    (m:=fun _=>m) (n:=fun _=>n) (fun _=>hn) (fun i=>(hu i).2)
  rw [canonicalGraph_eq hLand a]
  rintro ⟨x,hx⟩
  have he:=graphPoint_green hd (globalChart d hd) hN (fun i=>(hu i).1) hLand a x
  change greenPotential d c (graphPoint χ u Y (a,x))=labelHeight x at he
  change graphPoint χ u Y (a,x)=criticalOrbit d c j at hx
  rw [hx,greenPotential_criticalOrbit d hd,greenPotential_zero_of_mem hd hc.1,mul_zero] at he
  cases x with
  | inl v=>norm_num [labelHeight] at he
  | inr x=>
    have ht:(x.2:ℝ)=0:=he.symm
    change rayWithEnd χ (u x.1) (Y x.1) (a,x.2)=criticalOrbit d c j at hx
    simp only [rayWithEnd,ht,if_true] at hx
    exact hAvoid x.1 a j hx.symm

/-- Pairwise equality of critical puzzle positions, at the fixed
canonical equipotential height, for any two finite-cut equivalent
all-repelling parameters. -/
theorem actual_critical_pairs_same_component_of_indistinguishable {d m n k:ℕ} (hd:2≤d) (hn:0<n)
    {u:Fin k→ℂ} (hu:∀i,u i∈eventualPhaseSet d m n) (hI:Injective u)
    {a b:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b) (i j:ℕ):
    criticalOrbit d a j∈connectedComponentIn (canonicalGraph (fun p=>globalChi d hd p.1 p.2) u a)ᶜ (criticalOrbit d a i)↔
    criticalOrbit d b j∈connectedComponentIn (canonicalGraph (fun p=>globalChi d hd p.1 p.2) u b)ᶜ (criticalOrbit d b i):=by
  constructor
  · intro h
    obtain ⟨s,hs,hSu,hi⟩:=actual_canonical_puzzle_component_has_sample hd hn ha hu
      (criticalOrbit_in_filled_of_connected hd ha.1 i) (actual_criticalOrbit_off_canonicalGraph hd hn ha hu i)
    have hiEq:=connectedComponentIn_eq hi
    have hj:criticalOrbit d a j∈canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s a:=by
      unfold canonicalPiece
      rw [hiEq]
      exact h
    have hbi:=(actual_critical_piece_position_of_indistinguishable (j:=i) hd hn hu hI hs hSu ha hb hCut).1 hi
    have hbj:=(actual_critical_piece_position_of_indistinguishable (j:=j) hd hn hu hI hs hSu ha hb hCut).1 hj
    rw [←connectedComponentIn_eq hbi]
    exact hbj
  · intro h
    obtain ⟨s,hs,hSu,hi⟩:=actual_canonical_puzzle_component_has_sample hd hn hb hu
      (criticalOrbit_in_filled_of_connected hd hb.1 i) (actual_criticalOrbit_off_canonicalGraph hd hn hb hu i)
    have hiEq:=connectedComponentIn_eq hi
    have hj:criticalOrbit d b j∈canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s b:=by
      unfold canonicalPiece
      rw [hiEq]
      exact h
    have hai:=(actual_critical_piece_position_of_indistinguishable (j:=i) hd hn hu hI hs hSu ha hb hCut).2 hi
    have haj:=(actual_critical_piece_position_of_indistinguishable (j:=j) hd hn hu hI hs hSu ha hb hCut).2 hj
    rw [←connectedComponentIn_eq hai]
    exact haj

end GeneralMultibrot.ActualCriticalPairPuzzleItinerary
