/- A genuine nonrepelling cycle forces a positive critical return
in every finite fixed-portrait puzzle. General degree, no assumed LC
or complete finite-star portrait at the tested parameter. -/
module
public import GeneralMultibrot.ActualNonrepellingSchwarzOnto
public import GeneralMultibrot.ActualFinitePuzzleSampleCompleteness
public import GeneralMultibrot.ActualPuzzleDomainMapping
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualFinitePuzzleSampleCompleteness GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualNonrepellingSchwarzOnto
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.RayPullbackLanding
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.ActualNonrepellingPuzzleReturn
set_option maxHeartbeats 2300000

def piece {d:ℕ}(hd:2≤d)(c:ℂ)(A:Set ℂ)(R:ℝ)(n:ℕ)(z:ℂ):Set ℂ:=
  connectedComponentIn (puzzleRegion hd c (pulledPhases d n A) (R/(d:ℝ)^n)) z

/-- Every physical puzzle component has a true point of strictly
positive Green potential; a component contained in the filled set
would have its entire finite frontier among ray landing points. -/
theorem actual_piece_positive_green {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {A:Set ℂ}(hA:A.Finite)(hUnit:∀u∈A,‖u‖=1)
    (hLand:∀u∈A,∃z:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 z))
    {R:ℝ}(hR:0<R){z:ℂ}(hz:z∈puzzleRegion hd c A R):
    ∃w∈connectedComponentIn (puzzleRegion hd c A R) z,0<greenPotential d c w:=by
  let B:=puzzleRegion hd c A R
  let U:=connectedComponentIn B z
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  obtain ⟨hBo,hBb⟩:=actual_puzzle_region_open_bounded hd hc hA hUnit hLand R
  have hUo:IsOpen U:=hBo.connectedComponentIn
  have hUb:Bornology.IsBounded U:=hBb.subset (connectedComponentIn_subset _ _)
  by_contra! hNo
  have hUgreen:U⊆{w|greenPotential d c w=0}:=fun w hw=>le_antisymm (hNo w hw) (greenPotential_nonneg d hd c w)
  have hGcont:Continuous (greenPotential d c):=(continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hFrontG:frontier U⊆{w|greenPotential d c w=0}:=frontier_subset_closure.trans
    (closure_minimal hUgreen (isClosed_eq hGcont continuous_const))
  have hFrontNot:frontier U⊆Bᶜ:=TauCeti.frontier_connectedComponentIn_subset_compl hBo z
  have hFrontRay:frontier U⊆(fun u=>landingPoint χ c u) '' A:=by
    intro w hw
    have h0:greenPotential d c w=0:=hFrontG hw
    have hRays:w∈completeRaySet hd c A:=by
      by_contra h
      exact hFrontNot hw ⟨by change greenPotential d c w<R;rw [h0];exact hR,h⟩
    obtain ⟨u,hu,h⟩:=hRays
    rcases h with ⟨t,ht,he⟩|hL
    · have hG:=ray_green hd (globalChart d hd) hc (hUnit u hu) ht
      rw [he,h0] at hG
      linarith
    · exact ⟨u,hu,landingPoint_eq hL⟩
  exact nonempty_bounded_open_frontier_not_finite hUo hUb ⟨z,mem_connectedComponentIn hz⟩ ((hA.image _).subset hFrontRay)

/-- Actual phase sequence component transport, both full image and
univalence whenever the physical intermediate pieces avoid zero. -/
theorem actual_phase_piece_iterate {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {A:Set ℂ}(hA:A.Finite)
    (hLand:∀u∈A,∃z:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 z))
    {R:ℝ}(hR:0<R){z:ℂ}
    (hOff:∀ i n,orbitPoint d c z i∈puzzleRegion hd c (pulledPhases d n A) (R/(d:ℝ)^n))
    (n k j:ℕ):
    let U:=piece hd c A R (n+k) (orbitPoint d c z j)
    let V:=piece hd c A R n (orbitPoint d c z (j+k))
    ((criticalIter d c)^[k]) '' U=V ∧
      ((∀ i < k,0∉piece hd c A R (n+k-i) (orbitPoint d c z (j+i)))→BijOn ((criticalIter d c)^[k]) U V):=by
  induction k generalizing j with
  | zero => simp [piece,bijOn_id]
  | succ k ih =>
    have hStep:=actual_puzzle_depth_component_step hd hc hA hLand hR (n+k) (hOff j (n+k+1))
    have hNext:=ih (j+1)
    have he:criticalIter d c (orbitPoint d c z j)=orbitPoint d c z (j+1):=(orbitPoint_succ d c z j).symm
    dsimp only at hStep hNext
    change criticalIter d c '' piece hd c A R (n+k+1) (orbitPoint d c z j)=piece hd c A R (n+k) (criticalIter d c (orbitPoint d c z j)) ∧
      _ at hStep
    rw [he] at hStep
    dsimp only
    have hI:((criticalIter d c)^[k.succ]) '' piece hd c A R (n+k.succ) (orbitPoint d c z j)=piece hd c A R n (orbitPoint d c z (j+k.succ)):=by
      rw [iterate_succ,show n+k.succ=n+k+1 by omega]
      calc
        _ = ((criticalIter d c)^[k]) '' (criticalIter d c '' piece hd c A R (n+k+1) (orbitPoint d c z j)) :=
          (Set.image_image ((criticalIter d c)^[k]) (criticalIter d c) (piece hd c A R (n+k+1) (orbitPoint d c z j))).symm
        _ = _ := by rw [hStep.1,hNext.1,show j+1+k=j+k.succ by omega]
    refine ⟨hI,?_⟩
    intro hAvoid
    have h0:0∉piece hd c A R (n+k+1) (orbitPoint d c z j):=by
      have h:=hAvoid 0 (by omega)
      rw [Nat.sub_zero,Nat.add_zero,show n+k.succ=n+k+1 by omega] at h
      exact h
    have hA':∀ i < k,0∉piece hd c A R (n+k-i) (orbitPoint d c z (j+1+i)):=by
      intro i hi
      simpa only [show n+k.succ-(i+1)=n+k-i by omega,show j+(i+1)=j+1+i by omega] using hAvoid (i+1) (by omega)
    change BijOn ((criticalIter d c)^[k.succ]) (piece hd c A R (n+k.succ) (orbitPoint d c z j))
      (piece hd c A R n (orbitPoint d c z (j+k.succ)))
    rw [iterate_succ,show n+k.succ=n+k+1 by omega,show j+k.succ=j+1+k by omega]
    exact (hNext.2 hA').comp (hStep.2.1 h0)

end GeneralMultibrot.ActualNonrepellingPuzzleReturn
