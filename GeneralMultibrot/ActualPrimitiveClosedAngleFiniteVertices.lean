/- The actual physical return survivor can touch finite cut vertices.
When the candidate endpoint lies outside the survivor, remove their
complete finite landed portraits before applying the genuine puzzle
closure argument. -/
module
public import GeneralMultibrot.ActualPrimitiveClosedAnglePuzzleLanding

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualPrimitiveClosedAnglePuzzleLanding
namespace GeneralMultibrot.ActualPrimitiveClosedAngleFiniteVertices

theorem actual_closed_angles_finite_vertices_puzzle_closure {d:ℕ}(hd:2≤d){c x u b:ℂ}
    (hc:c∈multibrotSet d) {S K A B:Set ℂ} (hS:∀v∈S,‖v‖=1)
    (hSK:∀v∈S,∃z∈K,Tendsto
      (rayPt (fun p=>globalChi d hd p.1 p.2) c v) (𝓝[>]0) (𝓝 z))
    (hB:B.Finite)
    (hBP:∀v∈S,∀z∈K,Tendsto
      (rayPt (fun p=>globalChi d hd p.1 p.2) c v) (𝓝[>]0) (𝓝 z)→
      z∉connectedComponentIn (puzzleRegion hd c A 1) x→v∈B)
    (hBL:∀v∈B,∃z∈K,Tendsto
      (rayPt (fun p=>globalChi d hd p.1 p.2) c v) (𝓝[>]0) (𝓝 z))
    (hA:A.Finite)(hU:∀v∈A,‖v‖=1)
    (hL:∀v∈A,∃z:ℂ,Tendsto
      (rayPt (fun p=>globalChi d hd p.1 p.2) c v) (𝓝[>]0) (𝓝 z))
    (hb:b∉K)(hu:u∈closure S)(hLand:Tendsto
      (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 b)):
    b∈closure (connectedComponentIn (puzzleRegion hd c A 1) x):=by
  have huB:u∉B:=by
    intro hh
    obtain ⟨z,hz,hzL⟩:=hBL u hh
    exact hb ((tendsto_nhds_unique hzL hLand) ▸ hz)
  have hCl:u∈closure (S\B):=by
    rw [mem_closure_iff_nhds] at hu ⊢
    intro V hV
    obtain ⟨v,hv,hS'⟩:=hu (V∩Bᶜ) (inter_mem hV (hB.isClosed.isOpen_compl.mem_nhds huB))
    exact ⟨v,hv.1,hS',hv.2⟩
  let W:=connectedComponentIn (puzzleRegion hd c A 1) x
  exact actual_closed_angles_in_true_puzzle_closure hd hc
    (S := S \ B) (K := K ∩ W) (fun v hv => hS v hv.1)
    (fun v hv=>by
      obtain ⟨z,hz,hzL⟩:=hSK v hv.1
      have hzW:z∈W:=by by_contra hn;exact hv.2 (hBP v hv.1 z hz hzL hn)
      exact ⟨z,⟨hz,hzW⟩,hzL⟩)
    hA hU hL zero_lt_one inter_subset_right hCl hLand

end GeneralMultibrot.ActualPrimitiveClosedAngleFiniteVertices
