/- The deepest closed actual beta window places the same
physical prefix terminal behind ALL earlier fat obstacles.
The nested statement is made about the true filled slices,
so no assertion about hybrid images of arbitrary exterior
open angular sectors is needed. -/
module
public import GeneralMultibrot.ActualDLPhysicalFatPrefixGeometry
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLPhysicalMarkerPairs
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLModelWindowChain
namespace GeneralMultibrot.ActualDLNestedFatTerminal
set_option maxHeartbeats 1300000

theorem actual_nested_filled_slice_antitone (W:ℕ→Set ℂ)
    (h:∀t,W (t+1)⊆W t):Antitone W:=antitone_nat_of_succ_le h

/-- Exact physical closed-side transfer to every earlier
marked normalized window. -/
theorem actual_physical_terminal_in_all_earlier_windows {d p q:ℕ}{hd:2≤d}{c a:ℂ}
    (C:Context d p q hd c a)(V:ℕ→RaySector hd a)(W:∀t:ℕ,MarkedSector C t (V t))
    (hNest:∀t,closure (V (t+1)).reg∩filledJuliaSet d a⊆closure (V t).reg∩filledJuliaSet d a)
    {n:ℕ}{y:ℂ}(hy:y∈C.K)(hyWin:y∈closure (W n).S.reg):
    ∀t≤n,y∈closure (W t).S.reg:=by
  let B:ℕ→Set ℂ:=fun t=>closure (V t).reg∩filledJuliaSet d a
  have hA:Antitone B:=antitone_nat_of_succ_le hNest
  have hyModel:C.H y∈filledJuliaSet d a∩closure (V n).reg:=
    (MarkedSector.closed_material (W n)) ▸ mem_image_of_mem C.H (show y∈C.K∩closure (W n).S.reg from ⟨hy,hyWin⟩)
  intro t ht
  have hMat:C.H y∈B t:=hA ht ⟨hyModel.2,hyModel.1⟩
  obtain ⟨z,hz,he⟩:C.H y∈C.H ''(C.K∩closure (W t).S.reg):=
    (MarkedSector.closed_material (W t)).symm ▸ (show C.H y∈filledJuliaSet d a∩closure (V t).reg from ⟨hMat.2,hMat.1⟩)
  exact C.H.injective he ▸ hz.2

end GeneralMultibrot.ActualDLNestedFatTerminal
