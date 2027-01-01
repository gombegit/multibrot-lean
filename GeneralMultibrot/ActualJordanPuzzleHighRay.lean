/- Every nonempty actual Jordan puzzle component contains a true
positive ray segment through all heights strictly below its cap.
This follows from the finite vertex set and the exact global
Böttcher chart, not an assumption about local Julia connectivity. -/
module
public import GeneralMultibrot.ActualGenericPuzzleJordan
public import GeneralMultibrot.ActualPuzzleHeightIndependence
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualPuzzleHeightIndependence GeneralMultibrot.ActualRationalFibers
namespace GeneralMultibrot.ActualJordanPuzzleHighRay
set_option maxHeartbeats 1300000

theorem actual_Jordan_puzzle_high_ray {d:ℕ}(hd:2≤d){c x:ℂ}(hc:c∈multibrotSet d)
    {A:Set ℂ}(hA:A.Finite)(hUnit:∀u∈A,‖u‖=1)
    (hL:∀u∈A,∃z:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 z))
    {H:ℝ}(hH:0<H)
    (hW:TauCeti.IsJordanDomain (connectedComponentIn (puzzleRegion hd c A H) x)):
    ∃v:ℂ,‖v‖=1∧∀t:ℝ,0<t→t<H→
      rayPt (fun p=>globalChi d hd p.1 p.2) c v t∈connectedComponentIn (puzzleRegion hd c A H) x:=by
  let P:=puzzleRegion hd c A H
  let W:=connectedComponentIn P x
  let χ:=fun (p : ℂ × ℂ) =>globalChi d hd p.1 p.2
  have hPo:IsOpen P:=(actual_puzzle_region_open_bounded hd hc hA hUnit hL H).1
  have hWP:W⊆P:=connectedComponentIn_subset _ _
  have hPositive:∃z∈W,0<greenPotential d c z:=by
    by_contra! h
    have hWK:W⊆filledJuliaSet d c:=fun z hz=>by
      by_contra hzK
      exact (not_lt_of_ge (h z hz)) (greenPotential_pos_of_not_mem_filled hd hzK)
    have hClK:closure W⊆filledJuliaSet d c:=closure_minimal hWK (isClosed_filledJuliaSet hd c)
    have hFin:(frontier W).Finite:=by
      apply (hA.image (fun u=>landingPoint χ c u)).subset
      intro z hz
      have hzK:=hClK (frontier_subset_closure hz)
      have hzP:z∉P:=TauCeti.frontier_connectedComponentIn_subset_compl hPo x hz
      have hzCut:z∈completeRaySet hd c A:=by
        by_contra hCut
        exact hzP ⟨by change greenPotential d c z<H;rw [greenPotential_zero_of_mem_filled hd hzK];exact hH,hCut⟩
      obtain ⟨u,hu,⟨t,ht,he⟩|hland⟩:=hzCut
      · exact False.elim (ray_not_mem_filledJulia hd (globalChart d hd) hc (hUnit u hu) ht (he.symm ▸ hzK))
      · exact ⟨u,hu,tendsto_nhds_unique (landingPoint_spec (Classical.choose_spec (hL u hu))) hland⟩
    have hJ:=hW.isJordanCurve_frontier
    exact hJ.not_subsingleton (hJ.isConnected.isPreconnected.isDiscrete_iff_subsingleton.mp hFin.isDiscrete)
  obtain ⟨z,hz,hzG⟩:=hPositive
  let v:=actualExternalPhase hd c z
  have hv:‖v‖=1:=actualExternalPhase_norm hd hc hzG
  have he:rayPt χ c v (greenPotential d c z)=z:=actualExternalPhase_recovers hd hc hzG
  have hvA:v∉A:=fun hvA=>(hWP hz).2 ⟨v,hvA,Or.inl ⟨_,hzG,he⟩⟩
  have hPath:MapsTo (rayPt χ c v) (Ioo 0 H) P:=by
    intro t ht
    refine ⟨?_,?_⟩
    · change greenPotential d c (rayPt χ c v t)<H
      rw [ray_green hd (globalChart d hd) hc hv ht.1]
      exact ht.2
    · rintro ⟨u,hu,⟨s,hs,hEq⟩|hLand⟩
      · have h:=congrArg (actualExternalPhase hd c) hEq
        rw [actualExternalPhase_ray hd hc (hUnit u hu) hs,
          actualExternalPhase_ray hd hc hv ht.1] at h
        exact hvA (h ▸ hu)
      · exact ray_not_mem_filledJulia hd (globalChart d hd) hc hv ht.1
          ((isClosed_filledJuliaSet hd c).frontier_subset
            (landing_mem_boundary hd (globalChart d hd) hc (hUnit u hu) hLand))
  have hzI:greenPotential d c z∈Ioo 0 H:=⟨hzG,(hWP hz).1⟩
  let B:=rayPt χ c v '' Ioo 0 H
  have hB:IsPreconnected B:=isPreconnected_Ioo.image _
    ((continuousOn_ray hd (globalChart d hd) hc hv).mono (fun _ ht=>ht.1))
  have hzB:z∈B:=⟨_,hzI,he⟩
  have hBW:B⊆W:=by
    rw [show W=connectedComponentIn P z from connectedComponentIn_eq hz]
    exact hB.subset_connectedComponentIn hzB (image_subset_iff.2 hPath)
  exact ⟨v,hv,fun t ht hth=>hBW ⟨t,⟨ht,hth⟩,rfl⟩⟩

end GeneralMultibrot.ActualJordanPuzzleHighRay
