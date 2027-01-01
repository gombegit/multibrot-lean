/- Finite actual preperiodic full-star cut cells. Membership
in all SINGLE genuine cuts implies membership in the complete
finite cut cell, even for strict preperiodic marks. The full
polynomial preimage of old cuts is exact, including centers.
Source-only recovery; no kernel verification claimed. -/
module
public import GeneralMultibrot.ActualGenericPuzzleJordan
public import GeneralMultibrot.ActualCommonSatelliteInitialChoice
public import GeneralMultibrot.UnboundedEquipotentialRiemann
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualGenericPuzzleJordan GeneralMultibrot.ActualPuzzlePreperiodicStars
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualCommonSatelliteInitialChoice
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.UnboundedEquipotentialRiemann
namespace GeneralMultibrot.ActualALCompletePreimageCutCells
set_option maxHeartbeats 2500000

/-- Complete finite cut-cell identity by one genuine star
insertion at a time. Finiteness of phases suffices. -/
theorem actual_same_finite_cut_cell {d:ℕ}(hd:2≤d){c z w:ℂ}
    (hc:c∈multibrotSet d){H:ℝ}(hH:0<H){X:Set ℂ}(hX:X.Finite)
    (hPh:∀x∈X,(phases d hd c x).Finite)
    (hz:greenPotential d c z<H)(hw:greenPotential d c w<H)
    (hSingle:∀x∈X,w∈cell d hd c {x} H z):
    w∈cell d hd c X H z:=by
  induction X,hX using Set.Finite.induction_on with
  | empty=>
    letI : SimplyConnectedSpace {z:ℂ//greenPotential d c z<H}:=(actual_green_sublevel_properties hd hc hH).2.1
    have hGreen:IsConnected {z:ℂ|greenPotential d c z<H}:=isConnected_iff_connectedSpace.2 inferInstance
    change w∈connectedComponentIn (truncatedCuts d hd c ∅ H)ᶜ z
    have hEq:(truncatedCuts d hd c ∅ H)ᶜ={z:ℂ|greenPotential d c z<H}:=by
      ext u
      simp [truncatedCuts,oldCuts,outer,not_le]
    rw [hEq]
    exact hGreen.isPreconnected.subset_connectedComponentIn hz subset_rfl hw
  | @insert x X hx hX ih=>
    have hPh':∀y∈X,(phases d hd c y).Finite:=fun y hy=>hPh y (mem_insert_of_mem _ hy)
    rw [actual_insert_cell_eq_closed hd hc hx hH
      (actual_finite_star_cuts_closed hd hc hX hPh' H)
      (actual_finite_star_cuts_closed hd hc (finite_singleton x)
        (fun y hy=>mem_singleton_iff.1 hy ▸ hPh x (mem_insert _ _)) H) z]
    exact ⟨ih hPh' (fun y hy=>hSingle y (mem_insert_of_mem _ hy)),hSingle x (mem_insert _ _)⟩

/-- The exact full preimage of a complete old-star set; no
unmarked preimage rays are dropped. -/
theorem actual_old_cuts_full_preimage {d:ℕ}(hd:2≤d){c:ℂ}
    (hc:c∈multibrotSet d)(X:Set ℂ)(n:ℕ):
    ((criticalIter d c)^[n])⁻¹' (oldCuts d hd c X)=
      oldCuts d hd c (((criticalIter d c)^[n])⁻¹'X):=by
  let F:=((criticalIter d c)^[n])
  have hOne(x:ℂ):F⁻¹' (star d hd c x)=oldCuts d hd c (F⁻¹'{x}):=by
    rw [←complete_landed_family_eq_star hd c x]
    rw [completeRaySet_preimage_exact hd hc (A:=GeneralMultibrot.ActualSatellitePortraitCard.actualLandedPhases d hd c x) (fun _ hu=>hu.1) n,
      actual_pulled_portrait_cut_eq_stars hd hc n]
    <;> rfl
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,hS⟩:=mem_iUnion₂.1 hz
    have h:z∈F⁻¹' (star d hd c x):=hS
    rw[hOne x] at h
    obtain ⟨v,hv,hV⟩:=mem_iUnion₂.1 h
    have hvX:F v∈X:=by
      have he:F v=x:=mem_singleton_iff.1 hv
      rw[he];exact hx
    exact mem_iUnion₂.2 ⟨v,hvX,hV⟩
  · intro hz
    obtain ⟨v,hv,hS⟩:=mem_iUnion₂.1 hz
    have h:z∈oldCuts d hd c (F⁻¹'{F v}):=mem_iUnion₂.2 ⟨v,rfl,hS⟩
    rw[←hOne (F v)] at h
    exact mem_iUnion₂.2 ⟨F v,hv,h⟩

theorem actual_old_truncated_cuts_full_preimage {d:ℕ}(hd:2≤d){c:ℂ}
    (hc:c∈multibrotSet d)(X:Set ℂ)(n:ℕ)(H:ℝ):
    ((criticalIter d c)^[n])⁻¹' (truncatedCuts d hd c X H)=
      truncatedCuts d hd c (((criticalIter d c)^[n])⁻¹'X) (H/(d:ℝ)^n):=by
  unfold truncatedCuts
  rw [preimage_union,actual_old_cuts_full_preimage hd hc]
  congr 1
  ext z
  have hd':0<(d:ℝ)^n:=by positivity
  change H≤greenPotential d c (((criticalIter d c)^[n]) z)↔H/(d:ℝ)^n≤greenPotential d c z
  rw [greenPotential_iterate d hd,div_le_iff₀ hd',mul_comm]

/-- If the chosen point returns into an actual old host,
its actual full inverse host component equals its actual
finite preperiodic puzzle cell. -/
theorem actual_inverse_host_is_full_cut_cell {d:ℕ}(hd:2≤d){c z a:ℂ}
    (hc:c∈multibrotSet d)(X:Set ℂ)(n:ℕ)(H:ℝ)
    (hz:((criticalIter d c)^[n]) z∈cell d hd c X H a):
    connectedComponentIn (((criticalIter d c)^[n])⁻¹' (cell d hd c X H a)) z=
      cell d hd c (((criticalIter d c)^[n])⁻¹'X) (H/(d:ℝ)^n) z:=by
  let F:=((criticalIter d c)^[n])
  let W:=(truncatedCuts d hd c X H)ᶜ
  let U:=cell d hd c X H a
  let C:=connectedComponentIn (F⁻¹'W) z
  have hU:U⊆W:=connectedComponentIn_subset _ _
  have hC:C⊆F⁻¹'W:=connectedComponentIn_subset _ _
  have hEq:U=connectedComponentIn W (F z):=connectedComponentIn_eq hz
  have hSub:C⊆F⁻¹'U:=by
    intro w hw
    rw [hEq]
    have hzC:z∈C:=mem_connectedComponentIn (show z∈F⁻¹'W from hU hz)
    have hPre:IsPreconnected (F '' C):=isPreconnected_connectedComponentIn.image F (return_continuous d c n).continuousOn
    have hImage:F '' C⊆W:=by
      rintro _ ⟨u,hu,rfl⟩
      exact hC hu
    exact hPre.subset_connectedComponentIn (mem_image_of_mem F hzC) hImage (mem_image_of_mem F hw)
  have hA:connectedComponentIn (F⁻¹'U) z⊆C:=connectedComponentIn_mono z (preimage_mono hU)
  have hB:C⊆connectedComponentIn (F⁻¹'U) z:=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (show z∈F⁻¹'W from hU hz)) hSub
  have hCut:F⁻¹'W=(truncatedCuts d hd c (F⁻¹'X) (H/(d:ℝ)^n))ᶜ:=by
    change F⁻¹' (truncatedCuts d hd c X H)ᶜ=_
    rw [preimage_compl,actual_old_truncated_cuts_full_preimage hd hc]
  rw [←show C=cell d hd c (F⁻¹'X) (H/(d:ℝ)^n) z from by unfold C;rw [hCut];rfl]
  exact hA.antisymm hB

end GeneralMultibrot.ActualALCompletePreimageCutCells
