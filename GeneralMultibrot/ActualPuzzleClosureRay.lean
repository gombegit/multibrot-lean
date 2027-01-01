/-
If the closure of an actual puzzle component containing a filled
point meets a genuine marked external ray, then the closure also
contains that ray's true landing. A continuous actual radial
retraction supplies the proof; no local connectivity of Julia
boundary is assumed.
-/
module
public import GeneralMultibrot.ActualRelativeFirstKingdom

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualPuzzleHeightIndependence GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualRationalFibers
namespace GeneralMultibrot.ActualPuzzleClosureRay
set_option maxHeartbeats 3200000

/-- Actual radial truncation below h<R preserves every genuine slit
puzzle region at cap R. -/
theorem actual_radial_cut_preserves_puzzle_region {d:ℕ} (hd:2≤d) {c:ℂ} (hc:c∈multibrotSet d)
    {A:Set ℂ} (hU:∀u∈A,‖u‖=1) {R h:ℝ} (hh:0<h) (hhR:h<R)
    {F:ℂ→ℂ} (hFid:∀z,greenPotential d c z≤h→F z=z)
    (hFcut:∀z,h≤greenPotential d c z→F z=rayPt (fun p=>globalChi d hd p.1 p.2) c (actualExternalPhase hd c z) h):
    MapsTo F (puzzleRegion hd c A R) (puzzleRegion hd c A R):=by
  intro z hz
  by_cases hzH:greenPotential d c z≤h
  · rw [hFid z hzH];exact hz
  · have hp:0<greenPotential d c z:=hh.trans (lt_of_not_ge hzH)
    have hNorm:=actualExternalPhase_norm hd hc hp
    have hEq:=hFcut z (lt_of_not_ge hzH).le
    rw [hEq]
    refine ⟨?_,?_⟩
    · change greenPotential d c (rayPt _ c (actualExternalPhase hd c z) h)<R
      rw [ray_green hd (globalChart d hd) hc hNorm hh]
      exact hhR
    · rintro ⟨u,hu,⟨t,ht,he⟩|hLand⟩
      · have hPhase:=congrArg (actualExternalPhase hd c) he
        rw [actualExternalPhase_ray hd hc (hU u hu) ht,actualExternalPhase_ray hd hc hNorm hh] at hPhase
        have hzEq:=actualExternalPhase_recovers hd hc hp
        rw [←hPhase] at hzEq
        exact hz.2 ⟨u,hu,Or.inl ⟨greenPotential d c z,hp,hzEq⟩⟩
      · have hk:rayPt (fun p=>globalChi d hd p.1 p.2) c (actualExternalPhase hd c z) h∈filledJuliaSet d c:=
          (isClosed_filledJuliaSet hd c).frontier_subset (landing_mem_boundary hd (globalChart d hd) hc (hU u hu) hLand)
        exact ray_not_mem_filledJulia hd (globalChart d hd) hc hNorm hh hk

theorem actual_puzzle_component_closure_ray_landing {d:ℕ} (hd:2≤d) {c x u b:ℂ}
    (hc:c∈multibrotSet d) {A:Set ℂ} (hU:∀v∈A,‖v‖=1)
    {R:ℝ} (hR:0<R) (hx:x∈filledJuliaSet d c)
    (hu:‖u‖=1) (hLand:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 b))
    {s:ℝ} (hs:0<s)
    (hMeet:rayPt (fun p=>globalChi d hd p.1 p.2) c u s∈
      closure (connectedComponentIn (puzzleRegion hd c A R) x)) :
    b∈closure (connectedComponentIn (puzzleRegion hd c A R) x):=by
  let χ:=fun p : ℂ × ℂ =>globalChi d hd p.1 p.2
  let V:=connectedComponentIn (puzzleRegion hd c A R) x
  have hVne:V.Nonempty:=(show (closure V).Nonempty from ⟨_,hMeet⟩).of_closure
  have hxV:x∈V:=mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp hVne)
  have hNear(t:ℝ)(ht:0<t)(htM:t<min s R):rayPt χ c u t∈closure V:=by
    obtain ⟨F,hFc,hFid,hFcut⟩:=exists_actual_radial_cut hd hc ht
    have hMap:=actual_radial_cut_preserves_puzzle_region hd hc hU ht (htM.trans_le (min_le_right _ _)) hFid hFcut
    have hImg:F '' V⊆V:=by
      have hxF:F x=x:=hFid x (by rw [greenPotential_zero_of_mem_filled hd hx];exact ht.le)
      exact (isPreconnected_connectedComponentIn.image _ hFc.continuousOn).subset_connectedComponentIn
        ⟨x,hxV,hxF⟩ (image_subset_iff.mpr (fun z hz=>hMap (connectedComponentIn_subset _ _ hz)))
    have hIn:=image_closure_subset_closure_image hFc (s:=V) (mem_image_of_mem F hMeet)
    have hIn':F (rayPt χ c u s)∈closure V:=closure_mono hImg hIn
    have hF:=hFcut (rayPt χ c u s) (by rw [ray_green hd (globalChart d hd) hc hu hs];exact htM.le.trans (min_le_left _ _))
    rw [actualExternalPhase_ray hd hc hu hs] at hF
    rwa [hF] at hIn'
  have hEv:∀ᶠ t in 𝓝[>] (0:ℝ),rayPt χ c u t∈closure V:=by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hs hR)] with t ht
    exact hNear t ht.1 ht.2
  exact isClosed_closure.mem_of_tendsto hLand hEv

end GeneralMultibrot.ActualPuzzleClosureRay
