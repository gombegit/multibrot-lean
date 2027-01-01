/-
A physical raw region lying below a genuine equipotential retains the
same strict upper height after actual filling. This makes the high
reference path endpoint lie outside every backward return source.
-/
module
public import GeneralMultibrot.ActualRawSectorTarget
public import GeneralMultibrot.ActualSectorSimplyConnected
@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualSectorSimplyConnected
open GeneralMultibrot.ActualFilledTargetPullback
namespace GeneralMultibrot.ActualRawTargetCap

set_option maxHeartbeats 1000000

/-- Actual positive closed Green superlevel is preconnected: it is the
    physical image of the entire closed upper strip, above the actual
    connected Julia filled set. -/
theorem actual_closed_cap_preconnected {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {cap : ℝ} (hcap : 0<cap) :
    IsPreconnected {z : ℂ | cap≤greenPotential d c z} := by
  have he : {z : ℂ | cap≤greenPotential d c z} =
      physicalStrip hd c '' (Ici cap ×ˢ univ) := by
    ext z; constructor
    · intro hz
      have hz' : 0<greenPotential d c z := hcap.trans_le hz
      obtain ⟨q,_,hq,hqz⟩ := physicalStrip_onto hd hc hz'
      exact ⟨q,⟨hq.symm ▸ hz,trivial⟩,hqz⟩
    · rintro ⟨q,hq,rfl⟩
      change cap≤greenPotential d c (physicalStrip hd c q)
      rw [physicalStrip_green hd hc (hcap.trans_le hq.1)]
      exact hq.1
  rw [he]
  exact (isPreconnected_Ici.prod isPreconnected_univ).image _
    ((continuousOn_physicalStrip hd hc).mono (fun _ h=>hcap.trans_le h.1))

theorem actual_closed_cap_unbounded {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {cap : ℝ} (hcap : 0<cap) :
    ¬ Bornology.IsBounded {z : ℂ | cap≤greenPotential d c z} := by
  intro h
  obtain ⟨R,hR⟩ := h.exists_norm_le
  have hg : Continuous (fun z : ℂ => greenPotential d c z) :=
    (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  obtain ⟨B,hB⟩ := ((isCompact_closedBall (0:ℂ) R).image hg).isBounded.exists_norm_le
  let t := max cap (|B|+1)
  have ht : 0<t := hcap.trans_le (le_max_left _ _)
  let z := physicalStrip hd c (t,0)
  have hz : cap≤greenPotential d c z := by
    change cap≤greenPotential d c (physicalStrip hd c (t,0))
    rw [physicalStrip_green hd hc ht]; exact le_max_left _ _
  have hzR : z∈closedBall (0:ℂ) R := mem_closedBall_zero_iff.mpr (hR z hz)
  have he := hB _ ⟨z,hzR,rfl⟩
  change ‖greenPotential d c (physicalStrip hd c (t,0))‖≤B at he
  rw [physicalStrip_green hd hc ht,Real.norm_of_nonneg ht.le] at he
  exact (not_le_of_gt (by dsimp [t]; linarith [le_abs_self B,le_max_right cap (|B|+1)])) he

/-- Filling a genuine raw target entirely below an equipotential cannot
    create a point on its cap or above it. -/
theorem actual_filled_target_below_cap {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {cap : ℝ} (hcap : 0<cap)
    {D N : Set ℂ} {q : ℂ} {ρ : ℝ} (h : RawFill D N q ρ)
    (hD : D⊆{z : ℂ | greenPotential d c z<cap}) :
    target N q ⊆ {z : ℂ | greenPotential d c z<cap} := by
  let E : Set ℂ := {z : ℂ | cap≤greenPotential d c z}
  have hED : E⊆Dᶜ := fun z hz hzD =>
    not_le_of_gt (show greenPotential d c z<cap from hD hzD) hz
  obtain ⟨z,hz,hzNorm⟩ : ∃ z∈E,ρ≤‖z‖ := by
    by_contra! h
    exact actual_closed_cap_unbounded hd hc hcap
      (isBounded_iff_forall_norm_le.mpr ⟨ρ,fun z hz=>(h z hz).le⟩)
  have hEN : E⊆N := h.outside_maximal (actual_closed_cap_preconnected hd hc hcap)
    hED ⟨z,hz,h.outsideDisk z hzNorm⟩
  intro z hz
  change greenPotential d c z<cap
  exact lt_of_not_ge (fun hge => connectedComponentIn_subset _ _ hz (hEN hge))

/-- The actual geometric raw sector/tube/disk region lies below its
    cap when the landing disk does. -/
theorem actual_raw_region_below_cap {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {A B cap s ε ρ : ℝ} {q : ℂ}
    (hs : 0<s) (hball : ball q ρ⊆{z : ℂ | greenPotential d c z<cap}) :
    rawRegion hd c A B cap s ε ρ q ⊆ {z : ℂ | greenPotential d c z<cap} := by
  have htube (a : ℝ) : openTube hd c a s cap ε⊆{z : ℂ | greenPotential d c z<cap} := by
    rintro _ ⟨q,hq,rfl⟩
    change greenPotential d c (physicalStrip hd c q)<cap
    rw [physicalStrip_green hd hc (hs.trans hq.1.1)]
    exact hq.1.2
  exact union_subset (union_subset (union_subset inter_subset_right (htube A)) (htube B)) hball

end GeneralMultibrot.ActualRawTargetCap
