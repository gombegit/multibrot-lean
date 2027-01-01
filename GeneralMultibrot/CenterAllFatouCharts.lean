/-
SPDX-License-Identifier: Apache-2.0
Genuine charted Fatou components at any unicritical center, not just
its periodic phase components. Actual eventual-basin entry and
noncritical closed-disk lifting provide the entire marked chart.
-/
module
public import GeneralMultibrot.CenterPhaseCoherence
public import GeneralMultibrot.CenterActualBasin
public import GeneralMultibrot.PrimitiveRegulatedCore

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPhaseJordan GeneralMultibrot.CenterPhaseCoherence
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.CenterActualBasin
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.PrimitiveRegulatedCore

namespace GeneralMultibrot.CenterAllFatouCharts
noncomputable section
set_option maxHeartbeats 4000000

/-- Lift the closed-disk chart backwards along the actual noncritical
itinerary of a marked center preimage. No boundary regularity of the
preimage component is assumed. -/
theorem noncritical_closed_chart_iterate {d m : ℕ} (hd : 2≤d) {c w : ℂ}
    (hcInt : c∈interior (filledJuliaSet d c)) (hw : w∈interior (filledJuliaSet d c))
    (hAvoid : ∀ i<m,0∉fatouComponent d c ((criticalIter d c)^[i] w))
    (G : ClosedPhaseChart (fatouComponent d c ((criticalIter d c)^[m] w))
      ((criticalIter d c)^[m] w)) :
    ∃ H : ClosedPhaseChart (fatouComponent d c w) w,∀ u∈closedBall (0:ℂ) 1,
      (criticalIter d c)^[m] (H.H u)=G.H u := by
  induction m generalizing w with
  | zero => exact ⟨G,by simp⟩
  | succ m ih =>
    let F := criticalIter d c
    have hw' : F w∈interior (filledJuliaSet d c) := by
      change F w∈interior (filledJuliaSet d c)
      rwa [←preimage_interior_filled hd c] at hw
    have hAvoid' : ∀ i<m,0∉fatouComponent d c (F^[i] (F w)) := by
      intro i hi
      rw [←iterate_succ_apply]
      exact hAvoid (i+1) (by omega)
    have he : F^[m+1] w=F^[m] (F w) := iterate_succ_apply F m w
    let G' := transport_phase_chart he G
    obtain ⟨H',hH'⟩ := ih hw' hAvoid' G'
    have hAvoid0 : 0∉fatouComponent d c w := by simpa using hAvoid 0 (by omega)
    obtain ⟨H,hH⟩ := noncritical_closed_phase_preimage_marked hd hcInt hw hAvoid0 H'
    refine ⟨H,fun u hu=>?_⟩
    rw [iterate_succ_apply,hH u hu,hH' u hu]
    rw [show G'.H=G.H from transport_phase_chart_H he G]

/-- Transport chart along equality of physical components without
changing the complete chart map. -/
def transport_chart_set {V W : Set ℂ} {w : ℂ} (h : V=W) (G : ClosedPhaseChart V w) : ClosedPhaseChart W w := by
  subst W;exact G

@[simp] theorem transport_chart_set_H {V W : Set ℂ} {w : ℂ} (h : V=W) (G : ClosedPhaseChart V w) :
    (transport_chart_set h G).H=G.H := by subst W;rfl

/-- Every physical Fatou component has a minimal entry level into the
periodic cycle, and the chosen physical closed-disk chart is a genuine
inverse of a prescribed chart at its entry phase. -/
theorem actual_first_entry_chart {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : IsCenter d c p)
    (P : ∀ j:Fin p,ClosedPhaseChart (fatouComponent d c ((criticalIter d c)^[j.val] 0))
      ((criticalIter d c)^[j.val] 0))
    {V : Set ℂ} (hV : Comp (filledJuliaSet d c) V) :
    ∃ (m : ℕ) (j : Fin p) (w : ℂ) (H : ClosedPhaseChart V w),
      (criticalIter d c)^[m] '' V=fatouComponent d c ((criticalIter d c)^[j.val] 0) ∧
      (∀ k<m,∀ i:Fin p,(criticalIter d c)^[k] '' V≠fatouComponent d c ((criticalIter d c)^[i.val] 0)) ∧
      ∀ u∈closedBall (0:ℂ) 1,(criticalIter d c)^[m] (H.H u)=(P j).H u := by
  classical
  obtain ⟨z,hz,rfl⟩ := hV
  let U := fatouComponent d c z
  let F := criticalIter d c
  let Hit := fun n : ℕ=>∃ j:Fin p,F^[n] '' U=fatouComponent d c (F^[j.val] 0)
  have hHit : ∃ n,Hit n := by
    obtain ⟨n,j,hj,hEq⟩ := center_fatou_component_eventually_phase hd hc hz
    exact ⟨n,⟨j,hj⟩,hEq⟩
  let m := Nat.find hHit
  obtain ⟨j,hj⟩ := Nat.find_spec hHit
  have hMin : ∀ k<m,∀ i:Fin p,F^[k] '' U≠fatouComponent d c (F^[i.val] 0) := by
    intro k hk i he
    exact Nat.find_min hHit hk ⟨i,he⟩
  have hp := hc.periodic.1
  have hPer : F^[p] 0=0 := hc.periodic.2
  have hCJ : F^[j.val] 0∈fatouComponent d c (F^[j.val] 0) := mem_connectedComponentIn
    (center_orbit_interior hd hp hPer j.val)
  obtain ⟨w,hw,hwe⟩ : F^[j.val] 0∈F^[m] '' U := hj.symm ▸ hCJ
  have hwInt : w∈interior (filledJuliaSet d c) := connectedComponentIn_subset _ _ hw
  have hwU : fatouComponent d c w=U := (connectedComponentIn_eq hw).symm
  have hAvoid : ∀ i<m,0∉fatouComponent d c (F^[i] w) := by
    intro i hi h0
    have he : fatouComponent d c (F^[i] w)=fatouComponent d c 0 := connectedComponentIn_eq h0
    apply hMin i hi ⟨0,hp⟩
    rw [←hwU,iterate_image_fatouComponent hd hwInt,he]
    simp
  have hcInt : c∈interior (filledJuliaSet d c) := by
    simpa [F,criticalOrbit,orbitPoint,criticalIter,zero_pow (by omega : d≠0)] using center_orbit_interior hd hp hPer 1
  let G := transport_phase_chart hwe.symm (P j)
  obtain ⟨H,hH⟩ := noncritical_closed_chart_iterate hd hcInt hwInt hAvoid G
  let H' : ClosedPhaseChart U w := transport_chart_set hwU H
  have hEq : H'.H=H.H := transport_chart_set_H hwU H
  refine ⟨m,j,w,H',hj,hMin,fun u hu=>?_⟩
  rw [hEq,hH u hu,show G.H=(P j).H from transport_phase_chart_H hwe.symm (P j)]

end
end GeneralMultibrot.CenterAllFatouCharts
