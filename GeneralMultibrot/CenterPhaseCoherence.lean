/-
SPDX-License-Identifier: Apache-2.0
Coherent physical charts around the exact superattracting cycle,
including the degree-d critical first step and all noncritical sheets.
-/
module
public import GeneralMultibrot.CenterPhaseJordan

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.CenterBasinJordan
open GeneralMultibrot.CenterPhaseJordan GeneralMultibrot.FatouComponentCover

namespace GeneralMultibrot.CenterPhaseCoherence
noncomputable section
set_option maxHeartbeats 4000000

/-- Transport a physical chart along equality of center points, with
its entire chart map unchanged. -/
def transport_phase_chart {d : ℕ} {c z z' : ℂ} (he : z=z')
    (C : ClosedPhaseChart (fatouComponent d c z) z) : ClosedPhaseChart (fatouComponent d c z') z' := by
  subst z';exact C

@[simp] theorem transport_phase_chart_H {d : ℕ} {c z z' : ℂ} (he : z=z')
    (C : ClosedPhaseChart (fatouComponent d c z) z) : (transport_phase_chart he C).H=C.H := by
  subst z';rfl

/-- Choose all phase charts backwards together, preserving the
precise sheet equation at every noncritical step on the closed disk.
The final phase p is identified with the critical phase 0. -/
theorem coherent_noncritical_charts {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hp : 0<p) (hPer : (criticalIter d c)^[p] 0=0)
    (hExact : ∀ j,0<j→j<p→(criticalIter d c)^[j] 0≠0)
    (G : ClosedPhaseChart (fatouComponent d c 0) 0) :
    ∃ H : ℕ→ℂ→ℂ,H p=G.H ∧
      (∀ j∈Icc 1 p,∃ C : ClosedPhaseChart (fatouComponent d c ((criticalIter d c)^[j] 0))
        ((criticalIter d c)^[j] 0),H j=C.H) ∧
      ∀ j∈Ico 1 p,∀ w∈closedBall (0:ℂ) 1,criticalIter d c (H j w)=H (j+1) w := by
  classical
  let F := criticalIter d c
  have hcInt : c∈interior (filledJuliaSet d c) := by
    simpa [criticalOrbit,orbitPoint,criticalIter,zero_pow (by omega : d≠0)] using center_orbit_interior hd hp hPer 1
  have hRev : ∀ k<p,∃ H : ℕ→ℂ→ℂ,H p=G.H ∧
      (∀ j∈Icc (p-k) p,∃ C : ClosedPhaseChart (fatouComponent d c (F^[j] 0)) (F^[j] 0),H j=C.H) ∧
      ∀ j∈Ico (p-k) p,∀ w∈closedBall (0:ℂ) 1,F (H j w)=H (j+1) w := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _=>G.H,rfl,?_,?_⟩
      · intro j hj
        have he : j=p := by rw [Nat.sub_zero] at hj;exact le_antisymm hj.2 hj.1
        subst j
        exact ⟨transport_phase_chart hPer.symm G,(transport_phase_chart_H hPer.symm G).symm⟩
      · intro j hj
        have he : p≤j ∧ j<p := by simpa using hj
        omega
    | succ k ih =>
      intro hk
      obtain ⟨H,hHp,hHchart,hHstep⟩ := ih (by omega)
      let j := p-(k+1)
      have hj0 : 0<j := by dsimp [j];omega
      have hjp : j<p := by dsimp [j];omega
      have hNext : F (F^[j] 0)=F^[j+1] 0 := (iterate_succ_apply' F j 0).symm
      obtain ⟨C,hC⟩ := hHchart (j+1) ⟨by dsimp [j];omega,by omega⟩
      have hI : F^[j] 0∈interior (filledJuliaSet d c) := center_orbit_interior hd hp hPer j
      have hNon := center_phase_noncritical hd hp hPer hExact hj0 hjp
      -- Maintain the exact center point and its chart as a dependent pair.
      let C' : ClosedPhaseChart (fatouComponent d c (F (F^[j] 0))) (F (F^[j] 0)) := transport_phase_chart hNext.symm C
      have hC' : C'.H=C.H := transport_phase_chart_H hNext.symm C
      obtain ⟨B,hB⟩ := noncritical_closed_phase_preimage_marked hd hcInt hI hNon C'
      let H' := Function.update H j B.H
      have hSame : ∀ i>j,H' i=H i := fun i hi=>Function.update_of_ne (ne_of_gt hi) _ _
      have hAt : H' j=B.H := Function.update_self _ _ _
      refine ⟨H', (hSame p hjp).trans hHp,?_,?_⟩
      · intro i hi
        have hij : j ≤ i := hi.1
        rcases eq_or_lt_of_le hij with he|he
        · subst i;exact ⟨B,hAt⟩
        · obtain ⟨D,hD⟩ := hHchart i ⟨by dsimp [j] at he;omega,hi.2⟩
          exact ⟨D,(hSame i he).trans hD⟩
      · intro i hi w hw
        have hij : j ≤ i := hi.1
        rcases eq_or_lt_of_le hij with he|he
        · subst i
          rw [hAt,hSame (j+1) (by omega),hC,←hC']
          exact hB w hw
        · rw [hSame i he,hSame (i+1) (by omega)]
          exact hHstep i ⟨by dsimp [j] at he;omega,hi.2⟩ w hw
  obtain ⟨H,hHp,hHchart,hHstep⟩ := hRev (p-1) (by omega)
  rw [show p-(p-1)=1 by omega] at hHchart hHstep
  exact ⟨H,hHp,hHchart,hHstep⟩

end
end GeneralMultibrot.CenterPhaseCoherence
