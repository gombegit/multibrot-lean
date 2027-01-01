module

public import GeneralMultibrot.CenterContactChain

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterContactChain GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.FatouComponentCover

namespace GeneralMultibrot.CenterPhaseNoCycle

set_option maxHeartbeats 1000000

/-- A cycle of actual charted Fatou phases with distinct successive
physical contact marks is impossible. In particular, an alternating
simple cycle of the phase/contact bipartite incidence graph cannot
occur. Only the base phase must differ from each of the other phases;
the intermediate phases need not be pairwise distinct. -/
theorem no_actual_closed_phase_cycle {d n : ℕ} (hd : 2≤d) (hn : 2≤n)
    {c : ℂ} (z a : ℕ→ℂ)
    (hchart : ∀ j<n,Nonempty (ClosedPhaseChart (fatouComponent d c (z j)) (z j)))
    (hne : ∀ j,0<j→j<n→fatouComponent d c (z j)≠fatouComponent d c (z 0))
    (ha : ∀ j<n,a j∈closure (fatouComponent d c (z j)) ∧
      a (j+1)∈closure (fatouComponent d c (z j)))
    (hclose : a n=a 0) (hdist : a 0≠a 1) : False := by
  obtain ⟨G⟩ := hchart 0 (by omega)
  have h := no_actual_fatou_contact_chain hd (n:=n-1) (by omega : 0<n-1) G
    (fun j=>z (j+1)) (fun j=>a (j+1))
    (fun j hj=>hchart (j+1) (by omega))
    (fun j hj=>hne (j+1) (by omega) (by omega))
    (fun j hj=>ha (j+1) (by omega))
    (by simpa using (ha 0 (by omega)).2)
    (by rw [Nat.sub_add_cancel (by omega : 1≤n),hclose]; exact (ha 0 (by omega)).1)
  rw [Nat.sub_add_cancel (by omega : 1≤n),hclose] at h
  exact hdist h.symm

/-- Actual periodic phase/contact incidence has no simple alternating
cycle, in an explicit finite-list formulation for all degrees. -/
theorem center_phase_contact_no_cycle {d p n : ℕ} (hd : 2≤d) (hn : 2≤n)
    {c : ℂ} (hc : IsCenter d c p) (i : ℕ→Fin p) (a : ℕ→ℂ)
    (hne : ∀ j,0<j→j<n→i j≠i 0)
    (ha : ∀ j<n,a j∈closure (fatouComponent d c ((criticalIter d c)^[↑(i j)] 0)) ∧
      a (j+1)∈closure (fatouComponent d c ((criticalIter d c)^[↑(i j)] 0)))
    (hclose : a n=a 0) (hdist : a 0≠a 1) : False := by
  apply no_actual_closed_phase_cycle hd hn
    (fun j=>(criticalIter d c)^[↑(i j)] 0) a
  · intro j _
    exact actual_center_all_phase_charts hd hc _ (i j).isLt
  · intro j hj hj'
    exact center_actual_phase_distinct hd hc (i j).isLt (i 0).isLt
      (fun he=>hne j hj hj' (Fin.ext he))
  · exact ha
  · exact hclose
  · exact hdist

end GeneralMultibrot.CenterPhaseNoCycle
