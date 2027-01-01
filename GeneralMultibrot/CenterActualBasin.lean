module

public import GeneralMultibrot.CenterDynamicalLC
public import GeneralMultibrot.FatouComponentCover

@[expose] public section

open Set Filter Topology Metric Function Complex
open GeneralMultibrot.CenterDynamicalLC GeneralMultibrot.FinitePostcriticalDynamics
open GeneralMultibrot.FatouComponentCover

namespace GeneralMultibrot.CenterActualBasin

set_option maxHeartbeats 1000000

/-- Every actual interior point of a center's filled Julia set enters
the actual critical-cycle immediate basin. The proof is a direct
application of the already verified actual finite-postcritical
no-limit theorem; no assumption of Fatou attraction is introduced. -/
theorem center_actual_to_basin {d p : ℕ} (hd : 2≤d) {c w : ℂ}
    (hc : IsCenter d c p) (hw : w∈interior (filledJuliaSet d c)) :
    ∃ n j : ℕ,j<p ∧ (criticalIter d c)^[n] w∈
      fatouComponent d c ((criticalIter d c)^[j] 0) := by
  obtain ⟨hFin,hPO,hMc⟩ := center_finite_interiority hd hc
  let B := range (fun j : ℕ=>criticalOrbit d c j)
  let U := ⋃ j : ℕ,fatouComponent d c ((criticalIter d c)^[j] 0)
  have hU : IsOpen U := isOpen_iUnion fun j=>fatouComponent_isOpen d c _
  have hBU : B⊆U := by
    rintro _ ⟨j,rfl⟩
    exact mem_iUnion.2 ⟨j,mem_connectedComponentIn (hPO j)⟩
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.1 isOpen_interior w hw
  have hev := eventually_near_finite_postcritical hd (B:=B) hFin
    (fun j _=>⟨j,rfl⟩) hr (hsub.trans interior_subset) hU hBU
  obtain ⟨n,hn⟩ := hev.exists
  obtain ⟨j,hj⟩ := mem_iUnion.1 hn
  have hp := hc.periodic.1
  have hfix : orbitPoint d c 0 p=0 := hc.periodic.2
  have hper : ∀ k : ℕ,orbitPoint d c 0 (p*k)=0 := by
    intro k
    unfold orbitPoint
    rw [iterate_mul]
    exact Function.iterate_fixed hfix k
  have hjEq : (criticalIter d c)^[j] 0=(criticalIter d c)^[j%p] 0 := by
    change orbitPoint d c 0 j=orbitPoint d c 0 (j%p)
    nth_rw 1 [←Nat.mod_add_div j p]
    rw [orbitPoint_add,hper]
  exact ⟨n,j%p,Nat.mod_lt j hp,hjEq ▸ hj⟩

/-- Every actual Fatou component at a center maps onto one of the
finite periodic phase components under an actual finite iterate. -/
theorem center_fatou_component_eventually_phase {d p : ℕ} (hd : 2≤d) {c w : ℂ}
    (hc : IsCenter d c p) (hw : w∈interior (filledJuliaSet d c)) :
    ∃ n j : ℕ,j<p ∧ (criticalIter d c)^[n] '' fatouComponent d c w=
      fatouComponent d c ((criticalIter d c)^[j] 0) := by
  obtain ⟨n,j,hj,hn⟩ := center_actual_to_basin hd hc hw
  refine ⟨n,j,hj,?_⟩
  rw [iterate_image_fatouComponent hd hw]
  exact (connectedComponentIn_eq hn).symm

end GeneralMultibrot.CenterActualBasin
