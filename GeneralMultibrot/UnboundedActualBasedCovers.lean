/-
Private GeneralMultibrot research development.
Actual based universal disk family over a genuine periodic old-vertex
orbit, chosen by residues so equality is literal period p.
-/
module
public import GeneralMultibrot.UnboundedActualCenterSeparation
public import GeneralMultibrot.UnboundedPlaneCover
public import GeneralMultibrot.UnboundedCenterGeometry
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualBasedCovers
open UnboundedCuspTheory (Univ CuspDegree)
open UnboundedActualCenterWind UnboundedActualCenterSeparation
open UnboundedCenterGeometry.Data (per_congr)
set_option maxHeartbeats 1000000

theorem actual_periodic_based_covers {d n p : ℕ} (hd : 2≤d) (hn : 2≤n) (hp : 0<p)
    {c : ℂ} (hc : IsCenter d c n) {v : ℤ→ℂ}
    (hv : ∀ i,v i∉centerMarks d c) (hPer : ∀ i,v (i+p)=v i) :
    ∃ P : ℤ→ℂ→ℂ,(∀ i,Univ (centerMarks d c)ᶜ (P i)) ∧
      (∀ i,P i 0=v i) ∧ ∀ i,P (i+p)=P i := by
  letI : CuspDegree := ⟨d,hd⟩
  have hX : IsOpen (centerMarks d c)ᶜ := (centerMarks_finite hc).isClosed.isOpen_compl
  obtain ⟨u,hu,w,hw,huw⟩ := centerMarks_nontrivial hd hc hn
  have hExist : ∀ i : ℤ,∃ P : ℂ→ℂ,Univ (centerMarks d c)ᶜ P ∧ P 0=v i := by
    intro i
    obtain ⟨P,hP,hP0⟩ := UnboundedPlaneCover.actual_plane_diskcover hX
      (by simpa using hu) (by simpa using hw) huw (hv i)
    exact ⟨P,⟨hP.diff,hP.maps,hP.der,hP.lift⟩,hP0⟩
  choose P hP hP0 using hExist
  let Q := fun i : ℤ=>P (i%(p:ℤ))
  have hvMod : ∀ i : ℤ,v (i%p)=v i := by
    intro i
    exact per_congr hPer (i:=i) (j:=i%p) (by rw [←dvd_neg,neg_sub];exact Int.dvd_self_sub_emod)
  refine ⟨Q,fun i=>hP _,fun i=>by unfold Q;rw [hP0,hvMod],?_⟩
  intro i
  unfold Q
  rw [Int.add_emod,Int.emod_self,add_zero,Int.emod_emod]

end GeneralMultibrot.UnboundedActualBasedCovers
