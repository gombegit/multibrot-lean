/-
Arbitrarily large actual disjoint phase disks when the normalized
postcritical monodromy disk expands. Adapted from the local phase
unit disk proof, preserving the true isolation geometry.
-/
module
public import GeneralMultibrot.UnboundedLargeIsolationTransport

@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
namespace GeneralMultibrot.UnboundedLargeIsolationTransport
open GeneralMultibrot.Levin GeneralMultibrot.UnboundedLargeIsolationResidues
open UnboundedLargeIsolationReturn UnboundedLargeIsolationModel UnboundedChartDistortion GeneralMultibrot.ActualShortestPortraitSector
set_option maxHeartbeats 1000000
theorem phase_scaled_ball_covered {d p i : ℕ} {c z : ℂ} {T S : ℝ} (hS : 1≤S) (hT : 4*S≤T)
    (hz : z≠0) (hi : i≤p-1) (hG : LargeIsolationGeometry d p c z T) :
    0 < isoUnit d c z i ∧
      ball (orbitPoint d c z (i+1)) (S*isoUnit d c z i)⊆
        isolationBranch d c z i '' ball (0:ℂ) T := by
  have hTp : 0<T := by linarith
  have ha : DifferentiableOn ℂ (isolationBranch d c z i) (ball (0:ℂ) T) :=
    fun v hv=>(isolationBranch_analytic d c z i v).differentiableAt.differentiableWithinAt
  have hj := isolationBranch_inj hz hi hG.injective
  have hD : isolationSlope d c z i≠0 := ProperExterior.deriv_ne_zero_of_injOn
    isOpen_ball ha hj (mem_ball_self hTp)
  have hs : 0 < isoUnit d c z i := norm_pos_iff.2 hD
  have hh := KoebeQuarter.quarter' hTp ha hj
  rw [isolationBranch_zero] at hh
  refine ⟨hs,?_⟩
  apply Subset.trans _ hh
  apply ball_subset_ball
  change S*isoUnit d c z i≤T*isoUnit d c z i/4
  nlinarith

/-- Actual unit disks at distinct phases of an isolated cycle are
disjoint. At proper postcritical phases this follows from the
true prefix spacing, and at its critical phase from the actual
origin exclusion and exact last-phase slope. -/
theorem actual_phase_scaled_units_disjoint {d p : ℕ} (hd : 2≤d) {c z : ℂ}
    (hp : ExactPeriodicPoint d c z p) (hz : z≠0) (hm : ‖cycleMultiplier d c z p‖≤2)
    {T S : ℝ} (hS : 1≤S) (hT : 4*S≤T) (hG : LargeIsolationGeometry d p c z T) :
    ∀ i≤p-1,∀ j≤p-1,i≠j→Disjoint
      (ball (orbitPoint d c z (i+1)) (S*isoUnit d c z i))
      (ball (orbitPoint d c z (j+1)) (S*isoUnit d c z j)) := by
  have hp0 := hp.1
  have hcut (i : ℕ) (hi : i≤p-1) := phase_scaled_ball_covered hS hT hz hi hG
  have hmark : ∀ i≤p-1,∀ j≤p-1,i≠j → orbitPoint d c z (i+1)≠orbitPoint d c z (j+1) := by
    intro i hi j hj hne he
    have hsep := orbitPoint_fin_injective hp
    have h1 : i+1<p+1 := by omega
    have h2 : j+1<p+1 := by omega
    have hmod : (i+1)%p=(j+1)%p := by
      let u : Fin p := ⟨(i+1)%p,Nat.mod_lt _ hp0⟩
      let v : Fin p := ⟨(j+1)%p,Nat.mod_lt _ hp0⟩
      have he' : u=v := hsep (by
        change orbitPoint d c z ((i+1)%p)=orbitPoint d c z ((j+1)%p)
        rw [←orbitPoint_mod_period hp.periodic (i+1),←orbitPoint_mod_period hp.periodic (j+1)]
        exact he)
      exact congrArg Fin.val he'
    by_cases hip : i+1=p
    · rw [hip,Nat.mod_self] at hmod
      by_cases hjp : j+1=p
      · omega
      · rw [Nat.mod_eq_of_lt (by omega : j+1<p)] at hmod;omega
    · rw [Nat.mod_eq_of_lt (by omega : i+1<p)] at hmod
      by_cases hjp : j+1=p
      · rw [hjp,Nat.mod_self] at hmod;omega
      · rw [Nat.mod_eq_of_lt (by omega : j+1<p)] at hmod;omega
  have hlast : ∀ i<p-1,Disjoint
      (ball (orbitPoint d c z (i+1)) (S*isoUnit d c z i))
      (ball (orbitPoint d c z (p-1+1)) (S*isoUnit d c z (p-1))) := by
    intro i hi
    rw [Set.disjoint_left]
    intro w hwi hwp
    obtain ⟨v,hv,rfl⟩ := (hcut i hi.le).2 hwi
    have hclear := hG.clear i hi v hv
    rw [Nat.sub_add_cancel (by omega : 1≤p),hp.periodic.2] at hwp
    have hwp' := mem_ball_iff_norm.1 hwp
    have hunit : isoUnit d c z (p-1)≤‖z‖ := by
      rw [isoUnit_last_eq hd hp0 hz]
      have hdR : 0<(d:ℝ) := Nat.cast_pos.2 (by omega)
      exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one hdR).2 (hm.trans (by exact_mod_cast hd)))
    have hsum := norm_add_le (isolationBranch d c z i v-z) z
    rw [sub_add_cancel] at hsum
    have hzpos := norm_pos_iff.2 hz
    have hSS : S*isoUnit d c z (p-1)≤S*‖z‖ := mul_le_mul_of_nonneg_left hunit (by linarith)
    nlinarith
  intro i hi j hj hij
  rcases hi.eq_or_lt with h|h
  · subst i
    exact (hlast j (by omega)).symm
  · rcases hj.eq_or_lt with h'|h'
    · subst j
      exact hlast i h
    · rw [Set.disjoint_left]
      intro w hwi hwj
      obtain ⟨v,hv,he⟩ := (hcut i hi).2 hwi
      obtain ⟨v',hv',he'⟩ := (hcut j hj).2 hwj
      have h1 := hG.spacing i h j hj hij v hv
      have h2 := hG.spacing j h' i hi hij.symm v' hv'
      rw [he] at h1
      rw [he',norm_sub_rev w (orbitPoint d c z (j+1)),
        norm_sub_rev (orbitPoint d c z (j+1)) (orbitPoint d c z (i+1))] at h2
      rw [norm_sub_rev (orbitPoint d c z (j+1)) w] at h2
      have h3 := norm_sub_le (w-orbitPoint d c z (j+1)) (w-orbitPoint d c z (i+1))
      rw [show w-orbitPoint d c z (j+1)-(w-orbitPoint d c z (i+1))=
        orbitPoint d c z (i+1)-orbitPoint d c z (j+1) by ring] at h3
      have hpos := norm_pos_iff.2 (sub_ne_zero.2 (hmark i hi j hj hij))
      linarith


end GeneralMultibrot.UnboundedLargeIsolationTransport
