/-
Actual finite-fiber local separation. Disjoint neighborhoods can be
chosen inside prescribed geometric neighborhoods before selecting the
target thickening radius, with no uniform root separation assumed.
-/
module
public import GeneralMultibrot.ActualMarkedDiskCapture
public import GeneralMultibrot.ActualMarkedLittleReturn
@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualMarkedLittleReturn
open GeneralMultibrot.RepellingRayStability
namespace GeneralMultibrot.ActualFiniteRootNeighborhood
set_option maxHeartbeats 1000000

theorem finite_root_disjoint_neighborhoods {E : Finset ℂ} (G : ℂ→Set ℂ)
    (hGo : ∀ p∈E, IsOpen (G p)) (hGp : ∀ p∈E,p∈G p) :
    ∃ O : ℂ→Set ℂ,
      (∀ p∈E,IsOpen (O p)) ∧
      (∀ p∈E,p∈O p) ∧
      (∀ p∈E,O p⊆G p) ∧
      (∀ p∈E,∀ q∈E,p≠q→Disjoint (O p) (O q)) := by
  classical
  let O := fun p : ℂ => G p ∩ ⋂ q∈E.erase p,{z | dist z p<dist z q}
  refine ⟨O,?_,?_,?_,?_⟩
  · intro p hp
    exact (hGo p hp).inter ((E.erase p).finite_toSet.isOpen_biInter
      (fun q _=>isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)))
  · intro p hp
    refine ⟨hGp p hp,?_⟩
    simp only [mem_iInter,mem_setOf_eq]
    intro q hq
    rw [dist_self]
    exact dist_pos.mpr (Finset.ne_of_mem_erase hq).symm
  · intro p hp; exact inter_subset_left
  · intro p hp q hq hpq
    refine Set.disjoint_left.mpr ?_
    intro z hzP hzQ
    have h1 := mem_iInter₂.mp hzP.2 q (Finset.mem_erase.mpr ⟨hpq.symm,hq⟩)
    have h2 := mem_iInter₂.mp hzQ.2 p (Finset.mem_erase.mpr ⟨hpq,hp⟩)
    exact lt_asymm (show dist z p<dist z q from h1) (show dist z q<dist z p from h2)

/-- Uniform strict contraction of the local disk inverse near the actual
repelling vertex, for every later sufficiently small thickening radius. -/
theorem actual_repelling_disk_contraction {d n : ℕ} {c q : ℂ}
    (hfix : orbitPoint d c q n=q)
    (hrep : 1<‖cycleMultiplier d c q n‖) :
    ∃ L>1,∃ O : Set ℂ,IsOpen O ∧ q∈O ∧
      ∀ r>0,∀ z∈O, (criticalIter d c)^[n] z∈ball q r →
       z∈closedBall q (r/L) := by
  let L := (1+‖cycleMultiplier d c q n‖)/2
  have hL : 1<L := by dsimp [L]; linarith
  have hLrep : L<‖cycleMultiplier d c q n‖ := by dsimp [L]; linarith
  have hL0 : 0<L := lt_trans zero_lt_one hL
  let O : Set ℂ := {z | L<‖secant d c z q n‖}
  have hcon : Continuous (fun z : ℂ=>secant d c z q n) :=
    (continuous_secant_joint d n).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hO : IsOpen O := isOpen_lt continuous_const hcon.norm
  have hq : q∈ O := by change L<‖secant d c q q n‖; simpa [secant_diagonal] using hLrep
  refine ⟨L,hL,O,hO,hq,?_⟩
  intro r hr z hz hzF
  have he := secant_sub_identity d c z q n
  rw [hfix] at he
  have hzL : L<‖secant d c z q n‖ := hz
  have hNF : ‖secant d c z q n‖*‖z-q‖<r := by
    rw [mul_comm,← norm_mul,← he]
    change ‖(criticalIter d c)^[n] z-q‖<r
    simpa only [mem_ball,dist_eq_norm] using hzF
  have hLN : L*‖z-q‖≤‖secant d c z q n‖*‖z-q‖ :=
    mul_le_mul_of_nonneg_right hzL.le (norm_nonneg _)
  rw [mem_closedBall,dist_eq_norm,le_div_iff₀ hL0,mul_comm]
  exact (hLN.trans hNF.le)

end GeneralMultibrot.ActualFiniteRootNeighborhood
