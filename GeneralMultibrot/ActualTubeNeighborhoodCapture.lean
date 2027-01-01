/-
Uniform thickening of a finite set of true physical ray segments in
open geometric neighborhoods. The neighborhoods are chosen first;
only afterwards is the common angular width decreased.
-/
module
public import GeneralMultibrot.ActualRayStripPullback
public import GeneralMultibrot.ActualDynamicalRaySectors
@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualTubeSheetSelection
namespace GeneralMultibrot.ActualTubeNeighborhoodCapture
set_option maxHeartbeats 1000000

theorem exists_closed_tube_in_open {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {a s t : ℝ} (hs : 0<s)
    {U : Set ℂ} (hUo : IsOpen U)
    (hseg : ∀ g∈Icc s t,physicalStrip hd c (g,a)∈U) :
    ∃ ε>0,∀ η,η≤ε→closedTube hd c a s t η⊆U := by
  let P : Set (ℝ×ℝ) := Icc s t ×ˢ {a}
  let O : Set (ℝ×ℝ) := {q : ℝ×ℝ | 0<q.1} ∩ (physicalStrip hd c) ⁻¹' U
  have hP : IsCompact P := isCompact_Icc.prod isCompact_singleton
  have hO : IsOpen O := (continuousOn_physicalStrip hd hc).isOpen_inter_preimage
    (isOpen_lt continuous_const continuous_fst) hUo
  have hPO : P⊆O := by
    rintro ⟨g,b⟩ ⟨hg,hb⟩
    have hb' : b=a := hb
    subst b
    exact ⟨hs.trans_le hg.1,hseg g hg⟩
  obtain ⟨δ,hδ,hδO⟩ := hP.exists_cthickening_subset_open hO hPO
  refine ⟨δ,hδ,?_⟩
  intro η hη
  rintro _ ⟨q,hq,rfl⟩
  have hp : (q.1,a)∈P := ⟨hq.1,rfl⟩
  have hdist : dist q (q.1,a)≤δ := by
    rw [Prod.dist_eq,dist_self,Real.dist_eq,max_le_iff]
    exact ⟨hδ.le,abs_le.mpr ⟨by linarith [hq.2.1],by linarith [hq.2.2]⟩⟩
  exact (hδO (mem_cthickening_of_dist_le q (q.1,a) δ P hp hdist)).2

/-- The actual selected side determines the angular class of a whole
positive-height ray. A selected boundary class is precisely one of the
two true boundary angles modulo one, not an unmarked branch. -/
theorem actual_selected_angle_side_or_boundary {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {A B a h : ℝ} {q : ℂ}
    (hAB : A<B) (hB1 : B<A+1) (hh : 0<h)
    (hlandA : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q)) :
    let G := actualClosedRay hd c A q ∪ actualClosedRay hd c B q
    let U := connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
    let W := connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
    (physicalStrip hd c (h,a)∈closure U →
      (∀ v>0,physicalStrip hd c (v,a)∈U) ∨ (∃ j : ℤ,a=A+j ∨ a=B+j)) ∧
    (physicalStrip hd c (h,a)∈closure W →
      (∀ v>0,physicalStrip hd c (v,a)∈W) ∨ (∃ j : ℤ,a=A+j ∨ a=B+j)) := by
  dsimp only
  let G := actualClosedRay hd c A q ∪ actualClosedRay hd c B q
  let U := connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
  let W := connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
  obtain ⟨hUo,hWo,hDis,hUnion,hEU,hHW⟩ :=
    dynamical_ray_pair_two_components hd hc hAB hB1 hlandA hlandB
  have hclUdisW : Disjoint (closure U) W := hDis.closure_left hWo
  have hUdisclW : Disjoint U (closure W) := hDis.closure_right hUo
  let j : ℤ := ⌊a-A⌋
  let b := a-j
  have hAb : A≤b := by
    have h := Int.floor_le (a-A)
    dsimp [b,j]; linarith
  have hbA1 : b<A+1 := by
    have h := Int.lt_floor_add_one (a-A)
    dsimp [b,j]; linarith
  have heq : a=b+j := by dsimp [b]; ring
  have hturn (v : ℝ) : physicalStrip hd c (v,a)=physicalStrip hd c (v,b) := by
    rw [heq,physical_turn]
  constructor <;> intro hz
  all_goals rw [hturn] at hz
  · rcases hAb.eq_or_lt with he|he
    · exact Or.inr ⟨j,Or.inl (he.symm ▸ heq)⟩
    rcases lt_trichotomy b B with hlt|he'|hgt
    · left; intro v hv; rw [hturn]; exact hEU ⟨(v,b),⟨hv,⟨he,hlt⟩⟩,rfl⟩
    · exact Or.inr ⟨j,Or.inr (he' ▸ heq)⟩
    · exact (Set.disjoint_left.mp hclUdisW hz (hHW ⟨(h,b),⟨hh,⟨hgt,hbA1⟩⟩,rfl⟩)).elim
  · rcases hAb.eq_or_lt with he|he
    · exact Or.inr ⟨j,Or.inl (he.symm ▸ heq)⟩
    rcases lt_trichotomy b B with hlt|he'|hgt
    · exact (Set.disjoint_left.mp hUdisclW (hEU ⟨(h,b),⟨hh,⟨he,hlt⟩⟩,rfl⟩) hz).elim
    · exact Or.inr ⟨j,Or.inr (he' ▸ heq)⟩
    · left; intro v hv; rw [hturn]; exact hHW ⟨(v,b),⟨hv,⟨hgt,hbA1⟩⟩,rfl⟩

end GeneralMultibrot.ActualTubeNeighborhoodCapture
