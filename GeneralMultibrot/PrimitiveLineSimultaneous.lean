/-
SPDX-License-Identifier: Apache-2.0
Simultaneous avoidance in an actual plane cut by a locally finite pairwise
 disjoint family of proper simple lines. Minimality is on the number of
lines permitted to be hit, not on crossings of any piecewise-smooth path.
The one-line deletion theorem is the genuine variable-width collar result
from PrimitivePhysicalLineCut.
-/
module
public import GeneralMultibrot.PrimitivePhysicalLineCut
public import Mathlib.Topology.Compactness.LocallyFinite
public import Mathlib.Topology.Connected.LocallyPathConnected
public import GeneralMultibrot.TauCeti.Analysis.Convex.Topology

@[expose] public section
open Set Filter Topology Metric Function Complex
open scoped Classical
open GeneralMultibrot.PrimitivePhysicalLineCut

namespace GeneralMultibrot.PrimitiveLineSimultaneous
noncomputable section
set_option maxHeartbeats 5000000

variable {ι : Type*} (e : ι→(ℂ≃ₜℂ))

def line (i : ι) : Set ℂ := {z|((e i).symm z).im=0}
def positive (i : ι) : Set ℂ := {z|0<((e i).symm z).im}
def negative (i : ι) : Set ℂ := {z|((e i).symm z).im<0}

theorem line_closed (i : ι) : IsClosed (line e i) :=
  isClosed_eq (continuous_im.comp (e i).symm.continuous) continuous_const

theorem positive_open (i : ι) : IsOpen (positive e i) :=
  isOpen_lt continuous_const (continuous_im.comp (e i).symm.continuous)

theorem negative_open (i : ι) : IsOpen (negative e i) :=
  isOpen_lt (continuous_im.comp (e i).symm.continuous) continuous_const

theorem line_eq_range (i : ι) : line e i=range (fun x : ℝ=>e i (x:ℂ)) := by
  ext z
  constructor
  · intro hz
    refine ⟨((e i).symm z).re,?_⟩
    have he : (((e i).symm z).re:ℂ)=(e i).symm z := by
      apply Complex.ext
      · simp
      · simpa [line] using hz.symm
    change (e i) (((e i).symm z).re:ℂ)=z
    rw [he,(e i).apply_symm_apply]
  · rintro ⟨x,rfl⟩
    simp [line]

theorem line_preconnected (i : ι) : IsPreconnected (line e i) := by
  rw [line_eq_range]
  exact isPreconnected_range ((e i).continuous.comp continuous_ofReal)

theorem side_disjoint (i : ι) : Disjoint (positive e i) (negative e i) :=
  disjoint_left.2 fun z hz hw=>lt_asymm (show 0<((e i).symm z).im from hz) (show ((e i).symm z).im<0 from hw)

theorem side_cover (i : ι) : positive e i∪negative e i=(line e i)ᶜ := by
  ext z
  change (0<((e i).symm z).im ∨ ((e i).symm z).im<0) ↔ ¬((e i).symm z).im=0
  exact ⟨fun h=>h.elim ne_of_gt ne_of_lt,fun h=>(lt_or_gt_of_ne h).elim Or.inr Or.inl⟩

/-- Restricting an open connected domain containing the entire line to either
of its physical sides gives an open connected domain. -/
theorem sides_preconnected {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (i : ι) (hLine : line e i⊆U) :
    IsPreconnected (U∩positive e i) ∧ IsPreconnected (U∩negative e i) := by
  let V := (e i) ⁻¹' U
  have hVo : IsOpen V := hU.preimage (e i).continuous
  have hVeq : V=(e i).symm '' U := by rw [(e i).symm.image_eq_preimage_symm];rfl
  have hVc : IsPreconnected V := by rw [hVeq];exact hUc.image _ (e i).symm.continuous.continuousOn
  have hAxis (x : ℝ) : (x:ℂ)∈V := hLine (by simp [line])
  have heP : e i '' (V∩Upper)=U∩positive e i := by
    rw [(e i).image_eq_preimage_symm]
    ext z
    simp [V,Upper,positive]
  have heN : e i '' (V∩{z|z.im<0})=U∩negative e i := by
    rw [(e i).image_eq_preimage_symm]
    ext z
    simp [V,negative]
  exact ⟨heP ▸ (upper_inter_preconnected hVo hVc hAxis).image _ (e i).continuous.continuousOn,
    heN ▸ (lower_inter_preconnected hVo hVc hAxis).image _ (e i).continuous.continuousOn⟩

/-- An actual open neighborhood of a point of a proper line reaches both
of its sides. -/
theorem neighborhood_both_sides {A : Set ℂ} (hA : IsOpen A) {i : ι} {z : ℂ}
    (hz : z∈A) (hl : z∈line e i) : (A∩positive e i).Nonempty ∧ (A∩negative e i).Nonempty := by
  let w := (e i).symm z
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.1 (hA.preimage (e i).continuous) w (by simpa [w] using hz)
  refine ⟨⟨e i (w+(r/2:ℝ)*I),hBall ?_,?_⟩,⟨e i (w-(r/2:ℝ)*I),hBall ?_,?_⟩⟩
  · rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hr),Complex.norm_I,mul_one]
    linarith
  · change 0<((e i).symm (e i (w+(r/2:ℝ)*I))).im
    rw [(e i).symm_apply_apply]
    have h0 : w.im=0 := hl
    simp [h0,Complex.mul_im,half_pos hr]
  · rw [mem_ball,dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hr),Complex.norm_I,mul_one]
    linarith
  · change ((e i).symm (e i (w-(r/2:ℝ)*I))).im<0
    rw [(e i).symm_apply_apply]
    have h0 : w.im=0 := hl
    simp [h0,Complex.mul_im,half_pos hr]

/-- An allowed open preconnected endpoint region meeting U reaches a given
side inside U whenever it reaches that side anywhere and U contains the line. -/
theorem retain_endpoint {A U : Set ℂ} (hA : IsOpen A) (hAc : IsPreconnected A) (hU : IsOpen U)
    (i : ι) (hLU : line e i⊆U) (hAU : (A∩U).Nonempty) :
    ((A∩positive e i).Nonempty→(A∩(U∩positive e i)).Nonempty) ∧
    ((A∩negative e i).Nonempty→(A∩(U∩negative e i)).Nonempty) := by
  by_cases h : (A∩line e i).Nonempty
  · obtain ⟨z,hz,hL⟩ := h
    obtain ⟨hP,hN⟩ := neighborhood_both_sides e (hA.inter hU) ⟨hz,hLU hL⟩ hL
    exact ⟨fun _=>by simpa [inter_assoc] using hP,fun _=>by simpa [inter_assoc] using hN⟩
  · have hSub : A⊆positive e i∪negative e i := by
      rw [side_cover]
      exact fun z hz hl=>h ⟨z,hz,hl⟩
    obtain ⟨a,ha,haU⟩ := hAU
    refine ⟨fun hP=>⟨a,ha,haU,?_⟩,fun hN=>⟨a,ha,haU,?_⟩⟩
    · exact hAc.subset_left_of_subset_union (positive_open e i) (negative_open e i) (side_disjoint e i) hSub hP ha
    · exact hAc.subset_right_of_subset_union (positive_open e i) (negative_open e i) (side_disjoint e i) hSub hN ha

variable (hLF : LocallyFinite (line e))

def Clear (J : Finset ι) : Set ℂ := (⋃ i : {i : ι//i∉J},line e i)ᶜ

include hLF in
theorem clear_open (J : Finset ι) : IsOpen (Clear e J) :=
  ((hLF.comp_injective Subtype.val_injective).isClosed_iUnion (fun i=>line_closed e i.val)).isOpen_compl

theorem mem_clear {J : Finset ι} {z : ℂ} : z∈Clear e J ↔ ∀ i,z∈line e i→i∈J := by
  simp only [Clear,mem_compl_iff,mem_iUnion]
  exact ⟨fun h i hz=>by_contra fun hi=>h ⟨⟨i,hi⟩,hz⟩,fun h ⟨i,hi⟩=>i.property (h i hi)⟩

include hLF

/-- If two nonempty open preconnected regions can be joined avoiding each
individual proper line, they admit a single connection avoiding the entire
locally finite disjoint line family. The equivalent side formulation below
is precisely what a marked universal-cover collar supplies. In particular,
no transverse crossings, geodesic representatives, or finite isotopy
process are assumed. -/
theorem actual_simultaneous_line_avoidance (hDisj : ∀ i j,i≠j→Disjoint (line e i) (line e j))
    {A B : Set ℂ} (hA : IsOpen A) (hAc : IsPreconnected A) (hAn : A.Nonempty)
    (hB : IsOpen B) (hBc : IsPreconnected B) (hBn : B.Nonempty)
    (hIndividual : ∀ i,((A∩positive e i).Nonempty∧(B∩positive e i).Nonempty)∨
      ((A∩negative e i).Nonempty∧(B∩negative e i).Nonempty)) :
    ∃ U : Set ℂ,IsOpen U ∧ IsPreconnected U ∧ U⊆(⋃ i,line e i)ᶜ ∧
      (A∩U).Nonempty∧(B∩U).Nonempty := by
  let P : ℕ→Prop := fun n=>∃ J : Finset ι,J.card=n ∧ ∃ U : Set ℂ,
    IsOpen U∧IsPreconnected U∧U⊆Clear e J∧(A∩U).Nonempty∧(B∩U).Nonempty
  have hP : ∃ n,P n := by
    obtain ⟨a,ha⟩ := hAn
    obtain ⟨b,hb⟩ := hBn
    let S := segment ℝ a b
    have hSF := hLF.finite_nonempty_inter_compact (TauCeti.isCompact_segment ℝ a b)
    let J := hSF.toFinset
    have hS : S⊆Clear e J := by
      intro z hz
      apply mem_clear e |>.2
      intro i hi
      exact hSF.mem_toFinset.2 ⟨z,hi,hz⟩
    have haS : a∈S := left_mem_segment ℝ _ _
    have hbS : b∈S := right_mem_segment ℝ _ _
    let U := connectedComponentIn (Clear e J) a
    have hSU : S⊆U := (convex_segment a b).isPreconnected.subset_connectedComponentIn haS hS
    exact ⟨J.card,J,rfl,U,(clear_open e hLF J).connectedComponentIn,isPreconnected_connectedComponentIn,
      connectedComponentIn_subset _ _,⟨a,ha,hSU haS⟩,⟨b,hb,hSU hbS⟩⟩
  let n := Nat.find hP
  obtain ⟨J,hJ,U,hU,hUc,hUS,hAU,hBU⟩ : P n := Nat.find_spec hP
  by_cases hEmpty : J=∅
  · refine ⟨U,hU,hUc,?_,hAU,hBU⟩
    intro z hz h
    obtain ⟨i,hi⟩ := mem_iUnion.1 h
    have hMem := (mem_clear e).1 (hUS hz) i hi
    simpa [hEmpty] using hMem
  obtain ⟨i,hiJ⟩ := Finset.nonempty_iff_ne_empty.2 hEmpty
  have hSmall : (J.erase i).card<n := by rw [←hJ];exact Finset.card_erase_lt_of_mem hiJ
  have hContra : P (J.erase i).card → False := fun h=> (not_le_of_gt hSmall) (Nat.find_min' hP h)
  have hErase {V : Set ℂ} (hVU : V⊆U) (hVL : Disjoint V (line e i)) : V⊆Clear e (J.erase i) := by
    intro z hz
    apply (mem_clear e).2
    intro j hj
    refine Finset.mem_erase.2 ⟨?_,(mem_clear e).1 (hUS (hVU hz)) j hj⟩
    rintro rfl
    exact disjoint_left.1 hVL hz hj
  by_cases hMeet : (U∩line e i).Nonempty
  · obtain ⟨z,hz,hzi⟩ := hMeet
    let W := connectedComponentIn (Clear e J) z
    have hWsub : U⊆W := hUc.subset_connectedComponentIn hz hUS
    have hLineClear : line e i⊆Clear e J := by
      intro x hx
      apply (mem_clear e).2
      intro j hj
      by_cases hij : i=j
      · simpa [←hij] using hiJ
      · exact False.elim (disjoint_left.1 (hDisj i j hij) hx hj)
    have hLW : line e i⊆W := (line_preconnected e i).subset_connectedComponentIn hzi hLineClear
    have hWo : IsOpen W := (clear_open e hLF J).connectedComponentIn
    have hWc : IsPreconnected W := isPreconnected_connectedComponentIn
    have hWS : W⊆Clear e J := connectedComponentIn_subset _ _
    have hAW : (A∩W).Nonempty := hAU.mono (inter_subset_inter_right _ hWsub)
    have hBW : (B∩W).Nonempty := hBU.mono (inter_subset_inter_right _ hWsub)
    obtain ⟨hAP,hAN⟩ := retain_endpoint e hA hAc hWo i hLW hAW
    obtain ⟨hBP,hBN⟩ := retain_endpoint e hB hBc hWo i hLW hBW
    obtain ⟨hWP,hWN⟩ := sides_preconnected e hWo hWc i hLW
    have hEraseW {V : Set ℂ} (hVW : V⊆W) (hVL : Disjoint V (line e i)) : V⊆Clear e (J.erase i) := by
      intro x hx
      apply (mem_clear e).2
      intro j hj
      refine Finset.mem_erase.2 ⟨?_,(mem_clear e).1 (hWS (hVW hx)) j hj⟩
      rintro rfl
      exact disjoint_left.1 hVL hx hj
    rcases hIndividual i with hp|hn
    · refine False.elim (hContra ⟨J.erase i,rfl,W∩positive e i,hWo.inter (positive_open e i),hWP,?_,hAP hp.1,hBP hp.2⟩)
      exact hEraseW inter_subset_left (disjoint_left.2 fun x hx hl=>ne_of_gt hx.2 hl)
    · refine False.elim (hContra ⟨J.erase i,rfl,W∩negative e i,hWo.inter (negative_open e i),hWN,?_,hAN hn.1,hBN hn.2⟩)
      exact hEraseW inter_subset_left (disjoint_left.2 fun x hx hl=>ne_of_lt hx.2 hl)
  · exact False.elim (hContra ⟨J.erase i,rfl,U,hU,hUc,hErase (Subset.refl _) (disjoint_left.2 fun z hz hl=>hMeet ⟨z,hz,hl⟩),hAU,hBU⟩)

/-- Genuine finite path in the complement, with endpoints in the specified
open regions. -/
theorem actual_path_avoiding_all_lines (hDisj : ∀ i j,i≠j→Disjoint (line e i) (line e j))
    {A B : Set ℂ} (hA : IsOpen A) (hAc : IsPreconnected A) (hAn : A.Nonempty)
    (hB : IsOpen B) (hBc : IsPreconnected B) (hBn : B.Nonempty)
    (hIndividual : ∀ i,((A∩positive e i).Nonempty∧(B∩positive e i).Nonempty)∨
      ((A∩negative e i).Nonempty∧(B∩negative e i).Nonempty)) :
    ∃ a∈A,∃ b∈B,JoinedIn (⋃ i,line e i)ᶜ a b := by
  obtain ⟨U,hU,hUc,hUS,⟨a,ha,haU⟩,⟨b,hb,hbU⟩⟩ := actual_simultaneous_line_avoidance e hLF hDisj hA hAc hAn hB hBc hBn hIndividual
  have hP : IsPathConnected U := hU.isConnected_iff_isPathConnected.1 ⟨⟨a,haU⟩,hUc⟩
  exact ⟨a,ha,b,hb,(hP.joinedIn a haU b hbU).mono hUS⟩

end
end GeneralMultibrot.PrimitiveLineSimultaneous
