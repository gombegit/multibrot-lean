/-
SPDX-License-Identifier: Apache-2.0
Actual disjoint finite round-coordinate collars for genuine phase disks.
Each disk keeps its ambient Jordan homeomorphism; independently chosen
small outer neighborhoods are pairwise disjoint. Actual open annular
shells and closed physical collar charts are derived at designated radii.
-/
module
public import GeneralMultibrot.PhysicalDiskCollar
public import GeneralMultibrot.PrimitiveNestedCollars

@[expose] public section
open Set Filter Topology Metric Function Complex
open scoped Classical
open GeneralMultibrot.PrimitiveExteriorAccess GeneralMultibrot.PhysicalDiskCollar
open GeneralMultibrot.PrimitiveNestedCollars GeneralMultibrot.PrimitiveAccessGeometry

namespace GeneralMultibrot.PrimitiveFiniteCollars
noncomputable section
set_option maxHeartbeats 5000000

variable {ι : Type*} [Finite ι] (C : ι→Set ℂ) (e : ι→(ℂ≃ₜℂ))

/-- Genuine pairwise-disjoint outer disks in the actual ambient phase
charts. No bound on the number of contacts or annular geometry assumed. -/
theorem actual_disjoint_outer_disks (hC : ∀ i,IsCompact (C i))
    (hDisj : ∀ i j,i≠j→Disjoint (C i) (C j)) (hE : ∀ i,C i=e i '' closedBall 0 1) :
    ∃ R : ι→ℝ,(∀ i,1<R i)∧∀ i j,i≠j→Disjoint (e i '' closedBall 0 (R i)) (e j '' closedBall 0 (R j)) := by
  have hSep (i j : ι) : ∃ U V : Set ℂ,IsOpen U∧IsOpen V∧C i⊆U∧C j⊆V∧(i≠j→Disjoint U V) := by
    by_cases h : i=j
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,subset_univ _,subset_univ _,fun h' =>False.elim (h' h)⟩
    · obtain ⟨U,V,hU,hV,hCU,hCV,hUV⟩ := normal_separation (hC i).isClosed (hC j).isClosed (hDisj i j h)
      exact ⟨U,V,hU,hV,hCU,hCV,fun _=>hUV⟩
  choose U V hU hV hCU hCV hUV using hSep
  let W := fun i:ι=>(⋂ j,U i j)∩(⋂ j,V j i)
  have hWo (i : ι) : IsOpen (W i) := (isOpen_iInter_of_finite (hU i)).inter (isOpen_iInter_of_finite (fun j=>hV j i))
  have hCW (i : ι) : C i⊆W i := fun z hz=>⟨mem_iInter.2 fun j=>hCU i j hz,mem_iInter.2 fun j=>hCV j i hz⟩
  have hWd (i j : ι) (hne : i≠j) : Disjoint (W i) (W j) :=
    (hUV i j hne).mono (fun z hz=>mem_iInter.1 hz.1 j) (fun z hz=>mem_iInter.1 hz.2 i)
  have hRad (i : ι) : ∃ r>1,e i '' closedBall 0 r⊆W i := by
    have hInside : closedBall (0:ℂ) 1⊆e i ⁻¹' W i := fun z hz=>hCW i (hE i ▸ mem_image_of_mem (e i) hz)
    obtain ⟨δ,hδ,hδS⟩ := (isCompact_closedBall (0:ℂ) 1).exists_thickening_subset_open ((hWo i).preimage (e i).continuous) hInside
    refine ⟨1+δ/2,by linarith,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    apply hδS
    rw [thickening_closedBall hδ zero_le_one]
    apply mem_ball_zero_iff.2
    exact (mem_closedBall_zero_iff.1 hz).trans_lt (by linarith)
  choose R hR hRS using hRad
  exact ⟨R,hR,fun i j hne=>(hWd i j hne).mono (hRS i) (hRS j)⟩

variable (R : ι→ℝ) (hR : ∀ i,1<R i)
    (hE : ∀ i,C i=e i '' closedBall 0 1)
    (hOuter : ∀ i j,i≠j→Disjoint (e i '' closedBall 0 (R i)) (e j '' closedBall 0 (R j)))

def outerOpen (i : ι) : Set ℂ := e i '' ball 0 (R i)
def collarSet (i : ι) : Set ℂ := e i '' roundCollarSet (R i-1)

theorem outerOpen_open (i : ι) : IsOpen (outerOpen e R i) := (e i).isOpenMap _ isOpen_ball

theorem outerOpen_subset_closed (i : ι) : outerOpen e R i⊆e i '' closedBall 0 (R i) := image_mono ball_subset_closedBall

include hR hE hOuter

theorem base_disk_subset_outer (i : ι) : C i⊆e i '' closedBall 0 (R i) := by rw [hE];exact image_mono (closedBall_subset_closedBall (hR i).le)

theorem base_disk_subset_open (i : ι) : C i⊆outerOpen e R i := by
  rw [hE];exact image_mono (closedBall_subset_ball (hR i))

theorem outerOpen_disjoint (i j : ι) (h : i≠j) : Disjoint (outerOpen e R i) (outerOpen e R j) :=
  (hOuter i j h).mono (outerOpen_subset_closed e R i) (outerOpen_subset_closed e R j)

theorem outerOpen_diff_eq_shell (i : ι) : outerOpen e R i\(⋃ j,C j)=shell (e i) (R i) := by
  ext z
  constructor
  · rintro ⟨⟨w,hw,rfl⟩,hn⟩
    refine ⟨?_,?_⟩
    · change 1<‖(e i).symm (e i w)‖
      rw [(e i).symm_apply_apply]
      by_contra! hh
      exact hn (mem_iUnion.2 ⟨i,by rw [hE];exact mem_image_of_mem _ (mem_closedBall_zero_iff.2 hh)⟩)
    · change ‖(e i).symm (e i w)‖<R i
      rw [(e i).symm_apply_apply];exact mem_ball_zero_iff.1 hw
  · intro hz
    refine ⟨⟨(e i).symm z,mem_ball_zero_iff.2 hz.2,(e i).apply_symm_apply _⟩,?_⟩
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.1 h
    by_cases he : i=j
    · subst j
      rw [hE] at hj
      obtain ⟨w,hw,hw'⟩ := hj
      have he' := congrArg (e i).symm hw'
      rw [(e i).symm_apply_apply] at he'
      rw [he'] at hw
      exact (not_le_of_gt hz.1) (mem_closedBall_zero_iff.1 hw)
    · exact disjoint_left.1 (hOuter i j he)
        ⟨(e i).symm z,mem_closedBall_zero_iff.2 hz.2.le,(e i).apply_symm_apply _⟩
        (base_disk_subset_outer C e R hR hE hOuter j hj)

theorem shell_avoids_disks (i : ι) : shell (e i) (R i)⊆(⋃ j,C j)ᶜ := by rw [←outerOpen_diff_eq_shell C e R hR hE hOuter];exact fun z hz=>hz.2

/-- A chosen outer radius in the separated ambient disk charts supplies
the actual compact physical lower collar and its exact open neighborhood. -/
theorem physical_collars_at_radius (i : ι) : Nonempty (PhysicalLowerCollar (C i) (⋃ j,C j) (collarSet e R i)) := by
  let k := R i-1
  have hk : 0<k := sub_pos.2 (hR i)
  let E : Collar≃ₜ collarSet e R i := (roundCollarHomeo hk).trans ((e i).isEmbedding.homeomorphImage _)
  have hNsub : collarSet e R i⊆e i '' closedBall 0 (R i) := by
    apply image_mono
    intro z hz
    exact mem_closedBall_zero_iff.2 (by have hh := hz.2;change ‖z‖≤1+(R i-1) at hh;linarith)
  refine ⟨⟨E,?_,outerOpen e R i,outerOpen_open e R i,base_disk_subset_open C e R hR hE hOuter i,?_⟩⟩
  · intro u
    have hu : (E u:ℂ)=e i (collarPolar k u) := rfl
    constructor
    · intro hh
      obtain ⟨j,hj⟩ := mem_iUnion.1 hh
      have hji : j=i := by
        by_contra hne
        exact disjoint_left.1 (hOuter i j (fun h=>hne h.symm)) (hNsub (E u).property) (base_disk_subset_outer C e R hR hE hOuter j hj)
      subst j
      rw [hu,hE] at hj
      obtain ⟨w,hw,he⟩ := hj
      rw [(e i).injective he] at hw
      have hw' := mem_closedBall_zero_iff.1 hw
      rw [collarPolar_norm hk.le] at hw'
      apply Subtype.ext
      exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith : k*(u.2:ℝ)≤0) hk) u.2.property.1
    · intro h0
      apply mem_iUnion.2
      refine ⟨i,?_⟩
      rw [hu,hE]
      apply mem_image_of_mem
      rw [mem_closedBall_zero_iff,collarPolar_norm hk.le,h0]
      simp
  · rw [outerOpen_diff_eq_shell C e R hR hE hOuter]
    intro z hz
    refine ⟨(e i).symm z,⟨hz.1.le,by change ‖(e i).symm z‖≤1+(R i-1);linarith [hz.2]⟩,(e i).apply_symm_apply _⟩

end
end GeneralMultibrot.PrimitiveFiniteCollars
