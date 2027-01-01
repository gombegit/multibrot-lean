/-
SPDX-License-Identifier: Apache-2.0
Choose true nested disk collars so every actual canonical ray entering an
inner collar does so only on the initial low-height part whose entire
lower tail lies in the corresponding outer collar. Uses finite actual
cut angles, continuity of true exterior chart, and uniform escape, not
an assumed radial placement of the physical rays.
-/
module
public import GeneralMultibrot.PrimitiveFiniteCollars
public import GeneralMultibrot.PrimitiveCanonicalLiftedCuts

@[expose] public section
open Set Filter Topology Metric Function Complex Bornology
open scoped Classical
open GeneralMultibrot.PrimitiveFiniteCollars GeneralMultibrot.PrimitiveNestedCollars
open GeneralMultibrot.PrimitiveHullExterior GeneralMultibrot.PrimitiveExteriorAccess
open GeneralMultibrot.PrimitiveFiniteCutSystem

namespace GeneralMultibrot.PrimitiveCutCollarCapture
noncomputable section
set_option maxHeartbeats 5000000

/-- Finite positive radii have a common strictly positive lower bound. -/
theorem common_pos_radius {α : Type*} [Finite α] (r : α→ℝ) (hr : ∀ a,0<r a) : ∃ ε>0,∀ a,ε≤r a := by
  cases isEmpty_or_nonempty α with
  | inl h=>exact ⟨1,one_pos,fun a=>(h.false a).elim⟩
  | inr h=>
    obtain ⟨a⟩ := h
    obtain ⟨m,hm,hMin⟩ := (finite_range r).isCompact.exists_isLeast ⟨r a,mem_range_self _⟩
    obtain ⟨a',rfl⟩ := hm
    exact ⟨r a',hr a',fun b=>hMin (mem_range_self b)⟩

variable {ι : Type*} [Finite ι] (C : ι→Set ℂ) (e : ι→(ℂ≃ₜℂ)) (R : ι→ℝ)
    (hR : ∀ i,1<R i) (hE : ∀ i,C i=e i '' closedBall 0 1)
    (hOuter : ∀ i j,i≠j→Disjoint (e i '' closedBall 0 (R i)) (e j '' closedBall 0 (R j)))

include hR hE hOuter
/-- Actual uniform low-height capture and genuine smaller collar geometry.
Every canonical positive ray at a point of an inner shell must have
height below δ. Its complete lower δ-tail is in the corresponding outer
shell, with the physical foot on that disk. -/
theorem actual_nested_cut_capture {T : Set ℂ} (X : ActualHullExterior T)
    (hDT : (⋃ i,C i)⊆T) (hFin : (canonicalAngles X.Ψ (⋃ i,C i)).Finite) :
    ∃ r : ι→ℝ,∃ δ>0,∃ foot : canonicalAngles X.Ψ (⋃ i,C i)→ι,
      (∀ i,1<r i∧r i<R i) ∧
      (∀ a,X.Ψ (0,a.val)∈C (foot a) ∧ ∀ x∈Ioc (0:ℝ) δ,X.Ψ (x,a.val)∈shell (e (foot a)) (R (foot a))) ∧
      ∀ (a : canonicalAngles X.Ψ (⋃ i,C i)) (x : ℝ) (i : ι),0<x→X.Ψ (x,a.val)∈shell (e i) (r i)→x<δ∧i=foot a := by
  let D := ⋃ i,C i
  have hDcl : IsClosed D := isClosed_iUnion_of_finite fun i=>by rw [hE];exact ((isCompact_closedBall (0:ℂ) 1).image (e i).continuous).isClosed
  letI : Finite (canonicalAngles X.Ψ D) := hFin.to_subtype
  have hFoot (a : canonicalAngles X.Ψ D) : ∃ i,X.Ψ (0,a.val)∈C i :=
    mem_iUnion.1 ((X.strip.boundaryAngles_closed hDcl).frontier_subset a.property.1)
  choose foot hFoot using hFoot
  have hLow (a : canonicalAngles X.Ψ D) : ∃ δ>0,∀ x∈Ioc (0:ℝ) δ,X.Ψ (x,a.val)∈shell (e (foot a)) (R (foot a)) := by
    have h0 : X.Ψ (0,a.val)∈outerOpen e R (foot a) := base_disk_subset_open C e R hR hE hOuter _ (hFoot a)
    have hC : Continuous (fun x : ℝ=>X.Ψ (|x|,a.val)) := X.strip.absolute_height_continuous.comp (continuous_id.prodMk continuous_const)
    have h0' : (0:ℝ)∈(fun x : ℝ=>X.Ψ (|x|,a.val)) ⁻¹' outerOpen e R (foot a) := by simpa using h0
    obtain ⟨ε,hε,hεO⟩ := Metric.isOpen_iff.1 ((outerOpen_open e R _).preimage hC) 0 h0'
    refine ⟨ε/2,half_pos hε,fun x hx=>?_⟩
    rw [←outerOpen_diff_eq_shell C e R hR hE hOuter _]
    refine ⟨?_,fun h=>X.strip.out _ _ hx.1 (hDT h)⟩
    have hxO := hεO (show x∈ball (0:ℝ) ε from mem_ball_zero_iff.2 (by rw [Real.norm_eq_abs,abs_of_pos hx.1];linarith [hx.2]))
    change X.Ψ (|x|,a.val)∈outerOpen e R (foot a) at hxO
    rwa [abs_of_pos hx.1] at hxO
  choose ε hε hLow using hLow
  obtain ⟨δ,hδ,hδle⟩ := common_pos_radius ε hε
  let K := ⋃ i,e i '' closedBall 0 (R i)
  have hK : IsCompact K := isCompact_iUnion fun i=> (isCompact_closedBall (0:ℂ) (R i)).image (e i).continuous
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (f:=id) continuousOn_id
  obtain ⟨M,hM⟩ := X.strip.top B
  let J := ⋃ a : canonicalAngles X.Ψ D,(fun t : ℝ=>X.Ψ (t,a.val)) '' Icc δ M
  have hJ : IsCompact J := isCompact_iUnion fun a=> isCompact_Icc.image_of_continuousOn
    (X.strip.cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx=>⟨hδ.le.trans hx.1,trivial⟩)
  have hDJ : Disjoint D J := by
    refine disjoint_left.2 ?_
    intro z hz hj
    obtain ⟨a,t,ht,rfl⟩ := mem_iUnion.1 hj
    exact X.strip.out _ _ (hδ.trans_le ht.1) (hDT hz)
  have hInner (i : ι) : ∃ r : ℝ,1<r∧r<R i∧e i '' closedBall 0 r⊆outerOpen e R i\J := by
    have hpre : closedBall (0:ℂ) 1⊆e i ⁻¹' (outerOpen e R i\J) := by
      intro z hz
      have hzC : e i z∈C i := by rw [hE];exact mem_image_of_mem _ hz
      exact ⟨base_disk_subset_open C e R hR hE hOuter i hzC,fun hj=>disjoint_left.1 hDJ (mem_iUnion.2 ⟨i,hzC⟩) hj⟩
    obtain ⟨η,hη,hηpre⟩ := (isCompact_closedBall (0:ℂ) 1).exists_thickening_subset_open
      (((outerOpen_open e R i).sdiff hJ.isClosed).preimage (e i).continuous) hpre
    let r := 1+min (η/2) ((R i-1)/2)
    have hr1 : 1<r := by dsimp [r];linarith [lt_min (half_pos hη) (half_pos (sub_pos.2 (hR i)))]
    have hrR : r<R i := by dsimp [r];linarith [min_le_right (η/2) ((R i-1)/2),hR i]
    refine ⟨r,hr1,hrR,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    apply hηpre
    rw [thickening_closedBall hη zero_le_one]
    apply mem_ball_zero_iff.2
    have hz' := mem_closedBall_zero_iff.1 hz
    dsimp [r] at hz'
    linarith [min_le_left (η/2) ((R i-1)/2)]
  choose r hr1 hrR hrS using hInner
  have hShellSub (i : ι) : shell (e i) (r i)⊆outerOpen e R i\J := by
    intro z hz
    exact hrS i ⟨(e i).symm z,mem_closedBall_zero_iff.2 hz.2.le,(e i).apply_symm_apply _⟩
  refine ⟨r,δ,hδ,foot,fun i=>⟨hr1 i,hrR i⟩,fun a=>⟨hFoot a,fun x hx=>hLow a x ⟨hx.1,hx.2.trans (hδle a)⟩⟩,?_⟩
  intro a x i hx hz
  have hxo := hShellSub i hz
  have hxδ : x<δ := by
    by_contra! hh
    by_cases hM' : x≤M
    · exact hxo.2 (mem_iUnion.2 ⟨a,x,⟨hh,hM'⟩,rfl⟩)
    · have hxK : X.Ψ (x,a.val)∈K := mem_iUnion.2 ⟨i,outerOpen_subset_closed e R i hxo.1⟩
      exact (not_lt_of_ge (hB _ hxK)) (hM x a.val (lt_of_not_ge hM'))
  have hOfoot : X.Ψ (x,a.val)∈outerOpen e R (foot a) := by
    have hs := hLow a x ⟨hx,hxδ.le.trans (hδle a)⟩
    rw [←outerOpen_diff_eq_shell C e R hR hE hOuter _] at hs
    exact hs.1
  exact ⟨hxδ,by_contra fun hne=>disjoint_left.1 (outerOpen_disjoint C e R hR hE hOuter i _ hne) hxo.1 hOfoot⟩

end
end GeneralMultibrot.PrimitiveCutCollarCapture
