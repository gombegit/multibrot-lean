/-
SPDX-License-Identifier: Apache-2.0
Actual all-degree center hull complement; adapted from Kaarel Kurik,
mandelbrot-mlc, commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
lean/MLC/KahnTreeB.lean §6 Full. The finite physical rooted regulated hull
and actual all-degree Fatou charts replace every quadratic input.
-/
module
public import GeneralMultibrot.CenterPrimitiveHull

@[expose] public section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.PrimitiveRegulatedTopology
open GeneralMultibrot.PrimitivePathArcs
open scoped Classical

namespace GeneralMultibrot.CenterPrimitiveHullFull
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

lemma ray_null (e : ℂ) : volume (ray e)=0 := by
  have h1 : ray e⊆(Submodule.span ℝ {e} : Submodule ℝ ℂ) := by
    rintro _ ⟨r, -, rfl⟩
    have := Submodule.smul_mem (Submodule.span ℝ {e}) r (Submodule.mem_span_singleton_self e)
    simpa using this
  refine measure_mono_null h1 (MeasureTheory.Measure.addHaar_submodule _ _ fun h => ?_)
  have h2 : Module.finrank ℝ (Submodule.span ℝ {e} : Submodule ℝ ℂ) ≤ 1 := by simpa using finrank_span_le_card (R := ℝ) ({e} : Set ℂ)
  rw [h, finrank_top, Complex.finrank_real_complex] at h2
  omega

variable {d p : ℕ} {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
local notation "K" => filledJuliaSet d c
local notation "T" => Tr d c M.φ
local notation "⟦" x ", " y "⟧" => seg K M.φ x y

include hd hc M

/-- The actual hull meets every closed non-orbit Fatou component in
finitely many internal rays, in its own marked physical coordinate. -/
theorem actual_hull_finite_rays {W : Set ℂ} (hW : Comp K W) (hne : ∀ i,W≠U d c i) :
    ∃ E : Set ℂ,E.Finite ∧ ∀ w∈T∩closure W,M.φ W w∈⋃ e∈E,ray e := by
  have h1 : ∀ i : ℕ,∃ E : Set ℂ,E.Finite ∧ ∀ w∈closure (U d c i)∩closure W,M.φ W w∈⋃ e∈E,ray e := fun i => by
    have h2 := M.cont.cl_inter (compU hd hc i) hW (hne i).symm
    exact ⟨M.φ W '' (closure (U d c i)∩closure W),h2.finite.image _,
      fun w hw=>mem_iUnion₂.2 ⟨_,⟨w,hw,rfl⟩,⟨1,zero_le_one,by simp⟩⟩⟩
  have h2 : ∀ i : ℕ,∃ E : Set ℂ,E.Finite ∧ ∀ w∈⟦0,Z d c i⟧∩closure W,M.φ W w∈⋃ e∈E,ray e := fun i =>
    (M.cont.seg_spec arcFact (zeroFill hd hc) (zFill hd hc i)).2.2 W hW
  choose E e1 e2 using h1
  choose E' e1' e2' using h2
  refine ⟨(⋃ i∈Finset.range p,E i)∪⋃ i∈Finset.range p,E' i,
    ((Finset.range p).finite_toSet.biUnion fun i _=>e1 i).union ((Finset.range p).finite_toSet.biUnion fun i _=>e1' i),?_⟩
  intro w hw
  rw [trFinite hc M] at hw
  rcases hw with ⟨h|h,hw⟩
  · obtain ⟨i,hi,hw'⟩ := mem_iUnion₂.1 h
    exact biUnion_subset_biUnion_left (fun e he=>Or.inl (mem_iUnion₂.2 ⟨i,hi,he⟩)) (e2 i w ⟨hw',hw⟩)
  · obtain ⟨i,hi,hw'⟩ := mem_iUnion₂.1 h
    exact biUnion_subset_biUnion_left (fun e he=>Or.inr (mem_iUnion₂.2 ⟨i,hi,he⟩)) (e2' i w ⟨hw',hw⟩)

/-- Every physical component of the true center hull complement
contains an escaping point. A hypothetical bounded cavity must be
inside a non-orbit Fatou component, and a radial path avoiding the
finitely many hull accesses necessarily reaches that component boundary. -/
theorem actual_hull_complement_meets_exterior {w : ℂ} (hw : w∉T) :
    (connectedComponentIn Tᶜ w∩Kᶜ).Nonempty := by
  have hTo : IsOpen Tᶜ := (trCompact hd hc M).isClosed.isOpen_compl
  let W := connectedComponentIn Tᶜ w
  have hWo : IsOpen W := hTo.connectedComponentIn
  have hwW : w∈W := mem_connectedComponentIn hw
  by_contra hcon
  have h1 : W⊆K := fun v hv=>by by_contra h;exact hcon ⟨v,hv,h⟩
  have h2 : W⊆interior K := interior_maximal h1 hWo
  let V := connectedComponentIn (interior K) w
  have hV : Comp K V := ⟨w,h2 hwW,rfl⟩
  have hwV : w∈V := mem_connectedComponentIn (h2 hwW)
  have hWV : W⊆V := hV.absorb isPreconnected_connectedComponentIn h2 ⟨w,hwW,hwV⟩
  have hne : ∀ i,V≠U d c i := fun i h=>hw (Or.inl ⟨i,subset_closure (h ▸ hwV)⟩)
  obtain ⟨E,hE,hE'⟩ := actual_hull_finite_rays hd hc M hV hne
  have hcV : IsCompact (closure V) := M.cont.compact.of_isClosed_subset isClosed_closure (M.cont.cl_sub hV)
  obtain ⟨ψ,p1,p2⟩ := exists_inv hcV (M.cont.cont V hV) (M.cont.inj V hV)
  rw [M.cont.im V hV] at p1
  have p3 : ∀ q∈closedBall (0:ℂ) 1,ψ q∈closure V ∧ M.φ V (ψ q)=q := fun q hq=>by
    rw [←M.cont.im V hV] at hq;obtain ⟨v,hv,rfl⟩ := hq;rw [p2 v hv];exact ⟨hv,rfl⟩
  have ho : IsOpen (ball (0:ℂ) 1∩ψ ⁻¹' W) :=
    (p1.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball hWo
  have hne' : (ball (0:ℂ) 1∩ψ ⁻¹' W).Nonempty := ⟨M.φ V w,by
    rw [←M.cont.im' V hV];exact ⟨w,hwV,rfl⟩,by rw [mem_preimage,p2 w (subset_closure hwV)];exact hwW⟩
  obtain ⟨q,hq,hqE⟩ : ∃ q∈ball (0:ℂ) 1∩ψ ⁻¹' W,q∉(⋃ e∈E,ray e)∪{0} := by
    by_contra! h
    refine (ho.measure_pos volume hne').ne' (measure_mono_null h (measure_union_null ?_ (by simp)))
    exact (measure_biUnion_null_iff hE.countable).2 fun e _=>ray_null e
  have hq0 : q≠0 := fun h=>hqE (Or.inr h)
  have hqn : 0<‖q‖ := norm_pos_iff.2 hq0
  have hq1 : ‖q‖<1 := by simpa using hq.1
  have ht : ∀ t∈Icc 1 ‖q‖⁻¹,(t:ℂ)*q∈closedBall (0:ℂ) 1 := fun t ht=>by
    rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith [ht.1])]
    calc t*‖q‖ ≤ ‖q‖⁻¹*‖q‖ := by gcongr;exact ht.2
      _=1 := inv_mul_cancel₀ hqn.ne'
  let S := (fun t : ℝ=>ψ (t*q)) '' Icc 1 ‖q‖⁻¹
  have h11 : (1:ℝ)≤‖q‖⁻¹ := (one_le_inv₀ hqn).2 hq1.le
  have hS : IsPreconnected S := isPreconnected_Icc.image _ (p1.comp (by fun_prop) ht)
  have hST : S⊆Tᶜ := by
    rintro _ ⟨t,h3,rfl⟩ h4
    have h5 := p3 _ (ht t h3)
    have h6 := hE' _ ⟨h4,h5.1⟩
    rw [h5.2] at h6
    obtain ⟨e,he,r,hr,h7⟩ := mem_iUnion₂.1 h6
    have ht0 : (0:ℝ)<t := by linarith [h3.1]
    refine hqE (Or.inl (mem_iUnion₂.2 ⟨e,he,r/t,div_nonneg hr ht0.le,?_⟩))
    have ht0' : (t:ℂ)≠0 := by exact_mod_cast ht0.ne'
    push_cast
    rw [div_mul_eq_mul_div,←h7];field_simp
  have hSW : S⊆W := by
    have h3 : ψ q∈S := ⟨1,⟨le_rfl,h11⟩,by simp⟩
    rw [show W=connectedComponentIn Tᶜ (ψ q) from connectedComponentIn_eq hq.2]
    exact hS.subset_connectedComponentIn h3 hST
  have h3 := p3 _ (ht _ ⟨h11,le_rfl⟩)
  have h4 : ψ (((‖q‖⁻¹:ℝ):ℂ)*q)∈V := hWV (hSW ⟨_,⟨h11,le_rfl⟩,rfl⟩)
  have h5 : M.φ V (ψ (((‖q‖⁻¹:ℝ):ℂ)*q))∈ball (0:ℂ) 1 := by
    rw [←M.cont.im' V hV];exact ⟨_,h4,rfl⟩
  rw [h3.2,mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hqn.ne'] at h5
  exact lt_irrefl _ h5

/-- The true regulated center hull is full, for every d≥2. -/
theorem actual_center_hull_full : IsPreconnected Tᶜ := by
  have hsub : T⊆K := fun _ h=>trFill hd hc M h
  obtain ⟨w₀,hw₀⟩ : Kᶜ.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty,compl_empty_iff] at h
    exact noncompact_univ ℂ (h ▸ M.cont.compact)
  refine isPreconnected_of_forall w₀ fun w hw=>?_
  obtain ⟨v,hv,hv'⟩ := actual_hull_complement_meets_exterior hd hc M hw
  exact ⟨connectedComponentIn Tᶜ w∪Kᶜ,union_subset (connectedComponentIn_subset _ _) (compl_subset_compl.2 hsub),Or.inr hw₀,Or.inl (mem_connectedComponentIn hw),
    IsPreconnected.union v hv hv' isPreconnected_connectedComponentIn M.cont.full⟩

/-- The actual hull is preconnected by genuine rooted regulated arcs. -/
theorem actual_center_hull_connected : IsPreconnected T := by
  refine isPreconnected_of_forall (0:ℂ) fun w hw=>?_
  obtain ⟨ha,-⟩ := M.cont.seg_spec arcFact (zeroFill hd hc) (trFill hd hc M hw)
  exact ⟨⟦0,w⟧,tr0 hd hc M hw,ha.left_mem,ha.right_mem,ha.isPreconnected⟩

end
end GeneralMultibrot.CenterPrimitiveHullFull
