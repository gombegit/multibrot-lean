/-
Private GeneralMultibrot research development.
Janiszewski for actual unbounded closed cuts with connected unbounded
intersection (in particular unions of disjoint marked stars joined
through the outer equipotential). This is what permits cell-by-sector
induction without assuming intersections of arbitrary open domains
are connected.
-/
module
public import GeneralMultibrot.ActualOldStarCells
public import GeneralMultibrot.TauCeti.Geometry.Manifold.Connected

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
namespace GeneralMultibrot.ActualStarCellIntersection
set_option maxHeartbeats 1800000

def invertedCut (p : ℂ) (S : Set ℂ) : Set ℂ :=
  insert 0 ((fun z : ℂ=>(z-p)⁻¹) '' S)

theorem mem_invertedCut_iff {p w : ℂ} {S : Set ℂ} :
    w∈invertedCut p S ↔ w=0 ∨ p+w⁻¹∈S := by
  rw [invertedCut,mem_insert_iff,TauCeti.image_inv_sub_eq_preimage_add_inv]
  rfl

theorem inv_image_off {p z : ℂ} {S : Set ℂ} (hz : z∉S) (hzp : z≠p) :
    (z-p)⁻¹∉invertedCut p S := by
  rw [mem_invertedCut_iff,inv_eq_zero,inv_inv,sub_eq_zero]
  simpa [add_sub_cancel_left,add_comm,sub_add_cancel] using (show ¬(z=p ∨ z∈S) from not_or_intro hzp hz)

theorem invertedCut_inter (p : ℂ) (S T : Set ℂ) :
    invertedCut p S∩invertedCut p T=invertedCut p (S∩T) := by
  ext w
  simp only [mem_inter_iff,mem_invertedCut_iff]
  tauto

theorem invertedCut_union (p : ℂ) (S T : Set ℂ) :
    invertedCut p S∪invertedCut p T=invertedCut p (S∪T) := by
  ext w
  simp only [mem_union,mem_invertedCut_iff]
  tauto

theorem invertedCut_compact {p : ℂ} {S : Set ℂ}
    (hS : IsClosed S) (hSu : ¬IsBounded S) (hp : p∉S) :
    IsCompact (invertedCut p S) := by
  have he : invertedCut p S=closure ((fun z : ℂ=>(z-p)⁻¹) '' S) := by
    rw [TauCeti.closure_image_inv_sub hSu,hS.closure_eq]
    rfl
  rw [he]
  apply IsBounded.isCompact_closure
  exact TauCeti.isBounded_image_inv_sub (by rwa [hS.closure_eq])

theorem invertedCut_connected {p : ℂ} {S : Set ℂ}
    (hS : IsClosed S) (hSc : IsPreconnected S) (hSu : ¬IsBounded S) (hp : p∉S) :
    IsPreconnected (invertedCut p S) := by
  have he : invertedCut p S=closure ((fun z : ℂ=>(z-p)⁻¹) '' S) := by
    rw [TauCeti.closure_image_inv_sub hSu,hS.closure_eq]
    rfl
  rw [he]
  have hcont : ContinuousOn (fun z : ℂ=>(z-p)⁻¹) S :=
    ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
      (fun z hz=>sub_ne_zero.mpr (fun h=>hp (by rwa [←h])))
  exact (hSc.image _ hcont).closure

theorem invert_component {p a b : ℂ} {S : Set ℂ}
    (hS : IsClosed S) (ha : a≠p) (hb : b≠p)
    (h : b∈connectedComponentIn Sᶜ a) :
    (b-p)⁻¹ ∈ connectedComponentIn (invertedCut p S)ᶜ ((a-p)⁻¹) := by
  let U := connectedComponentIn Sᶜ a
  have haU : a∈U := mem_connectedComponentIn (by
    by_contra hn
    have h0 := connectedComponentIn_eq_empty hn
    rw [h0] at h;exact h)
  have hU := hS.isOpen_compl.connectedComponentIn (x:=a)
  have hP : IsPreconnected (U\{p}) :=
    TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank (E:=ℂ)
      (by simp [rank_real_complex]) hU isPreconnected_connectedComponentIn
      isClosed_singleton (finite_singleton _).isDiscrete
  have hCont : ContinuousOn (fun z : ℂ=>(z-p)⁻¹) (U\{p}) :=
    ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) (fun z hz=>sub_ne_zero.mpr hz.2)
  have hSub : (fun z : ℂ=>(z-p)⁻¹) '' (U\{p}) ⊆ (invertedCut p S)ᶜ := by
    rintro _ ⟨z,hz,rfl⟩
    exact inv_image_off (connectedComponentIn_subset _ _ hz.1) hz.2
  exact (hP.image _ hCont).subset_connectedComponentIn
    (mem_image_of_mem _ ⟨haU,ha⟩) hSub (mem_image_of_mem _ ⟨h,hb⟩)

theorem un_invert_component {p a b : ℂ} {S : Set ℂ}
    (ha : a≠p) (hb : b≠p)
    (h : (b-p)⁻¹∈connectedComponentIn (invertedCut p S)ᶜ ((a-p)⁻¹)) :
    b∈connectedComponentIn Sᶜ a := by
  let U := connectedComponentIn (invertedCut p S)ᶜ ((a-p)⁻¹)
  have haU : (a-p)⁻¹∈U := mem_connectedComponentIn (by
    by_contra h0
    have hE := connectedComponentIn_eq_empty h0
    rw [hE] at h;exact h)
  have h0 (z : ℂ) (hz : z∈U) : z≠0 := by
    intro he;subst z
    exact connectedComponentIn_subset _ _ hz (mem_insert _ _)
  have hcont : ContinuousOn (fun z : ℂ=>p+z⁻¹) U :=
    continuousOn_const.add (ContinuousOn.inv₀ continuousOn_id h0)
  have hS : (fun z : ℂ=>p+z⁻¹) '' U ⊆ Sᶜ := by
    rintro _ ⟨z,hz,rfl⟩
    intro he
    exact connectedComponentIn_subset _ _ hz (mem_invertedCut_iff.2 (Or.inr he))
  have hIa : p+((a-p)⁻¹)⁻¹=a := by rw [inv_inv];ring
  have hIb : p+((b-p)⁻¹)⁻¹=b := by rw [inv_inv];ring
  exact (isPreconnected_connectedComponentIn.image _ hcont).subset_connectedComponentIn
    ⟨_,haU,hIa⟩ hS ⟨_,h,hIb⟩

/-- The compactification by inversion is a real proof of the two-cut
intersection theorem. The cut intersection may be noncompact, but must
be unbounded and connected. -/
theorem component_union_iff {S T : Set ℂ} (hS : IsClosed S) (hT : IsClosed T)
    (hC : IsPreconnected (S∩T)) (hU : ¬IsBounded (S∩T))
    {a b : ℂ} :
    b∈connectedComponentIn (S∪T)ᶜ a ↔
      b∈connectedComponentIn Sᶜ a ∧ b∈connectedComponentIn Tᶜ a := by
  constructor
  · intro h
    have ha : a∈(S∪T)ᶜ := by
      by_contra he
      rw [connectedComponentIn_eq_empty he] at h;exact h
    exact ⟨isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn ha) ((connectedComponentIn_subset _ _).trans (compl_subset_compl.2 subset_union_left)) h,
      isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn ha) ((connectedComponentIn_subset _ _).trans (compl_subset_compl.2 subset_union_right)) h⟩
  · rintro ⟨hSa,hTa⟩
    have haS : a∉S := by
      intro h;rw [connectedComponentIn_eq_empty (show a∉Sᶜ from fun he=>he h)] at hSa;exact hSa
    have haT : a∉T := by
      intro h;rw [connectedComponentIn_eq_empty (show a∉Tᶜ from fun he=>he h)] at hTa;exact hTa
    obtain ⟨r,hr,hrSub⟩ := Metric.mem_nhds_iff.1
      ((hS.union hT).isOpen_compl.mem_nhds (show a∉S∪T from not_or_intro haS haT))
    let p₀ := a+(r/3:ℝ)
    let p₁ := a+(2*r/3:ℝ)
    have hp₀a : p₀≠a := by
      intro h;have h' := congrArg Complex.re h
      dsimp [p₀] at h';simp at h';linarith
    have hp₁a : p₁≠a := by
      intro h;have h' := congrArg Complex.re h
      dsimp [p₁] at h';simp at h';linarith
    have hp₀p₁ : p₀≠p₁ := by
      intro h;have h' := congrArg Complex.re h
      dsimp [p₀,p₁] at h';simp at h';linarith
    have hp₀B : p₀∈ball a r := by
      rw [mem_ball_iff_norm];dsimp [p₀];rw [add_sub_cancel_left,Complex.norm_real,Real.norm_of_nonneg (by positivity)];linarith
    have hp₁B : p₁∈ball a r := by
      rw [mem_ball_iff_norm];dsimp [p₁];rw [add_sub_cancel_left,Complex.norm_real,Real.norm_of_nonneg (by positivity)];linarith
    obtain ⟨p, hpA,hpB,hpST⟩ : ∃ p : ℂ,p≠a∧p≠b∧p∉S∪T := by
      by_cases h : p₀=b
      · exact ⟨p₁,hp₁a,fun he=>hp₀p₁ (h.trans he.symm),hrSub hp₁B⟩
      · exact ⟨p₀,hp₀a,h,hrSub hp₀B⟩
    have hpS : p∉S := fun h=>hpST (Or.inl h)
    have hpT : p∉T := fun h=>hpST (Or.inr h)
    have hSc := invertedCut_compact hS (fun h=>hU (h.subset inter_subset_left)) hpS
    have hTc := invertedCut_compact hT (fun h=>hU (h.subset inter_subset_right)) hpT
    have hc' : IsPreconnected (invertedCut p S∩invertedCut p T) := by
      rw [invertedCut_inter]
      exact invertedCut_connected (hS.inter hT) hC hU (fun h=>hpS h.1)
    have hs := invert_component hS hpA.symm hpB.symm hSa
    have ht := invert_component hT hpA.symm hpB.symm hTa
    have h' := TauCeti.janiszewski hSc.isClosed hTc.isClosed hSc.isBounded hTc.isBounded hc' hs ht
    rw [invertedCut_union] at h'
    exact un_invert_component hpA.symm hpB.symm h'

end GeneralMultibrot.ActualStarCellIntersection
