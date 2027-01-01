/-
Private general-degree Multibrot.
A rigorous infinite-excursion replacement: use closed contact times and
actual lifted path components. No infinite product or limit of
homotopies is asserted. The proof works in any simply connected locally
path connected covering space; endpoint marks retain full deck class.
-/
module
public import Mathlib.Topology.Homotopy.Lifting
public import GeneralMultibrot.TauCeti.Topology.Homotopy.Path

@[expose] public section
open Set Filter Topology Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum

/-- A compact contact-time set cannot switch between two closed labels
without a genuine gap whose endpoints carry different labels. -/
lemma contact_constant {A B : Set I} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) (h0 : (0:I)∈A)
    (hgap : ∀ s∈A,∀ t∈B,s<t→(∀ u∈Ioo s t,u∉A∪B)→False) : B=∅ := by
  by_contra hne
  obtain ⟨t,ht,htmin⟩ := hB.isCompact.exists_isMinOn (nonempty_iff_ne_empty.mpr hne)
    continuous_subtype_val.continuousOn
  have ht0 : (0:I)<t := lt_of_le_of_ne (by exact t.2.1) (fun e=>disjoint_left.mp hAB h0 (e.symm ▸ ht))
  have hAS : IsCompact (A∩Iic t) := (hA.inter isClosed_Iic).isCompact
  obtain ⟨s,hs,hsmax⟩ := hAS.exists_isMaxOn ⟨0,h0,ht0.le⟩ continuous_subtype_val.continuousOn
  have hst : s<t := lt_of_le_of_ne hs.2 (fun e=>disjoint_left.mp hAB hs.1 (e.symm ▸ ht))
  exact hgap s hs.1 t ht hst (fun u hu => by
    rintro (h|h)
    · exact (not_le_of_gt hu.1) (hsmax ⟨h,hu.2.le⟩)
    · exact (not_le_of_gt hu.2) (htmin h))

/-- The other path components of an open set form an open set in the
cover. This is the clopen sheet label restricted to contact times. -/
lemma isOpen_other_path_components {E : Type*} [TopologicalSpace E]
    [LocallyPathConnectedSpace E] {O : Set E} (hO : IsOpen O) (e : E) :
    IsOpen (O\pathComponentIn O e) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  refine mem_of_superset ((hO.pathComponentIn x).mem_nhds (mem_pathComponentIn_self hx.1)) ?_
  intro y hy
  exact ⟨pathComponentIn_subset hy,fun h=>hx.2 (h.trans hy.symm)⟩

/-- Exact physical endpoint class survives arbitrarily many trivial
excursions. When the projected path touches a closed nonperiodic fan G
in an open replacement neighborhood D, suppose that each excursion
between consecutive contacts admits a fixed-end homotopy in the base to
a path in D. Then the complete path, however many contacts, is
fixed-end homotopic to a path in D. Crucially, the endpoints of its
actual lift remain in the same lifted path component, not just in the
same physical end. -/
theorem replace_all_excursions {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    [LocallyPathConnectedSpace E] [SimplyConnectedSpace E]
    {p : E→Y} (cov : IsCoveringMap p) {e₀ e₁ : E} (γ : Path e₀ e₁)
    {G D : Set Y} (hG : IsClosed G) (hGD : G⊆D) (hD : IsOpen D)
    (he₀ : p e₀∈G) (he₁ : p e₁∈G)
    (gap : ∀ s t : I, p (γ s)∈G→p (γ t)∈G→s<t→
      (∀ u∈Ioo s t,p (γ u)∉G)→
      ∃ β : Path (p (γ s)) (p (γ t)), (∀ u,β u∈D) ∧
        ((γ.subpath s t).map cov.continuous).Homotopic β) :
    ∃ β : Path (p e₀) (p e₁), (∀ u,β u∈D) ∧
      (γ.map cov.continuous).Homotopic β ∧
      e₁∈pathComponentIn (p⁻¹' D) e₀ := by
  let O := p⁻¹' D
  let C := pathComponentIn O e₀
  have hO : IsOpen O := hD.preimage cov.continuous
  have hC : IsOpen C := hO.pathComponentIn e₀
  have hOther : IsOpen (O\C) := isOpen_other_path_components hO e₀
  let S : Set I := (p∘γ)⁻¹' G
  let A : Set I := S∩γ⁻¹' C
  let B : Set I := S∩γ⁻¹' (O\C)
  have hS : IsClosed S := hG.preimage (cov.continuous.comp γ.continuous)
  have hSO : S⊆γ⁻¹' O := fun t ht=>hGD ht
  have hAS : A∪B=S := by
    ext t; constructor
    · rintro (h|h)
      · exact h.1
      · exact h.1
    · intro ht
      by_cases h : γ t∈C
      · exact Or.inl ⟨ht,h⟩
      · exact Or.inr ⟨ht,hSO ht,h⟩
  have hAB : Disjoint A B := disjoint_left.mpr fun t ht hu=>hu.2.2 ht.2
  have hAc : IsClosed A := by
    have e : A=S\γ⁻¹' (O\C) := by
      ext t
      constructor
      · exact fun h=>⟨h.1,fun he=>he.2 h.2⟩
      · exact fun h=>⟨h.1,by by_contra hn; exact h.2 ⟨hSO h.1,hn⟩⟩
    rw [e]; exact hS.sdiff (hOther.preimage γ.continuous)
  have hBc : IsClosed B := by
    have e : B=S\γ⁻¹' C := by
      ext t
      exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,hSO h.1,h.2⟩⟩
    rw [e]; exact hS.sdiff (hC.preimage γ.continuous)
  have h0 : (0:I)∈A := by
    change p (γ 0)∈G ∧ γ 0∈C
    rw [γ.source]
    exact ⟨he₀,mem_pathComponentIn_self (hGD he₀)⟩
  have hgap : ∀ s∈A,∀ t∈B,s<t→(∀ u∈Ioo s t,u∉A∪B)→False := by
    intro s hs t ht hst hnone
    obtain ⟨β,hβ,hHom⟩ := gap s t hs.1 ht.1 hst (fun u hu huG=>hnone u hu (hAS.symm ▸ huG))
    let g := γ.subpath s t
    have h₀ : β 0=p (γ s) := β.source
    let Γ := cov.liftPath β.toContinuousMap (γ s) h₀
    have hΓ0 : Γ 0=γ s := cov.liftPath_zero _ _ _
    have hL : cov.liftPath (g.map cov.continuous).toContinuousMap (γ s) (by simp [g]) = g.toContinuousMap := by
      symm
      exact (cov.eq_liftPath_iff' _).mpr ⟨rfl,g.source⟩
    have hEnd := cov.liftPath_apply_one_eq_of_homotopicRel hHom (γ s)
      (show (g.map cov.continuous) 0=p (γ s) by simp [g]) h₀
    change (cov.liftPath (g.map cov.continuous).toContinuousMap (γ s) (by simp [g])) 1=Γ 1 at hEnd
    rw [hL] at hEnd
    have hΓ1 : Γ 1=γ t := by simpa [Γ,g] using hEnd.symm
    have hΓO : ∀ u,Γ u∈O := fun u=>by
      change p (Γ u)∈D
      rw [show p (Γ u)=β u from congrFun (cov.liftPath_lifts β.toContinuousMap (γ s) h₀) u]
      exact hβ u
    have hJoined : JoinedIn O (γ s) (γ t) := ⟨⟨Γ,hΓ0,hΓ1⟩,hΓO⟩
    exact ht.2.2 (hs.2.trans hJoined)
  have hBzero := contact_constant hAc hBc hAB h0 hgap
  have h1 : (1:I)∈S := by change p (γ 1)∈G; simpa using he₁
  have h1A : (1:I)∈A := by
    have h := hAS.symm ▸ h1
    rcases h with h|h
    · exact h
    · rw [hBzero] at h; exact False.elim h
  have h1C : e₁∈C := by have e := h1A.2; simpa using e
  have h1C' := h1C
  obtain ⟨Γ,hΓ⟩ := h1C
  let β := Γ.map cov.continuous
  exact ⟨β,fun u=>hΓ u,(SimplyConnectedSpace.paths_homotopic γ Γ).map ⟨p,cov.continuous⟩,h1C'⟩

end GeneralMultibrot.CanonicalFullContinuum
