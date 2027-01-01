module

public import GeneralMultibrot.PlaneCrossing
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! Degree-independent whole-copy passage and boundary bumping.
Adapted from pinned Apache-2.0 Kurik MLC/Record.lean and MLC/Crossing.lean
(commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296). The no-crossing
geometric input remains explicit; the open-closed step is actually proved
for every compact connected parameter set. -/

open Set Filter Topology Metric Complex

namespace GeneralMultibrot.WholeCopy

/-- The open-closed step. `N` is a continuum, `u` a continuous function on it. If the component of
`{u ≤ ρ}` that contains `a` has no point with `u = ρ`, then `u < ρ` on `N`. -/
theorem lt_of_component {N : Set ℂ} (hN : IsCompact N) (hconn : IsPreconnected N) {u : ℂ → ℝ}
    (hu : ContinuousOn u N) {a : ℂ} (ha : a ∈ N) {ρ : ℝ} (hau : u a ≤ ρ)
    (h : ∀ c ∈ connectedComponentIn {c ∈ N | u c ≤ ρ} a, u c ≠ ρ) :
    (∀ c ∈ N, u c < ρ) ∧ connectedComponentIn {c ∈ N | u c ≤ ρ} a = N := by
  have hlt : ∀ c ∈ N, u c < ρ := by
    have : CompactSpace N := isCompact_iff_compactSpace.1 hN
    have : PreconnectedSpace N := Subtype.preconnectedSpace hconn
    set K : Set ℂ := {c ∈ N | u c ≤ ρ}
    have hu' : Continuous fun x : N => u x := continuousOn_iff_continuous_domRestrict.1 hu
    have hK : IsCompact K := by
      have h1 : IsClosed {x : N | u x ≤ ρ} := isClosed_le hu' continuous_const
      have h2 : K = Subtype.val '' {x : N | u x ≤ ρ} := by
        ext c; constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨c, h1⟩, h2, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
      rw [h2]; exact h1.isCompact.image continuous_subtype_val
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    have haK : a ∈ K := ⟨ha, hau⟩
    have huK : Continuous fun x : K => u x :=
      continuousOn_iff_continuous_domRestrict.1 (hu.mono fun c hc => hc.1)
    let a' : K := ⟨a, haK⟩
    -- the level set misses the component, hence some clopen neighbourhood of it
    have hB : IsCompact {x : K | u x = ρ} := (isClosed_eq huK continuous_const).isCompact
    obtain ⟨F, hF, haF, hFB⟩ : ∃ F : Set K, IsClopen F ∧ a' ∈ F ∧ ∀ x ∈ F, u x ≠ ρ := by
      have hinter : Disjoint {x : K | u x = ρ}
          (⋂ s : {s : Set K // IsClopen s ∧ a' ∈ s}, (s : Set K)) := by
        rw [← connectedComponent_eq_iInter_isClopen, Set.disjoint_left]
        intro x hx hxc
        refine h x ?_ hx
        rw [connectedComponentIn_eq_image haK]
        exact mem_image_of_mem _ hxc
      obtain ⟨t, ht⟩ := hB.elim_finite_subfamily_closed
        (fun s : {s : Set K // IsClopen s ∧ a' ∈ s} => (s : Set K)) (fun s => s.2.1.isClosed) hinter
      refine ⟨⋂ s ∈ t, (s : Set K), isClopen_biInter_finset fun s _ => s.2.1,
        mem_iInter₂.2 fun s _ => s.2.2, fun x hx hxB => ?_⟩
      exact Set.disjoint_left.1 ht hxB hx
    -- it is clopen in `N`
    let G : Set N := {x | ∃ y ∈ F, (y : ℂ) = x}
    have hGc : IsClosed G := by
      have h1 : IsCompact (Subtype.val '' F : Set ℂ) :=
        hF.isClosed.isCompact.image continuous_subtype_val
      have h2 : G = Subtype.val ⁻¹' (Subtype.val '' F : Set ℂ) := by
        ext x; simp [G]
      rw [h2]; exact h1.isClosed.preimage continuous_subtype_val
    have hGo : IsOpen G := by
      obtain ⟨O, hO, hOF⟩ := isOpen_induced_iff.1 hF.isOpen
      have h2 : G = {x : N | (x : ℂ) ∈ O ∧ u x < ρ} := by
        ext x; constructor
        · rintro ⟨y, hy, hyx⟩
          have hy' : (y : ℂ) ∈ O := by rw [← hOF] at hy; exact hy
          exact ⟨hyx ▸ hy', hyx ▸ lt_of_le_of_ne y.2.2 (hFB y hy)⟩
        · rintro ⟨h1, h2⟩
          refine ⟨⟨x, x.2, h2.le⟩, ?_, rfl⟩
          rw [← hOF]; exact h1
      rw [h2]
      exact (hO.preimage continuous_subtype_val).inter (isOpen_lt hu' continuous_const)
    have hGu : G = univ := IsClopen.eq_univ ⟨hGc, hGo⟩ ⟨⟨a, ha⟩, a', haF, rfl⟩
    intro c hc
    obtain ⟨y, hy, hyc⟩ : (⟨c, hc⟩ : N) ∈ G := hGu ▸ mem_univ _
    have := lt_of_le_of_ne y.2.2 (hFB y hy)
    rwa [hyc] at this
  refine ⟨hlt, ?_⟩
  have e : {c ∈ N | u c ≤ ρ} = N := by
    ext c; exact ⟨fun h => h.1, fun h => ⟨h, (hlt c h).le⟩⟩
  rw [e]; exact hconn.connectedComponentIn ha

/-- "The whole copy" of Section 13.2. -/
theorem copy_subset {N : Set ℂ} (hN : IsCompact N) (hconn : IsPreconnected N) {μ ψ : ℂ → ℂ}
    (hμ : ContinuousOn μ N) {a ζ : ℂ} (ha : a ∈ N) (hμa : μ a = ζ) {ρ B : ℝ} (hρ : 0 < ρ)
    (hψd : ∀ w ∈ closedBall ζ ρ, DifferentiableAt ℂ ψ w) (hψ : ∀ w ∈ closedBall ζ ρ, ‖deriv ψ w‖ ≤ B)
    (hchart : ∀ c ∈ connectedComponentIn {c ∈ N | ‖μ c - ζ‖ ≤ ρ} a, c = ψ (μ c))
    (hclaim : ∀ c ∈ connectedComponentIn {c ∈ N | ‖μ c - ζ‖ ≤ ρ} a, c ≠ a → ‖μ c - ζ‖ < ρ) :
    N ⊆ closedBall a (B * ρ) := by
  have hu : ContinuousOn (fun c => ‖μ c - ζ‖) N := (hμ.sub continuousOn_const).norm
  have ha0 : ‖μ a - ζ‖ = 0 := by simp [hμa]
  obtain ⟨hlt, hQ⟩ := lt_of_component hN hconn hu ha (ρ := ρ) (by rw [ha0]; exact hρ.le)
    fun c hc => by
      rcases eq_or_ne c a with rfl | hca
      · rw [ha0]; exact hρ.ne
      · exact (hclaim c hc hca).ne
  intro c hc
  have hBn : 0 ≤ B := (norm_nonneg _).trans (hψ ζ (mem_closedBall_self hρ.le))
  have hc1 := hchart c (hQ.symm ▸ hc)
  have ha1 := hchart a (hQ.symm ▸ ha)
  have hmem : μ c ∈ closedBall ζ ρ := by rw [mem_closedBall_iff_norm]; exact (hlt c hc).le
  have h1 := (convex_closedBall ζ ρ).norm_image_sub_le_of_norm_deriv_le hψd hψ
    (mem_closedBall_self hρ.le) hmem
  rw [mem_closedBall_iff_norm]
  calc ‖c - a‖ = ‖ψ (μ c) - ψ ζ‖ := by rw [← hc1, ← hμa, ← ha1]
    _ ≤ B * ‖μ c - ζ‖ := h1
    _ ≤ B * ρ := by gcongr; exact (hlt c hc).le

/-! ## Boundary bumping (Lemma 2.5) -/

lemma isCompact_component {F : Set ℂ} (hF : IsCompact F) {a : ℂ} (ha : a ∈ F) :
    IsCompact (connectedComponentIn F a) := by
  refine hF.of_isClosed_subset (closure_subset_iff_isClosed.1 ?_) (connectedComponentIn_subset _ _)
  exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn ha))
    (closure_minimal (connectedComponentIn_subset _ _) hF.isClosed)

/-- [Jas26b, Lemma 2.5], deduced from `lt_of_component`. -/
theorem bump {K : Set ℂ} (hK : IsCompact K) (hc : IsPreconnected K) {u : ℂ → ℝ} (hu : ContinuousOn u K)
    {a b : ℂ} (ha : a ∈ K) (hb : b ∈ K) {ρ : ℝ} (hau : u a ≤ ρ) (hbu : ρ ≤ u b) :
    ∃ K' ⊆ K, IsCompact K' ∧ IsPreconnected K' ∧ a ∈ K' ∧ (∀ c ∈ K', u c ≤ ρ) ∧ ∃ c ∈ K', u c = ρ := by
  have haF : a ∈ {c ∈ K | u c ≤ ρ} := ⟨ha, hau⟩
  have hF : IsCompact {c ∈ K | u c ≤ ρ} :=
    hK.of_isClosed_subset (hu.preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic) fun c hc => hc.1
  refine ⟨connectedComponentIn {c ∈ K | u c ≤ ρ} a,
    fun c hc => (connectedComponentIn_subset _ _ hc).1, isCompact_component hF haF,
    isPreconnected_connectedComponentIn, mem_connectedComponentIn haF,
    fun c hc => (connectedComponentIn_subset _ _ hc).2, ?_⟩
  by_contra h
  push Not at h
  exact absurd hbu (not_le.2 ((lt_of_component hK hc hu ha hau h).1 b hb))

end GeneralMultibrot.WholeCopy
