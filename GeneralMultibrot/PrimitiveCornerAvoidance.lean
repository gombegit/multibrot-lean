/-
SPDX-License-Identifier: Apache-2.0
Actual finite boundary-contact avoidance for an exterior access
component. The local connected-remainder branch property is a
structural physical regulated-hull input, not the desired angular
existence conclusion. Adapted from Kurik KahnTreeB.corner_big
and degree-independent plane separation.
-/
module

public import GeneralMultibrot.PrimitiveAccessExhaustion

@[expose] public section

open Set Filter Topology Function Metric
open GeneralMultibrot.PrimitiveExteriorAccess
open GeneralMultibrot.PrimitiveExteriorSeparation
open scoped Classical

namespace GeneralMultibrot.PrimitiveCornerAvoidance

noncomputable section

/-- Any preconnected subset of a finite set in a T1 space is a
subsingleton. -/
theorem finite_preconnected_subsingleton {X : Type*} [TopologicalSpace X] [T1Space X]
    {S F : Set X} (hS : IsPreconnected S) (hF : F.Finite) (hsub : S⊆F) :
    S.Subsingleton := by
  intro x hx y hy
  by_contra hne
  have hSf : S.Finite := hF.subset hsub
  let U : Set X := {x}
  let V : Set X := S\{x}
  have hU : IsClosed U := isClosed_singleton
  have hV : IsClosed V := (hSf.subset sdiff_subset).isClosed
  have hCover : S⊆U∪V := fun z hz=>by
    by_cases h : z=x
    · exact Or.inl h
    · exact Or.inr ⟨hz,h⟩
  obtain ⟨z,_,hzU,hzV⟩ := isPreconnected_closed_iff.1 hS U V hU hV hCover
    ⟨x,hx,rfl⟩ ⟨y,hy,⟨hy,Ne.symm hne⟩⟩
  exact hzV.2 hzU

/-- Every true boundary chart point lies on the physical frontier.
This follows from continuous approach by escaping positive heights. -/
theorem exterior_boundary_on_frontier {T : Set ℂ} {Ψ : ℝ×ℝ→ℂ}
    (E : ExteriorStrip T Ψ) (θ : ℝ) : Ψ (0,θ)∈frontier T := by
  have hT : Ψ (0,θ)∈T := E.boundary θ
  have hcont : ContinuousOn (fun x : ℝ=>Ψ (x,θ)) (Ici 0) :=
    E.cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx=>⟨hx,mem_univ _⟩)
  have ht := (hcont 0 le_rfl).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hcl : Ψ (0,θ)∈closure Tᶜ := mem_closure_of_tendsto ht (by
    filter_upwards [self_mem_nhdsWithin] with x hx using E.out x θ hx)
  exact ⟨subset_closure hT,by rw [closure_compl] at hcl; exact hcl⟩

/-- Two boundary rays landing outside C on opposite sides of two
rays landing in C cannot have their physical landing points joined
by a preconnected subset of T\C. This is a localized version of the
actual exterior no-alternation theorem. -/
theorem local_no_alternation {T C Y : Set ℂ} {r : ℝ→ℝ→ℂ}
    (E : RayModel r T)
    (hC : IsCompact C) (hCp : IsPreconnected C) (hCf : IsPreconnected Cᶜ)
    (hCT : C⊆T) (hY : Y⊆T\C) (hYp : IsPreconnected Y)
    {A B α β : ℝ}
    (hA : r A 0∈C) (hB : r B 0∈C)
    (hαY : r α 0∈Y) (hβY : r β 0∈Y)
    (hAα : A<α) (hαB : α<B) (hBβ : B<β) (hβA : β<A+1) : False := by
  have hα := (hY hαY).2
  have hβ := (hY hβY).2
  let S := Y∪fullRay r α∪fullRay r β
  have hRα : r α 0∈fullRay r α := ⟨0,le_rfl,rfl⟩
  have hRβ : r β 0∈fullRay r β := ⟨0,le_rfl,rfl⟩
  have hS : IsPreconnected S :=
    (hYp.union (r α 0) hαY hRα (E.ray_connected α)).union (r β 0)
      (Or.inl hβY) hRβ (E.ray_connected β)
  have hαA : Disjoint (fullRay r α) (fullRay r A) :=
    E.fullRay_disjoint_on_off hα hA (fun n h=>no_integer_turn hAα (by linarith) (-n) (by push_cast; linarith))
  have hαB' : Disjoint (fullRay r α) (fullRay r B) :=
    E.fullRay_disjoint_on_off hα hB (fun n h=>no_integer_turn hαB (by linarith) n h)
  have hβA' : Disjoint (fullRay r β) (fullRay r A) :=
    E.fullRay_disjoint_on_off hβ hA
      (fun n h=>no_integer_turn (hAα.trans (hαB.trans hBβ)) hβA (-n) (by push_cast; linarith))
  have hβB : Disjoint (fullRay r β) (fullRay r B) :=
    E.fullRay_disjoint_on_off hβ hB
      (fun n h=>no_integer_turn hBβ (by linarith) (-n) (by push_cast; linarith))
  have hdisj : S⊆(C∪(fullRay r A∪fullRay r B))ᶜ := by
    rintro w ((hw|hw)|hw) (hc|(ha|hb))
    · exact (hY hw).2 hc
    · obtain ⟨t,ht,he⟩ := ha
      rcases ht.eq_or_lt with hz|hp
      · exact (hY hw).2 (he ▸ (hz ▸ hA))
      · exact E.out A t hp (he.symm ▸ (hY hw).1)
    · obtain ⟨t,ht,he⟩ := hb
      rcases ht.eq_or_lt with hz|hp
      · exact (hY hw).2 (he ▸ (hz ▸ hB))
      · exact E.out B t hp (he.symm ▸ (hY hw).1)
    · exact E.fullRay_offC hCT hα hw hc
    · exact disjoint_left.1 hαA hw ha
    · exact disjoint_left.1 hαB' hw hb
    · exact E.fullRay_offC hCT hβ hw hc
    · exact disjoint_left.1 hβA' hw ha
    · exact disjoint_left.1 hβB hw hb
  exact E.separate_angular_sides GeneralMultibrot.PlanarTopologyFacts.janiszewski_second
    GeneralMultibrot.PlanarTopologyFacts.janiszewski_first
    GeneralMultibrot.PlanarTopologyFacts.simple_arc_full hC hCp hCf hCT hA hB
    (hAα.trans hαB) (hBβ.trans hβA) ⟨hAα,hαB⟩ ⟨hBβ,hβA⟩ one_pos one_pos hS
      (Or.inl (Or.inr ⟨1,zero_le_one,rfl⟩)) (Or.inr ⟨1,zero_le_one,rfl⟩) hdisj

/-- The physical local branch property at C: nearby off-disk points
of the hull belong to a common preconnected subset of T\C.
This is the exact finite regulated geometry condition propagated in
the primitive center model. -/
def LocalBranchConnected (T C : Set ℂ) : Prop :=
  ∀ x∈C∩frontier T, ∃ δ>0,
    ∀ y∈T\C, ∀ y'∈T\C, dist y x<δ → dist y' x<δ →
      ∃ Y⊆T\C, IsPreconnected Y ∧ y∈Y ∧ y'∈Y

/-- Every actual angular access component has a representative
whose boundary landing avoids any prescribed finite set. This
derives safe finite-contact avoidance from the local branch property
and actual ray separation. -/
theorem corner_avoids_finite {T C : Set ℂ} {Ψ : ℝ×ℝ→ℂ}
    (E : ExteriorStrip T Ψ) (R : RayModel (fun θ t=>Ψ (t,θ)) T)
    (hC : IsCompact C) (hCp : IsPreconnected C) (hCf : IsPreconnected Cᶜ)
    (hCT : C⊆T) (hBranch : LocalBranchConnected T C)
    (hDifferent : ∀ x∈C∩frontier T, ∃ θ∈boundaryAngles Ψ C, Ψ (0,θ)≠x)
    (_hne : ∃ θ, θ∉boundaryAngles Ψ C)
    {θ₀ : ℝ} (h₀ : θ₀∈boundaryAngles Ψ C) (F : Set ℂ) (hF : F.Finite) :
    ∃ θ, uIcc θ₀ θ⊆boundaryAngles Ψ C ∧ Ψ (0,θ)∉F := by
  by_contra! hbad
  let S := boundaryAngles Ψ C
  let x := Ψ (0,θ₀)
  have hx : x∈C∩frontier T := ⟨h₀,exterior_boundary_on_frontier E θ₀⟩
  have hConst (θ : ℝ) (ht : uIcc θ₀ θ⊆S) : Ψ (0,θ)=x := by
    have hPre : IsPreconnected ((fun θ : ℝ=>Ψ (0,θ)) '' uIcc θ₀ θ) :=
      (by rw [uIcc]; exact isPreconnected_Icc : IsPreconnected (uIcc θ₀ θ)).image _
        E.boundary_continuous.continuousOn
    have hSub : (fun θ : ℝ=>Ψ (0,θ)) '' uIcc θ₀ θ⊆F := by
      rintro _ ⟨u,hu,rfl⟩
      apply hbad u
      exact (uIcc_subset_uIcc_left hu).trans ht
    exact finite_preconnected_subsingleton hPre hF hSub
      (mem_image_of_mem _ right_mem_uIcc) (mem_image_of_mem _ left_mem_uIcc)
  obtain ⟨θ₁,hθ₁,hθ₁x⟩ := hDifferent x hx
  obtain ⟨n,hn₁,hn₂⟩ := ExteriorStrip.shifted_fundamental θ₀ θ₁
  let θ := θ₁-(n:ℝ)
  have hθr : θ∈Ico θ₀ (θ₀+1) := ⟨by dsimp [θ]; linarith,
    by dsimp [θ]; push_cast at hn₂; linarith⟩
  have hθmem : θ∈S := by
    change θ₁-(n:ℝ)∈boundaryAngles Ψ C
    simpa [sub_eq_add_neg] using (E.boundaryAngles_period (C:=C) θ₁ (-n)).mpr hθ₁
  have hθx : Ψ (0,θ)≠x := by
    dsimp [θ]
    have hp := E.period 0 θ₁ (-n)
    push_cast at hp
    rw [sub_eq_add_neg]
    exact hp ▸ hθ₁x
  have hθr' : θ₀<θ := lt_of_le_of_ne hθr.1 (fun he=>hθx (he.symm ▸ (rfl : Ψ (0,θ₀)=x)))
  obtain ⟨δ,hδ,hConn⟩ := hBranch x hx
  let ε := min δ (dist (Ψ (0,θ)) x)
  have hε : 0<ε := lt_min hδ (dist_pos.mpr hθx)
  let Q : Set ℝ := (fun θ : ℝ=>Ψ (0,θ)) ⁻¹' ball x ε
  have hQ : IsOpen Q := isOpen_ball.preimage E.boundary_continuous
  have hθOff : θ∉Q := fun he=>(not_lt_of_ge (min_le_right _ _)) (mem_ball.mp he)
  have hθOff' : θ-1∉Q := by
    intro he
    apply hθOff
    change Ψ (0,θ-1)∈ball x ε at he
    have hp := E.period 0 θ (-1)
    push_cast at hp
    have hp' : Ψ (0,θ-1)=Ψ (0,θ) := by simpa [sub_eq_add_neg] using hp
    rwa [hp'] at he
  have hSclosed : IsClosed S := E.boundaryAngles_closed hC.isClosed
  have hConnQ (u : ℝ) (hu : uIcc θ₀ u⊆S) : u∈Q := by
    change dist (Ψ (0,u)) x<ε
    rw [hConst u hu,dist_self]
    exact hε
  -- Gaps between θ₀ and θ, and between θ−1 and θ₀, must exist since
  -- neither endpoint θ nor θ−1 belongs to Q.
  have hrightGap : ∃ u∉S, θ₀<u := by
    by_contra! hh
    apply hθOff
    apply hConnQ θ
    rw [uIcc_of_le hθr.1]
    intro u hu
    rcases hu.1.eq_or_lt with h|h
    · exact h ▸ h₀
    · exact by_contra fun hn=>not_le_of_gt h (hh u hn)
  have hleftGap : ∃ u∉S,u<θ₀ := by
    by_contra! hh
    apply hθOff'
    apply hConnQ (θ-1)
    rw [uIcc_of_ge (by linarith [hθr.2])]
    intro u hu
    rcases hu.2.eq_or_lt with h|h
    · exact h.symm ▸ h₀
    · exact by_contra fun hn=>not_le_of_gt h (hh u hn)
  obtain ⟨α,hα,hαL,hαQ⟩ := angular_gap_left hSclosed hQ h₀
    (fun u hu hI=>hConnQ u (by rwa [uIcc_of_ge hu])) hleftGap
  obtain ⟨β,hβ,hβR,hβQ⟩ := angular_gap_right hSclosed hQ h₀
    (fun u hu hI=>hConnQ u (by rwa [uIcc_of_le hu])) hrightGap
  have hβθ : β<θ := by
    by_contra! h
    exact hθOff (hβQ ⟨hθr.1,h⟩)
  have hθα : θ-1<α := by
    by_contra! h
    exact hθOff' (hαQ ⟨h,by linarith [hθr.2]⟩)
  have hαNear : dist (Ψ (0,α)) x<δ :=
    (mem_ball.mp (hαQ ⟨le_rfl,hαL.le⟩)).trans_le (min_le_left _ _)
  have hβNear : dist (Ψ (0,β)) x<δ :=
    (mem_ball.mp (hβQ ⟨hβR.le,le_rfl⟩)).trans_le (min_le_left _ _)
  obtain ⟨Y,hY,hYp,hαY,hβY⟩ := hConn (Ψ (0,α))
    ⟨E.boundary α,hα⟩ (Ψ (0,β)) ⟨E.boundary β,hβ⟩ hαNear hβNear
  have hαPlus : Ψ (0,α+1)=Ψ (0,α) := by simpa using E.period 0 α (1:ℤ)
  exact local_no_alternation R hC hCp hCf hCT hY hYp h₀ hθmem hβY
    (hαPlus.symm ▸ hαY) hβR hβθ (by linarith) (by linarith)

end
end GeneralMultibrot.PrimitiveCornerAvoidance
