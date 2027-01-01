/-
SPDX-License-Identifier: Apache-2.0
Pinned Kaarel Kurik mandelbrot-mlc, 1927e00ddc59c199d6968d699b3ab8f20c5e8296.
Generic parts PlaneRestA (two_arcs), KahnTreeBase (LC), ModelFactsD
(component one-contact). JordanFact is discharged by checked TauCeti
Jordan separation/fill, not a hypothesis. No quadratic dynamics.
-/
module
public import GeneralMultibrot.PrimitivePathArcs
public import GeneralMultibrot.TauCeti.Topology.JordanCurve.Interval

@[expose] public section
set_option autoImplicit true
set_option maxHeartbeats 5000000

open Set Filter Topology Metric Complex Function TauCeti
open GeneralMultibrot.PrimitiveRegulatedCore
namespace GeneralMultibrot.PrimitiveRegulatedTopology
noncomputable section

lemma two_arcs {x z : ℂ} {A B : Set ℂ} (hxz : x ≠ z) (hA : Arc x z A) (hB : Arc x z B) (hAB : A ∩ B = {x, z}) :
    ∃ J : ℝ → ℂ, ContinuousOn J (Icc 0 1) ∧ J 0 = J 1 ∧ InjOn J (Ico 0 1) ∧ J '' Icc 0 1 = A ∪ B := by
  -- arcs parametrized by `[0, 1]`
  have par : ∀ {x z : ℂ} {A : Set ℂ}, x ≠ z → Arc x z A → ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = z ∧ γ '' Icc 0 1 = A := by
    rintro x z A hxz ⟨γ, a, b, hab, h1, h2, h3, h4, h5⟩
    have hab' : a < b := lt_of_le_of_ne hab fun h => hxz (by rw [← h3, ← h4, h])
    have hd : 0 < b - a := by linarith
    have hm : MapsTo (fun t : ℝ => a + t * (b - a)) (Icc 0 1) (Icc a b) := fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    refine ⟨fun t => γ (a + t * (b - a)), h1.comp (by fun_prop) hm, fun s hs t ht h => ?_, by simp [h3], by simp [h4], ?_⟩
    · have := h2 (hm hs) (hm ht) h
      exact mul_right_cancel₀ hd.ne' (add_left_cancel this)
    · rw [← h5]; ext w; constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨_, hm ht, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨(s - a) / (b - a), ⟨div_nonneg (by linarith [hs.1]) hd.le, (div_le_one hd).2 (by linarith [hs.2])⟩, by beta_reduce; rw [div_mul_cancel₀ _ hd.ne']; congr 1; ring⟩
  obtain ⟨α, a1, a2, a3, a4, a5⟩ := par hxz hA
  obtain ⟨β, b1, b2, b3, b4, b5⟩ := par hxz.symm hB.symm
  have m1 : ∀ t : ℝ, t ∈ Icc (0 : ℝ) (1 / 2) → 2 * t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have m2 : ∀ t : ℝ, t ∈ Icc (1 / 2 : ℝ) 1 → 2 * t - 1 ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set J : ℝ → ℂ := fun t => if t ≤ 1 / 2 then α (2 * t) else β (2 * t - 1) with hJ
  have j1 : ∀ t ∈ Icc (0 : ℝ) (1 / 2), J t = α (2 * t) := fun t ht => ite_eq_left ht.2
  have j2 : ∀ t ∈ Icc (1 / 2 : ℝ) 1, J t = β (2 * t - 1) := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · rw [j1 t ⟨by linarith [ht.1], h.symm.le⟩, ← h]; norm_num [a4, b3]
    · exact ite_eq_right (not_le.2 h)
  have hU : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  have cross : ∀ s ∈ Icc (0 : ℝ) (1 / 2), ∀ t ∈ Icc (1 / 2 : ℝ) 1, J s = J t → s = t ∨ (s = 0 ∧ t = 1) := fun s hs t ht h => by
    rw [j1 s hs, j2 t ht] at h
    have h1 : α (2 * s) ∈ A ∩ B := ⟨a5 ▸ mem_image_of_mem α (m1 s hs), h ▸ b5 ▸ mem_image_of_mem β (m2 t ht)⟩
    rw [hAB] at h1
    rcases h1 with h1 | h1
    · right
      have e1 := a2 (m1 s hs) (left_mem_Icc.2 zero_le_one) (h1.trans a3.symm)
      have e2 := b2 (m2 t ht) (right_mem_Icc.2 zero_le_one) ((h.symm.trans h1).trans b4.symm)
      constructor <;> linarith
    · left
      have h1 : α (2 * s) = z := h1
      have e1 := a2 (m1 s hs) (right_mem_Icc.2 zero_le_one) (h1.trans a4.symm)
      have e2 := b2 (m2 t ht) (left_mem_Icc.2 zero_le_one) ((h.symm.trans h1).trans b3.symm)
      linarith
  refine ⟨J, ?_, ?_, ?_, ?_⟩
  · rw [hU]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (a1.comp (by fun_prop) m1).congr j1
    · exact (b1.comp (by fun_prop) m2).congr j2
  · rw [j1 0 (by norm_num), j2 1 (by norm_num)]; norm_num [a3, b4]
  · intro s hs t ht h
    rcases le_total s (1 / 2) with k | k <;> rcases le_total t (1 / 2) with k' | k'
    · rw [j1 s ⟨hs.1, k⟩, j1 t ⟨ht.1, k'⟩] at h; linarith [a2 (m1 s ⟨hs.1, k⟩) (m1 t ⟨ht.1, k'⟩) h]
    · rcases cross s ⟨hs.1, k⟩ t ⟨k', ht.2.le⟩ h with e | e
      · exact e
      · exact absurd e.2 ht.2.ne
    · rcases cross t ⟨ht.1, k'⟩ s ⟨k, hs.2.le⟩ h.symm with e | e
      · exact e.symm
      · exact absurd e.2 hs.2.ne
    · rw [j2 s ⟨k, hs.2.le⟩, j2 t ⟨k', ht.2.le⟩] at h; linarith [b2 (m2 s ⟨k, hs.2.le⟩) (m2 t ⟨k', ht.2.le⟩) h]
  · rw [hU, image_union]; congr 1
    · rw [← a5]; ext w; constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨_, m1 t ht, (j1 t ht).symm⟩
      · rintro ⟨s, hs, rfl⟩
        have : s / 2 ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact ⟨_, this, by rw [j1 _ this]; congr 1; ring⟩
    · rw [← b5]; ext w; constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨_, m2 t ht, (j2 t ht).symm⟩
      · rintro ⟨s, hs, rfl⟩
        have : (s + 1) / 2 ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact ⟨_, this, by rw [j2 _ this]; congr 1; ring⟩


/-- The actual planar Jordan property for two arcs in an arbitrary
compact full set, from the verified bounded complementary component. -/
theorem jordanFact : JordanFact := by
  intro K hK hKf x z A B hxz hA hB hAB hABK
  obtain ⟨J,hJ,hJclose,hJinj,hJimage⟩ := two_arcs hxz hA hB hAB
  have hC : IsJordanCurve (A∪B) := hJimage ▸ isJordanCurve_image_Icc one_pos hJ hJclose hJinj
  have hFull : filledHull K=K := by
    apply filledHull_eq_self hKf
    intro hb
    exact NormedSpace.unbounded_univ ℝ ℂ (by rw [←union_compl_self K];exact hK.isBounded.union hb)
  let D := filledHull (A∪B)\(A∪B)
  have hD : D⊆interior K := by
    change filledHull (A∪B)\(A∪B)⊆interior K
    rw [←hC.interior_filledHull]
    exact interior_mono ((filledHull_mono hABK).trans hFull.le)
  obtain ⟨v,hv⟩ := hC.nonempty_filledHull_sdiff
  let V := connectedComponentIn (interior K) v
  have hDV : D⊆V := hC.isConnected_filledHull_sdiff.isPreconnected.subset_connectedComponentIn hv hD
  refine ⟨V,⟨v,hD hv,rfl⟩,?_⟩
  have hcl : closure D=filledHull (A∪B) := hC.closure_filledHull_sdiff
  exact (show A∪B⊆closure D from hcl.symm ▸ subset_filledHull).trans (closure_mono hDV)

/-- local connectedness of a subset of the plane -/
def LC (S : Set ℂ) : Prop := ∀ u ∈ S, ∀ O ∈ 𝓝 u, ∃ N ⊆ O ∩ S, IsPreconnected N ∧ u ∈ N ∧ N ∈ 𝓝[S] u

lemma LC.union {S S' : Set ℂ} (h : LC S) (h' : LC S') (hS : IsClosed S) (hS' : IsClosed S') : LC (S ∪ S') := by
  intro u hu O hO
  have bot : ∀ {S : Set ℂ}, IsClosed S → u ∉ S → 𝓝[S] u = ⊥ := fun hS h => by rwa [← notMem_closure_iff_nhdsWithin_eq_bot, hS.closure_eq]
  rw [nhdsWithin_union]
  by_cases h1 : u ∈ S <;> by_cases h2 : u ∈ S'
  · obtain ⟨N, n1, n2, n3, n4⟩ := h u h1 O hO
    obtain ⟨N', m1, m2, m3, m4⟩ := h' u h2 O hO
    exact ⟨N ∪ N', union_subset (n1.trans (inter_subset_inter_right _ subset_union_left)) (m1.trans (inter_subset_inter_right _ subset_union_right)), n2.union u n3 m3 m2, Or.inl n3,
      mem_sup.2 ⟨mem_of_superset n4 subset_union_left, mem_of_superset m4 subset_union_right⟩⟩
  · obtain ⟨N, n1, n2, n3, n4⟩ := h u h1 O hO
    exact ⟨N, n1.trans (inter_subset_inter_right _ subset_union_left), n2, n3, by rw [bot hS' h2, sup_bot_eq]; exact n4⟩
  · obtain ⟨N, n1, n2, n3, n4⟩ := h' u h2 O hO
    exact ⟨N, n1.trans (inter_subset_inter_right _ subset_union_right), n2, n3, by rw [bot hS h1, bot_sup_eq]; exact n4⟩
  · exact (hu.elim h1 h2).elim

lemma LC.space {S : Set ℂ} (h : LC S) : LocallyConnectedSpace S := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  rintro ⟨u, hu⟩ O hO
  obtain ⟨O', hO', hs⟩ := mem_nhds_subtype _ _ _ |>.1 hO
  obtain ⟨N, n1, n2, n3, n4⟩ := h u hu O' hO'
  refine ⟨Subtype.val ⁻¹' N, preimage_coe_mem_nhds_subtype.2 n4, ?_, fun w hw => hs (n1 hw).1⟩
  rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe, inter_eq_right.2 (n1.trans inter_subset_right)]
  exact n2

/-- The subspace formulation of local connectivity gives the relative
neighborhood connectedness used in the finite regulated model. -/
theorem LC.of_space {S : Set ℂ} (h : LocallyConnectedSpace S) : LC S := by
  intro u hu O hO
  obtain ⟨V,hsub,hVo,hx,hVc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 h
    ⟨u,hu⟩ (Subtype.val ⁻¹' O) (continuous_subtype_val.continuousAt.preimage_mem_nhds hO)
  obtain ⟨O',hOp,rfl⟩ := isOpen_induced_iff.1 hVo
  refine ⟨S∩O',?_,?_,⟨hu,hx⟩,?_⟩
  · intro w hw
    exact ⟨hsub (show (⟨w,hw.1⟩ : S)∈Subtype.val ⁻¹' O' from hw.2),hw.1⟩
  · rw [←Subtype.image_preimage_coe]
    exact hVc.isPreconnected.image _ continuous_subtype_val.continuousOn
  · exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hOp.mem_nhds hx))

variable {K V W : Set ℂ}
/-- in a locally connected set the components of relatively open sets are relatively open -/
lemma comp_rel (hK : LC K) {O : Set ℂ} (hO : IsOpen O) (w : ℂ) : ∃ O', IsOpen O' ∧ K ∩ O' = connectedComponentIn (K ∩ O) w := by
  set D := connectedComponentIn (K ∩ O) w with hD
  have hDs : D ⊆ K ∩ O := connectedComponentIn_subset _ _
  refine ⟨⋃₀ {U | IsOpen U ∧ K ∩ U ⊆ D}, isOpen_sUnion fun U hU => hU.1, Subset.antisymm ?_ fun u hu => ⟨(hDs hu).1, ?_⟩⟩
  · rintro u ⟨hu, U, hU, huU⟩; exact hU.2 ⟨hu, huU⟩
  · obtain ⟨N, n1, n2, n3, n4⟩ := hK u (hDs hu).1 O (hO.mem_nhds (hDs hu).2)
    have h1 : N ⊆ D := by
      rw [hD, connectedComponentIn_eq hu]
      exact n2.subset_connectedComponentIn n3 fun y hy => ⟨(n1 hy).2, (n1 hy).1⟩
    obtain ⟨U, hU, huU, hUN⟩ := mem_nhdsWithin.1 n4
    exact mem_sUnion.2 ⟨U, ⟨hU, fun y hy => h1 (hUN ⟨hy.2, hy.1⟩)⟩, huU⟩

/-- an arc from a component `C` of `K \ V̄` to a point near `x ∈ V̄ ∩ C̄` -/
lemma reach (hAF : ArcFact) (hKc : IsCompact K) (hK : LC K) {F : Set ℂ} (hF : IsClosed F) (hFK : F ⊆ K) {w x : ℂ} (hxF : x ∈ F) (hx : x ∈ closure (connectedComponentIn (K \ F) w)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c ∈ connectedComponentIn (K \ F) w, ∃ x' ∈ F, x' ∈ ball x ε ∧ ∃ A ⊆ K, Arc c x' A ∧ A ∩ F = {x'} := by
  set C := connectedComponentIn (K \ F) w
  have hCs : C ⊆ K \ F := connectedComponentIn_subset _ _
  obtain ⟨O', o1, o2⟩ := comp_rel hK (isOpen_ball (x := x) (ε := ε)) x
  have hxD : x ∈ connectedComponentIn (K ∩ ball x ε) x := mem_connectedComponentIn ⟨hFK hxF, mem_ball_self hε⟩
  have hxO : x ∈ O' := by rw [← o2] at hxD; exact hxD.2
  obtain ⟨c, hc, hcC⟩ := mem_closure_iff.1 hx O' o1 hxO
  have hcD : c ∈ K ∩ O' := ⟨(hCs hcC).1, hc⟩
  obtain ⟨A, hA, hA'⟩ := hAF K hKc hK.space O' o1 (by rw [o2]; exact isPreconnected_connectedComponentIn) c hcD x ⟨hFK hxF, hxO⟩
  obtain ⟨x', hx', A', k1, k2, k3⟩ := hA'.first hF hxF
  have h1 : A ⊆ K ∩ ball x ε := hA.trans (by rw [o2]; exact connectedComponentIn_subset _ _)
  exact ⟨c, hcC, x', hx', (h1 (k1 k2.right_mem)).2, A', k1.trans (h1.trans inter_subset_left), k2, k3⟩

/-- **The field `one`** -/
theorem one (hJo : JordanFact) (hAF : ArcFact) (hKc : IsCompact K) (hK : LC K) (hKf : IsPreconnected Kᶜ) (hV : Comp K V) {g : ℂ → ℂ} (hgc : ContinuousOn g (closedBall 0 1)) (hgi : InjOn g (closedBall 0 1))
    (hgV : g '' ball 0 1 = V) (hcl : g '' closedBall 0 1 = closure V)
    {w : ℂ} : (closure (connectedComponentIn (K \ closure V) w) ∩ closure V).Subsingleton := by
  rintro x ⟨hx, hxV⟩ y ⟨hy, hyV⟩
  by_contra hne
  have hF : closure V ⊆ K := closure_minimal hV.sub hKc.isClosed
  have hd : 0 < dist x y / 2 := half_pos (dist_pos.2 hne)
  obtain ⟨c, hc, x', hx', hxb, A, hAK, hA, hAF'⟩ := reach hAF hKc hK isClosed_closure hF hxV hx hd
  obtain ⟨c', hc', y', hy', hyb, A', hAK', hA', hAF''⟩ := reach hAF hKc hK isClosed_closure hF hyV hy hd
  have hne' : x' ≠ y' := fun h => by
    have h1 := mem_ball.1 hxb
    have h2 := mem_ball.1 hyb
    rw [← h] at h2
    linarith [dist_triangle_left x y x']
  set C := connectedComponentIn (K \ closure V) w
  have hCs : C ⊆ K \ closure V := connectedComponentIn_subset _ _
  obtain ⟨O', o1, o2⟩ := comp_rel hK (isClosed_closure (s := V)).isOpen_compl w
  have o2 : K ∩ O' = C := o2
  obtain ⟨E, hE, hE'⟩ := hAF K hKc hK.space O' o1 (by rw [o2]; exact isPreconnected_connectedComponentIn) c (o2 ▸ hc) c' (o2 ▸ hc')
  rw [o2] at hE
  obtain ⟨E₁, e1, e2⟩ := hA.symm.triangle hE'
  obtain ⟨E₂, e3, e4⟩ := e2.triangle hA'
  have hEs : E₂ ⊆ (A ∪ E) ∪ A' := e3.trans (union_subset_union_left _ e1)
  have hEK : E₂ ⊆ K := hEs.trans (union_subset (union_subset hAK (hE.trans (hCs.trans sdiff_subset))) hAK')
  have hEV : E₂ ∩ closure V ⊆ {x', y'} := by
    rintro v ⟨hv, hvV⟩
    rcases hEs hv with (h | h) | h
    · left; have : v ∈ A ∩ closure V := ⟨h, hvV⟩; rwa [hAF'] at this
    · exact absurd hvV (hCs (hE h)).2
    · right; have : v ∈ A' ∩ closure V := ⟨h, hvV⟩; rwa [hAF''] at this
  -- the arc through `V`
  obtain ⟨b, hb, hbx⟩ : x' ∈ g '' closedBall 0 1 := hcl ▸ hx'
  obtain ⟨b', hb', hby⟩ : y' ∈ g '' closedBall 0 1 := hcl ▸ hy'
  obtain ⟨l, l1, l2, l3, l4, -, l5, l6⟩ := exists_leg (p := b) (q := b') (by rintro rfl; exact hne' (hbx.symm.trans hby)) (mem_closedBall_zero_iff.1 hb) (mem_closedBall_zero_iff.1 hb')
  have hlm : MapsTo l (Icc 0 1) (closedBall 0 1) := fun t ht => mem_closedBall_zero_iff.2 (l5 t ht)
  have hB : Arc x' y' ((g ∘ l) '' Icc 0 1) := ⟨g ∘ l, 0, 1, zero_le_one, hgc.comp l1 hlm, hgi.comp l2 hlm, by simp [l3, hbx], by simp [l4, hby], rfl⟩
  have hBV : (g ∘ l) '' Icc 0 1 ⊆ closure V := by rintro _ ⟨t, ht, rfl⟩; exact hcl ▸ mem_image_of_mem _ (hlm ht)
  obtain ⟨W, hW, hW'⟩ := hJo K hKc hKf x' y' E₂ _ hne' e4 hB
    (Subset.antisymm (fun v hv => hEV ⟨hv.1, hBV hv.2⟩) (by rintro v (rfl | rfl); exacts [⟨e4.left_mem, hB.left_mem⟩, ⟨e4.right_mem, hB.right_mem⟩])) (union_subset hEK (hBV.trans hF))
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmid : g (l (1 / 2)) ∈ V := hgV ▸ mem_image_of_mem _ (mem_ball_zero_iff.2 (l6 _ ⟨by norm_num, by norm_num⟩))
  have hVW : V = W := by
    by_contra h
    exact disjoint_left.1 (hV.disj hW h) hmid (hW' (Or.inr ⟨1 / 2, hhalf, rfl⟩))
  subst hVW
  -- the first arc would consist of its ends
  obtain ⟨γ, s, t, hst, k1, k2, k3, k4, k5⟩ := e4
  have hst' : s < t := lt_of_le_of_ne hst fun h => hne' (by rw [← k3, ← k4, h])
  have m0 : (s + t) / 2 ∈ Icc s t := ⟨by linarith, by linarith⟩
  have hm : γ ((s + t) / 2) ∈ E₂ := k5 ▸ mem_image_of_mem _ m0
  rcases hEV ⟨hm, hW' (Or.inl hm)⟩ with h | h
  · have := k2 m0 (left_mem_Icc.2 hst) (h.trans k3.symm); linarith
  · have := k2 m0 (right_mem_Icc.2 hst) ((mem_singleton_iff.1 h).trans k4.symm); linarith


end
end GeneralMultibrot.PrimitiveRegulatedTopology
