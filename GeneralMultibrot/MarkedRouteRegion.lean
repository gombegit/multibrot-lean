/-
Private general-degree Multibrot.
Reference Kaarel Kurik, mandelbrot-mlc
1927e00ddc59c199d6968d699b3ab8f20c5e8296,
MLC/RectFactD.lean §3, SurfaceCoverA.lean §1 and RectFact.lean,
Apache-2.0. The route region's relative openness and continuous
endpoint coordinates are derived from actual two-sided collars.
-/
module
public import GeneralMultibrot.CollaredRouteRectangle

@[expose] public section

open Set Filter Topology Function
open scoped unitInterval
noncomputable section
namespace GeneralMultibrot.MarkedRouteRegion
open GeneralMultibrot.BoundaryCollarPush
open GeneralMultibrot.MarkedRectangleBoundary
open GeneralMultibrot.LiftedRectangleFill
open GeneralMultibrot.PlaneUniversalCover
open GeneralMultibrot.CollaredRouteRectangle

variable {X : Type*} [TopologicalSpace X] {S : Set X}

/-- the parameter of a path on the circle minus the forbidden point is continuous -/
lemma param_cont {C : BoundaryCollarPush.Ring X} {h : I → X} (hc : Continuous h) {τ : I → ℝ} (h1 : ∀ s, τ s ∈ Ioo (0 : ℝ) 1) (h2 : ∀ s, h s = C.c (τ s)) : Continuous τ := by
  rw [continuous_iff_continuousAt]
  intro s V hV
  obtain ⟨V', hV', ho, hm⟩ := mem_nhds_iff.1 (inter_mem hV (Ioo_mem_nhds (h1 s).1 (h1 s).2))
  have h3 : C.E '' (V' ×ˢ Ioo (-1) 1) ∈ 𝓝 (h s) := (C.opn _ (prod_mono (subset_univ _) subset_rfl) (ho.prod isOpen_Ioo)).mem_nhds ⟨(τ s, 0), ⟨hm, by norm_num⟩, (h2 s).symm⟩
  show ∀ᶠ s' in 𝓝 s, τ s' ∈ V
  filter_upwards [hc.continuousAt h3] with s' hs'
  obtain ⟨⟨t, r⟩, ⟨ht, hr⟩, he⟩ := hs'
  obtain rfl : r = 0 := (C.inj _ _ _ hr 0 (by norm_num) (he.trans (h2 s'))).1
  have h4 : t = τ s' := C.c_injOn (hV' ht).2 (h1 s') (he.trans (h2 s'))
  exact h4 ▸ (hV' ht).1

/-- **Neighborhoods of the base.** Let `Op` be an open set in the interior of `S` that contains every connected set that it meets and that misses the circle `C` and the closed set `Q`. If the
closure of `Op` contains a point of `C` off `Q`, then `Op` with an arc of `C` is a neighborhood of this point in `S`. -/
lemma base_nhds {C : BoundaryCollarPush.Ring X} (sC : Side S C) {Q Op : Set X} (hQ : IsClosed Q) (hO : Op ⊆ interior S)
    (hA : ∀ A : Set X, IsPreconnected A → A ⊆ interior S → Disjoint A (range C.c ∪ Q) → (A ∩ Op).Nonempty → A ⊆ Op) {J : Set ℝ} (hJ : IsOpen J) {t : ℝ} (ht : t ∈ J) (htQ : C.c t ∉ Q)
    (hcl : C.c t ∈ closure Op) : ∃ N, IsOpen N ∧ C.c t ∈ N ∧ N ∩ S ⊆ Op ∪ C.c '' J := by
  have h1 : IsOpen (Dm ∩ C.E ⁻¹' Qᶜ) := C.cont.isOpen_inter_preimage Dm_open hQ.isOpen_compl
  have h2 : ((Dm ∩ C.E ⁻¹' Qᶜ) ∩ (J ×ˢ univ)) ∈ 𝓝 ((t, 0) : ℝ × ℝ) := (h1.inter (hJ.prod isOpen_univ)).mem_nhds ⟨⟨⟨trivial, by norm_num⟩, htQ⟩, ht, trivial⟩
  obtain ⟨ε, hε, h3⟩ := Metric.mem_nhds_iff.1 h2
  rw [← ball_prod_same] at h3
  have hsub : Metric.ball t ε ×ˢ Metric.ball (0 : ℝ) ε ⊆ Dm := fun z hz => (h3 hz).1.1
  have hN : IsOpen (C.E '' (Metric.ball t ε ×ˢ Metric.ball (0 : ℝ) ε)) := C.opn _ hsub (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hm : C.c t ∈ C.E '' (Metric.ball t ε ×ˢ Metric.ball (0 : ℝ) ε) := ⟨(t, 0), ⟨Metric.mem_ball_self hε, Metric.mem_ball_self hε⟩, rfl⟩
  let B : Set (ℝ × ℝ) := Metric.ball t ε ×ˢ (Metric.ball (0 : ℝ) ε ∩ Ioi 0)
  have hB : B ⊆ Metric.ball t ε ×ˢ Metric.ball (0 : ℝ) ε := prod_mono subset_rfl inter_subset_left
  have hBc : IsPreconnected (C.E '' B) := ((convex_ball t ε).prod ((convex_ball (0 : ℝ) ε).inter (convex_Ioi 0))).isPreconnected.image _ (C.cont.mono (hB.trans hsub))
  have hpos : ∀ s r, (s, r) ∈ B → C.E (s, r) ∈ interior S := fun s r h => side_int sC s ⟨h.2.2, (hsub (hB h)).2.2⟩
  have hAO : C.E '' B ⊆ Op := by
    refine hA _ hBc (by rintro _ ⟨⟨s, r⟩, h, rfl⟩; exact hpos s r h) ?_ ?_
    · rw [disjoint_left]
      rintro _ ⟨⟨s, r⟩, h, rfl⟩ (⟨s', h'⟩ | h')
      · have := (C.inj _ _ 0 (by norm_num) _ (hsub (hB h)).2 h').1
        have h5 : (0 : ℝ) < r := h.2.2
        exact h5.ne this
      · exact (h3 (hB h)).1.2 h'
    · obtain ⟨y, ⟨⟨s, r⟩, h, rfl⟩, hy⟩ := mem_closure_iff_nhds.1 hcl _ (hN.mem_nhds hm)
      have h4 : 0 ≤ r := (sC s r (hsub h).2).1 (interior_subset (hO hy))
      have h5 : r ≠ 0 := by rintro rfl; exact (side_bd sC s).2 (hO hy)
      exact ⟨_, ⟨(s, r), ⟨h.1, h.2, lt_of_le_of_ne h4 h5.symm⟩, rfl⟩, hy⟩
  refine ⟨_, hN, hm, ?_⟩
  rintro _ ⟨⟨⟨s, r⟩, h, rfl⟩, hS⟩
  rcases ((sC s r (hsub h).2).1 hS).eq_or_lt with h4 | h4
  · right; exact ⟨s, (h3 h).2.1, by rw [← h4]; rfl⟩
  · left; exact hAO ⟨(s, r), ⟨h.1, h.2, h4⟩, rfl⟩


/-- An actual continuous coordinate on a marked circle cut at its
forbidden point, derived from the physical collar, rather than an
assumed endpoint parametrization. -/
theorem exists_marked_parameter {C : BoundaryCollarPush.Ring X} (h : C(unitInterval,X))
    (hm : ∀ t, h t ∈ C.o) : ∃ u : C(unitInterval,ℝ),
      (∀ t, u t ∈ Ioo 0 1) ∧ ∀ t, h t = C.c (u t) := by
  choose u hu he using hm
  exact ⟨⟨u,param_cont h.continuous hu (fun t => (he t).symm)⟩,hu,fun t => (he t).symm⟩

/-- Actual relative-open rectangle in the collared surface. -/
structure RouteRectangle (S bas rof : Set X) (a b : unitInterval → X)
    (Φ : Sq → X) : Prop where
  cont : Continuous Φ
  inj : Injective Φ
  sub : ∀ z, Φ z ∈ S
  left : ∀ y, Φ (0,y) = a y
  right : ∀ y, Φ (1,y) = b y
  base : (fun t => Φ (t,0)) '' Ioo 0 1 = bas
  roof : (fun t => Φ (t,1)) '' Ioo 0 1 = rof
  opn : IsOpen (Φ '' Os)
  rel : ∃ O, IsOpen O ∧ Φ '' (Ioo 0 1 ×ˢ univ) = O ∩ S

variable [T2Space X]

/-- A physical connected set avoiding the four sides of a genuine
embedded disk cannot leave its open part once it meets that part. -/
theorem stay_in_open_rectangle {Φ : Sq → X} (hc : Continuous Φ)
    (ho : IsOpen (Φ '' Os)) {A : Set X} (hA : IsPreconnected A)
    (hmiss : ∀ z ∉ Os, Φ z ∉ A)
    (hmeet : (A ∩ Φ '' Os).Nonempty) : A ⊆ Φ '' Os := by
  have hclosed := (isCompact_range hc).isClosed
  refine hA.subset_left_of_subset_union ho hclosed.isOpen_compl ?_ ?_ hmeet
  · exact disjoint_left.mpr (fun x hx hx' => hx' (image_subset_range _ _ hx))
  · intro x hx
    by_cases h : x ∈ range Φ
    · obtain ⟨z,rfl⟩ := h
      have hz : z ∈ Os := by by_contra hn; exact hmiss z hn hx
      exact .inl (mem_image_of_mem _ hz)
    · exact .inr h

/-- The complete KL Lemma 2.1 topological marked proper homotopy
rectangle in a collared planar covering surface, including relative
openness when its vertical sides are omitted and both marked endpoint
intervals are retained. No exterior escape, connectedness trapping,
Schoenflies, or universal cover is postulated. -/
theorem actual_proper_homotopy_rectangle (hX : PlaneCov X)
    (hSurf : Surf S) (C₀ C₁ : BoundaryCollarPush.Ring X)
    (s₀ : Side S C₀) (s₁ : Side S C₁)
    (hCC : Disjoint (range C₀.c) (range C₁.c))
    (H : C(Sq,X)) (hH : ∀ z, H z ∈ S)
    (h₀ : ∀ t, H (t,0) ∈ C₀.o) (h₁ : ∀ t, H (t,1) ∈ C₁.o)
    (ha : Arc S C₀ C₁ (fun t => H (0,t)))
    (hb : Arc S C₀ C₁ (fun t => H (1,t)))
    (hab : Disjoint (range fun t => H (0,t)) (range fun t => H (1,t)))
    {u₀ u₁ v₀ v₁ : ℝ} (hu₀ : u₀ ∈ Ioo 0 1) (hu₁ : u₁ ∈ Ioo 0 1)
    (hv₀ : v₀ ∈ Ioo 0 1) (hv₁ : v₁ ∈ Ioo 0 1)
    (ha₀ : H (0,0) = C₀.c u₀) (hb₀ : H (1,0) = C₀.c u₁)
    (ha₁ : H (0,1) = C₁.c v₀) (hb₁ : H (1,1) = C₁.c v₁) :
    ∃ Φ, RouteRectangle S (C₀.c '' uIoo u₀ u₁) (C₁.c '' uIoo v₀ v₁)
      (fun t => H (0,t)) (fun t => H (1,t)) Φ := by
  let T₀ : C(unitInterval,X) := ⟨fun t => H (t,0),
    H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let T₁ : C(unitInterval,X) := ⟨fun t => H (t,1),
    H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  obtain ⟨u,hu,bu⟩ := exists_marked_parameter T₀ h₀
  obtain ⟨v,hv,bv⟩ := exists_marked_parameter T₁ h₁
  have eu₀ : u 0 = u₀ := C₀.c_injOn (hu 0) hu₀ ((bu 0).symm.trans ha₀)
  have eu₁ : u 1 = u₁ := C₀.c_injOn (hu 1) hu₁ ((bu 1).symm.trans hb₀)
  have ev₀ : v 0 = v₀ := C₁.c_injOn (hv 0) hv₀ ((bv 0).symm.trans ha₁)
  have ev₁ : v 1 = v₁ := C₁.c_injOn (hv 1) hv₁ ((bv 1).symm.trans hb₁)
  have une : u₀ ≠ u₁ := fun h => disjoint_left.mp hab ⟨0,rfl⟩
    ⟨0,by change H (1,0) = H (0,0); rw [ha₀,hb₀,h]⟩
  have vne : v₀ ≠ v₁ := fun h => disjoint_left.mp hab ⟨1,rfl⟩
    ⟨1,by change H (1,1) = H (0,1); rw [ha₁,hb₁,h]⟩
  obtain ⟨Φ,hc,hi,hl,hr,hb',ht',hOi,hS,hopen⟩ :=
    rectangle_in_collared_surface_open hX hSurf C₀ C₁ s₀ s₁ hCC H hH
      u v hu hv bu bv ha hb hab
  have hbase (t : unitInterval) : Φ (t,0) = C₀.c (lin u₀ u₁ t) := by rw [hb',eu₀,eu₁]
  have hroof (t : unitInterval) : Φ (t,1) = C₁.c (lin v₀ v₁ t) := by rw [ht',ev₀,ev₁]
  have ebase : (fun t => Φ (t,0)) '' Ioo 0 1 = C₀.c '' uIoo u₀ u₁ := by
    simp only [hbase]; rw [← lin_image une,image_image]
  have eroof : (fun t => Φ (t,1)) '' Ioo 0 1 = C₁.c '' uIoo v₀ v₁ := by
    simp only [hroof]; rw [← lin_image vne,image_image]
  let O := Φ '' Os
  let W := Φ '' (Ioo 0 1 ×ˢ (univ : Set unitInterval))
  have hOS : O ⊆ interior S := by rintro _ ⟨z,hz,rfl⟩; exact hOi hz
  have hW : O ⊆ W := image_mono (prod_mono subset_rfl (subset_univ _))
  have hWS : W ⊆ S := (image_subset_range _ _).trans hS
  have Φcl : ∀ z, Φ z ∈ closure O := by
    intro z
    have h1 : closure Os = univ := by
      rw [Os,closure_prod_eq,closure_Ioo zero_ne_one]
      exact eq_univ_of_forall fun w => ⟨w.1.2,w.2.2⟩
    exact image_closure_subset_closure_image hc (mem_image_of_mem _ (h1 ▸ mem_univ z))
  have T₀W : C₀.c '' uIoo u₀ u₁ ⊆ W := by
    rw [← ebase]
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨(t,0),⟨ht,trivial⟩,rfl⟩
  have T₁W : C₁.c '' uIoo v₀ v₁ ⊆ W := by
    rw [← eroof]
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨(t,1),⟨ht,trivial⟩,rfl⟩
  let L := range fun t => H (0,t)
  let R := range fun t => H (1,t)
  have hL : IsCompact L := isCompact_range ha.cont
  have hR : IsCompact R := isCompact_range hb.cont
  have cc : ∀ s t, C₀.c s ≠ C₁.c t :=
    fun s t h => disjoint_left.mp hCC ⟨s,rfl⟩ ⟨t,h.symm⟩
  have hbound (z : Sq) (hz : z ∉ Os) :
      Φ z ∈ (L ∪ R) ∪ (range C₀.c ∪ range C₁.c) := by
    rcases bd_cases hz with h | h | h | h
    · rw [h,hl]; exact .inl (.inl ⟨_,rfl⟩)
    · rw [h,hr]; exact .inl (.inr ⟨_,rfl⟩)
    · rw [h,hbase]; exact .inr (.inl ⟨_,rfl⟩)
    · rw [h,hroof]; exact .inr (.inr ⟨_,rfl⟩)
  have hzBase (t : unitInterval) (ht : t ∈ Ioo 0 1) :
      C₀.c (lin u₀ u₁ t) ∉ (L ∪ R) ∪ range C₁.c := by
    rintro ((⟨y,hy⟩ | ⟨y,hy⟩) | ⟨y,hy⟩)
    · have he : Φ (0,y) = Φ (t,0) := by rw [hl,hbase]; exact hy
      exact ht.1.ne' (congrArg Prod.fst (hi he)).symm
    · have he : Φ (1,y) = Φ (t,0) := by rw [hr,hbase]; exact hy
      exact ht.2.ne (congrArg Prod.fst (hi he)).symm
    · exact cc _ y hy.symm
  have hzRoof (t : unitInterval) (ht : t ∈ Ioo 0 1) :
      C₁.c (lin v₀ v₁ t) ∉ (L ∪ R) ∪ range C₀.c := by
    rintro ((⟨y,hy⟩ | ⟨y,hy⟩) | ⟨y,hy⟩)
    · have he : Φ (0,y) = Φ (t,1) := by rw [hl,hroof]; exact hy
      exact ht.1.ne' (congrArg Prod.fst (hi he)).symm
    · have he : Φ (1,y) = Φ (t,1) := by rw [hr,hroof]; exact hy
      exact ht.2.ne (congrArg Prod.fst (hi he)).symm
    · exact cc y _ hy
  have hAO {A : Set X} (hA : IsPreconnected A)
      (hdis : Disjoint A ((L ∪ R) ∪ (range C₀.c ∪ range C₁.c)))
      (hmeet : (A ∩ O).Nonempty) : A ⊆ O :=
    stay_in_open_rectangle hc hopen hA (fun z hz h =>
      disjoint_left.mp hdis h (hbound z hz)) hmeet
  have hN : ∀ x ∈ W, ∃ N, IsOpen N ∧ x ∈ N ∧ N ∩ S ⊆ W := by
    rintro _ ⟨⟨t,y⟩,⟨ht,-⟩,rfl⟩
    rcases eq_or_ne y 0 with rfl | hy
    · have ht' : lin u₀ u₁ t ∈ uIoo u₀ u₁ := by
        rw [← lin_image une]; exact mem_image_of_mem _ ht
      rw [hbase]
      obtain ⟨N,hNo,hN0,hNS⟩ := base_nhds s₀ ((hL.union hR).union (c_compact C₁)).isClosed hOS
        (fun A hA _ hd hm => hAO hA (by
          rw [disjoint_left] at hd ⊢
          rintro x hx (h | h | h)
          · exact hd hx (.inr (.inl h))
          · exact hd hx (.inl h)
          · exact hd hx (.inr (.inr h))) hm)
        isOpen_Ioo ht' (hzBase t ht) (by rw [← hbase]; exact Φcl _)
      exact ⟨N,hNo,hN0,hNS.trans (union_subset hW T₀W)⟩
    · rcases eq_or_ne y 1 with rfl | hy'
      · have ht' : lin v₀ v₁ t ∈ uIoo v₀ v₁ := by
          rw [← lin_image vne]; exact mem_image_of_mem _ ht
        rw [hroof]
        obtain ⟨N,hNo,hN0,hNS⟩ := base_nhds s₁ ((hL.union hR).union (c_compact C₀)).isClosed hOS
          (fun A hA _ hd hm => hAO hA (by
            rw [disjoint_left] at hd ⊢
            rintro x hx (h | h | h)
            · exact hd hx (.inr (.inl h))
            · exact hd hx (.inr (.inr h))
            · exact hd hx (.inl h)) hm)
          isOpen_Ioo ht' (hzRoof t ht) (by rw [← hroof]; exact Φcl _)
        exact ⟨N,hNo,hN0,hNS.trans (union_subset hW T₁W)⟩
      · exact ⟨O,hopen,mem_image_of_mem _ ⟨ht,unitInterval.pos_iff_ne_zero.mpr hy,
            unitInterval.lt_one_iff_ne_one.mpr hy'⟩,inter_subset_left.trans hW⟩
  refine ⟨Φ,hc,hi,fun z => hS (mem_range_self z),hl,hr,ebase,eroof,hopen,?_⟩
  refine ⟨⋃₀ {N | IsOpen N ∧ N ∩ S ⊆ W},isOpen_sUnion fun N h => h.1,?_⟩
  apply Subset.antisymm
  · intro x hx
    obtain ⟨N,hNo,hNx,hNS⟩ := hN x hx
    exact ⟨⟨N,⟨hNo,hNS⟩,hNx⟩,hWS hx⟩
  · rintro x ⟨⟨N,⟨-,hNS⟩,hNx⟩,hxS⟩
    exact hNS ⟨hNx,hxS⟩

end GeneralMultibrot.MarkedRouteRegion
