/-
Private general-degree Multibrot, proper marked route rectangles.
Reference: Kurik mandelbrot-mlc 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
MLC/RectFact.lean, Apache-2.0; Kahn–Lyubich Annals 169 (2009), Lemma 2.1.
Combines checked boundary push, universal cover, sliding lifts and
Schoenflies. No new axiom, no assumed universal cover or exterior escape.
-/
module
public import GeneralMultibrot.BoundaryCollarPush

@[expose] public section

open Set Filter Topology Function
open scoped unitInterval
noncomputable section
namespace GeneralMultibrot.CollaredRouteRectangle
open GeneralMultibrot.BoundaryCollarPush
open GeneralMultibrot.LiftedRectangleFill
open GeneralMultibrot.MarkedRectangleBoundary
open GeneralMultibrot.PlaneUniversalCover

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- The physical complement created by pushing the finite boundary
collars cannot be trapped inside any compact subset of the chosen
open component of the surface interior. -/
theorem pushed_exterior_escapes {S Y : Set X} {g : X ≃ₜ X}
    (hYS : Y ⊆ interior S)
    (hYsub : ∀ A : Set X, IsPreconnected A → A ⊆ interior S →
      (∃ x ∈ A, x ∈ Y) → A ⊆ Y)
    (g3 : ∀ m ∈ interior S, m ∉ g '' S →
      ∃ A : Set X, IsPreconnected A ∧ m ∈ A ∧ A ⊆ interior S ∧
        Disjoint A (g '' S) ∧ ∃ q ∈ closure A, q ∉ interior S) :
    ExteriorEscapes (Subtype.val ⁻¹' (g '' S) : Set Y) := by
  intro y hy
  obtain ⟨A,hA,hyA,hAS,hdis,q,hq,hqS⟩ := g3 y (hYS y.2) hy
  have hAY := hYsub A hA hAS ⟨y,hyA,y.2⟩
  have hEq : Subtype.val '' (Subtype.val ⁻¹' A : Set Y) = A := by
    rw [Subtype.image_preimage_coe]
    exact inter_eq_right.mpr hAY
  refine ⟨Subtype.val ⁻¹' A, IsInducing.subtypeVal.isPreconnected_image.mp ?_,hyA,?_,?_⟩
  · rw [hEq]; exact hA
  · intro x hx
    exact fun h => disjoint_left.mp hdis hx h
  · intro K hK hAK
    have hsub : A ⊆ Subtype.val '' K := by
      rw [← hEq]
      exact image_mono hAK
    have hc : IsClosed (Subtype.val '' K : Set X) := (hK.image continuous_subtype_val).isClosed
    obtain ⟨x,hx,rfl⟩ := closure_minimal hsub hc hq
    exact hqS (hYS x.2)

/-- Exactly the true proper marked route rectangle between disjoint
physical arcs in a collared planar covering surface. The homotopy may
touch the boundary and its endpoint tracks may backtrack, but are
confined to the specified marked intervals (no full boundary turn).
The returned rectangle is an embedding and all open-square points lie
in the actual region's interior. -/
theorem rectangle_in_collared_surface_open (hX : PlaneCov X)
    {S : Set X} (hSurf : Surf S) (C₀ C₁ : BoundaryCollarPush.Ring X)
    (s₀ : Side S C₀) (s₁ : Side S C₁)
    (hCC : Disjoint (range C₀.c) (range C₁.c))
    (H : C(Sq,X)) (hH : ∀ z, H z ∈ S)
    (u v : C(unitInterval,ℝ))
    (hu : ∀ t, u t ∈ Ioo 0 1) (hv : ∀ t, v t ∈ Ioo 0 1)
    (h₀ : ∀ t, H (t,0) = C₀.c (u t))
    (h₁ : ∀ t, H (t,1) = C₁.c (v t))
    (ha : Arc S C₀ C₁ (fun t => H (0,t)))
    (hb : Arc S C₀ C₁ (fun t => H (1,t)))
    (hab : Disjoint (range fun t => H (0,t)) (range fun t => H (1,t))) :
    ∃ Ψ : Sq → X, Continuous Ψ ∧ Injective Ψ ∧
      (∀ t, Ψ (0,t) = H (0,t)) ∧ (∀ t, Ψ (1,t) = H (1,t)) ∧
      (∀ t, Ψ (t,0) = C₀.c (lin (u 0) (u 1) t)) ∧
      (∀ t, Ψ (t,1) = C₁.c (lin (v 0) (v 1) t)) ∧
      MapsTo Ψ Os (interior S) ∧ range Ψ ⊆ S ∧ IsOpen (Ψ '' Os) := by
  obtain ⟨π,hπ⟩ := hX.loc
  let : LocallyPathConnectedSpace X := hπ.locallyPathConnectedSpace
  let K := range H ∪ (range C₀.c ∪ range C₁.c)
  have hK : IsCompact K := (isCompact_range H.continuous).union
    ((c_compact C₀).union (c_compact C₁))
  have hKS : K ⊆ S := union_subset (by rintro _ ⟨z,rfl⟩; exact hH z) (union_subset
    (by rintro _ ⟨s,rfl⟩; exact (side_bd s₀ s).1)
    (by rintro _ ⟨s,rfl⟩; exact (side_bd s₁ s).1))
  obtain ⟨g,g1,g2,g3⟩ := exists_push hSurf hK hKS
  have gH : ∀ z, g (H z) ∈ interior S := fun z =>
    g2 _ (.inl ⟨z,rfl⟩)
  have gC₀ : ∀ s, g (C₀.c s) ∈ interior S := fun s =>
    g2 _ (.inr (.inl ⟨s,rfl⟩))
  have gC₁ : ∀ s, g (C₁.c s) ∈ interior S := fun s =>
    g2 _ (.inr (.inr ⟨s,rfl⟩))
  let Y := connectedComponentIn (interior S) (g (H (0,0)))
  have hYo : IsOpen Y := isOpen_interior.connectedComponentIn
  have hYS : Y ⊆ interior S := connectedComponentIn_subset _ _
  have hYsub : ∀ A : Set X, IsPreconnected A → A ⊆ interior S →
      (∃ x ∈ A, x ∈ Y) → A ⊆ Y := by
    rintro A hA hAS ⟨x,hx,hxY⟩
    change x ∈ connectedComponentIn (interior S) (g (H (0,0))) at hxY
    change A ⊆ connectedComponentIn (interior S) (g (H (0,0)))
    rw [connectedComponentIn_eq hxY]
    exact hA.subset_connectedComponentIn hx hAS
  have y0 : g (H (0,0)) ∈ Y := mem_connectedComponentIn (gH _)
  have yH : ∀ z, g (H z) ∈ Y := fun z =>
    hYsub (range fun z => g (H z)) (isPreconnected_range (g.continuous.comp H.continuous))
      (by rintro _ ⟨w,rfl⟩; exact gH w) ⟨_,⟨_,rfl⟩,y0⟩ ⟨z,rfl⟩
  have yC₀ : ∀ s, g (C₀.c s) ∈ Y := fun s =>
    hYsub (range fun t => g (C₀.c t)) (isPreconnected_range (g.continuous.comp (c_cont C₀)))
      (by rintro _ ⟨t,rfl⟩; exact gC₀ t)
      ⟨g (C₀.c (u 0)),⟨u 0,rfl⟩,by rw [← h₀ 0]; exact y0⟩ ⟨s,rfl⟩
  have yC₁ : ∀ s, g (C₁.c s) ∈ Y := fun s =>
    hYsub (range fun t => g (C₁.c t)) (isPreconnected_range (g.continuous.comp (c_cont C₁)))
      (by rintro _ ⟨t,rfl⟩; exact gC₁ t)
      ⟨g (C₁.c (v 0)),⟨v 0,rfl⟩,by rw [← h₁ 0]; exact yH (0,1)⟩ ⟨s,rfl⟩
  let : PathConnectedSpace Y := isPathConnected_iff_pathConnectedSpace.mp
    (hYo.isConnected_iff_isPathConnected.mp ⟨⟨_,y0⟩,isPreconnected_connectedComponentIn⟩)
  obtain ⟨p,hp,hps⟩ := exists_univ hX hYo
  let A : C(Sq,Y) := ⟨fun z => ⟨g (H z), yH z⟩,(g.continuous.comp H.continuous).subtype_mk _⟩
  let B₀ : C(ℝ,Y) := ⟨fun t => ⟨g (C₀.c t),yC₀ t⟩,(g.continuous.comp (c_cont C₀)).subtype_mk _⟩
  let B₁ : C(ℝ,Y) := ⟨fun t => ⟨g (C₁.c t),yC₁ t⟩,(g.continuous.comp (c_cont C₁)).subtype_mk _⟩
  have he₀ : ∀ t, A (t,0) = B₀ (u t) := fun t => Subtype.ext (congrArg g (h₀ t))
  have he₁ : ∀ t, A (t,1) = B₁ (v t) := fun t => Subtype.ext (congrArg g (h₁ t))
  have huv₀ : u 0 ≠ u 1 := fun h => disjoint_left.mp hab
    ⟨0,rfl⟩ ⟨0,by change H (1,0) = H (0,0); rw [h₀ 1,← h,h₀ 0]⟩
  have huv₁ : v 0 ≠ v 1 := fun h => disjoint_left.mp hab
    ⟨1,rfl⟩ ⟨1,by change H (1,1) = H (0,1); rw [h₁ 1,← h,h₁ 0]⟩
  have cc : ∀ s t, C₀.c s ≠ C₁.c t := fun s t h => disjoint_left.mp hCC ⟨s,rfl⟩ ⟨t,h.symm⟩
  have end₀ {a : unitInterval → X} (hA : Arc S C₀ C₁ a) {w : ℝ}
      (hA1 : a 1 = C₁.c w) (y : unitInterval) (s : ℝ) (h : a y = C₀.c s) : y = 0 := by
    by_contra hy
    rcases eq_or_ne y 1 with rfl | hy'
    · exact cc _ _ (h.symm.trans hA1)
    · exact (hA.int y ⟨unitInterval.pos_iff_ne_zero.mpr hy,
        unitInterval.lt_one_iff_ne_one.mpr hy'⟩).1 ⟨s,h.symm⟩
  have end₁ {a : unitInterval → X} (hA : Arc S C₀ C₁ a) {w : ℝ}
      (hA0 : a 0 = C₀.c w) (y : unitInterval) (s : ℝ) (h : a y = C₁.c s) : y = 1 := by
    by_contra hy
    rcases eq_or_ne y 0 with rfl | hy'
    · exact cc _ _ (hA0.symm.trans h)
    · exact (hA.int y ⟨unitInterval.pos_iff_ne_zero.mpr hy',
        unitInterval.lt_one_iff_ne_one.mpr hy⟩).2 ⟨s,h.symm⟩
  have hEmb : Emb (fun t => A (0,t)) (fun t => A (1,t))
      (B₀ ∘ lin (u 0) (u 1)) (B₁ ∘ lin (v 0) (v 1)) := by
    have unpush : ∀ {x y : X}, g x = g y → x = y := fun h => g.injective h
    refine ⟨fun x y h => ha.inj (unpush (congrArg Subtype.val h)),
      fun x y h => hb.inj (unpush (congrArg Subtype.val h)),
      fun x y h => lin_inj huv₀ (C₀.c_injOn (lin_mem (hu 0) (hu 1) x)
        (lin_mem (hu 0) (hu 1) y) (unpush (congrArg Subtype.val h))),
      fun x y h => lin_inj huv₁ (C₁.c_injOn (lin_mem (hv 0) (hv 1) x)
        (lin_mem (hv 0) (hv 1) y) (unpush (congrArg Subtype.val h))),
      fun y y' h => disjoint_left.mp hab ⟨y,rfl⟩ ⟨y',(unpush (congrArg Subtype.val h)).symm⟩,
      fun x x' h => cc _ _ (unpush (congrArg Subtype.val h)),
      ?_,?_,?_,?_⟩
    · intro y x h
      have h' : H (0,y) = C₀.c (lin (u 0) (u 1) x) := unpush (congrArg Subtype.val h)
      obtain rfl := end₀ ha (h₁ 0) y _ h'
      exact ⟨rfl,lin_inj huv₀ (C₀.c_injOn (lin_mem (hu 0) (hu 1) x)
        (lin_mem (hu 0) (hu 1) 0) (by rw [lin_zero,← h₀ 0]; exact h'.symm))⟩
    · intro y x h
      have h' : H (1,y) = C₀.c (lin (u 0) (u 1) x) := unpush (congrArg Subtype.val h)
      obtain rfl := end₀ hb (h₁ 1) y _ h'
      exact ⟨rfl,lin_inj huv₀ (C₀.c_injOn (lin_mem (hu 0) (hu 1) x)
        (lin_mem (hu 0) (hu 1) 1) (by rw [lin_one,← h₀ 1]; exact h'.symm))⟩
    · intro y x h
      have h' : H (0,y) = C₁.c (lin (v 0) (v 1) x) := unpush (congrArg Subtype.val h)
      obtain rfl := end₁ ha (h₀ 0) y _ h'
      exact ⟨rfl,lin_inj huv₁ (C₁.c_injOn (lin_mem (hv 0) (hv 1) x)
        (lin_mem (hv 0) (hv 1) 0) (by rw [lin_zero,← h₁ 0]; exact h'.symm))⟩
    · intro y x h
      have h' : H (1,y) = C₁.c (lin (v 0) (v 1) x) := unpush (congrArg Subtype.val h)
      obtain rfl := end₁ hb (h₀ 1) y _ h'
      exact ⟨rfl,lin_inj huv₁ (C₁.c_injOn (lin_mem (hv 0) (hv 1) x)
        (lin_mem (hv 0) (hv 1) 1) (by rw [lin_one,← h₁ 1]; exact h'.symm))⟩
  let S' : Set Y := Subtype.val ⁻¹' (g '' S)
  have hesc : ExteriorEscapes S' := pushed_exterior_escapes hYS hYsub g3
  let Q : Sq → Y := quad (fun t => A (0,t)) (fun t => A (1,t))
    (B₀ ∘ lin (u 0) (u 1)) (B₁ ∘ lin (v 0) (v 1))
  have hFit : Fit (fun t => A (0,t)) (fun t => A (1,t))
      (B₀ ∘ lin (u 0) (u 1)) (B₁ ∘ lin (v 0) (v 1)) :=
    ⟨by simp [lin_zero,he₀],by simp [lin_one,he₀],by simp [lin_zero,he₁],by simp [lin_one,he₁]⟩
  have hQS : MapsTo Q Osᶜ S' := by
    intro z hz
    rcases bd_cases hz with h | h | h | h <;> rw [h] <;> unfold Q
    · rw [quad_l]; exact ⟨H (0,z.2),hH _,rfl⟩
    · rw [quad_r]; exact ⟨H (1,z.2),hH _,rfl⟩
    · rw [quad_b hFit]; exact ⟨_,(side_bd s₀ _).1,rfl⟩
    · rw [quad_t hFit]; exact ⟨_,(side_bd s₁ _).1,rfl⟩
  have inside_open : g.symm '' (Subtype.val '' interior S' : Set X) ⊆ interior S := by
    apply interior_maximal
    · rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
      obtain ⟨a,ha,he⟩ := interior_subset hy
      rw [← he,g.symm_apply_apply]
      exact ha
    · exact g.symm.isOpenMap _ (hYo.isOpenMap_subtype_val _ isOpen_interior)
  have hpoint : A (0,0) ∈ frontier S' := by
    refine ⟨subset_closure (show A (0,0) ∈ S' from ⟨H (0,0),hH _,rfl⟩),?_⟩
    intro h
    have hx : H (0,0) ∈ interior S := by
      apply inside_open
      exact ⟨_,⟨A (0,0),h,rfl⟩,g.symm_apply_apply _⟩
    rw [h₀ 0] at hx
    exact (side_bd s₀ _).2 hx
  obtain ⟨a₀,ha₀⟩ := hps (A (0,0))
  obtain ⟨F,hFc,hFi,hFl,hFr,hFb,hFt,hFo,hFS,hFopen⟩ := rectangle_of_sliding_homotopy_open
    hp A B₀ B₁ u v he₀ he₁ hEmb hQS hesc hpoint a₀ ha₀
  let Ψ : Sq → X := g.symm ∘ Subtype.val ∘ F
  refine ⟨Ψ,g.symm.continuous.comp (continuous_subtype_val.comp hFc),
    g.symm.injective.comp (Subtype.val_injective.comp hFi),?_,?_,?_,?_,?_,?_,?_⟩
  · intro t; change g.symm (F (0,t) : X) = H (0,t)
    rw [hFl]; exact g.symm_apply_apply _
  · intro t; change g.symm (F (1,t) : X) = H (1,t)
    rw [hFr]; exact g.symm_apply_apply _
  · intro t; change g.symm (F (t,0) : X) = _
    rw [hFb]; exact g.symm_apply_apply _
  · intro t; change g.symm (F (t,1) : X) = _
    rw [hFt]; exact g.symm_apply_apply _
  · intro z hz
    exact inside_open ⟨_,⟨F z,hFo hz,rfl⟩,rfl⟩
  · rintro _ ⟨z,rfl⟩
    obtain ⟨a,ha,he⟩ := hFS (mem_range_self z)
    change g.symm (F z : X) ∈ S
    change g a = (F z : X) at he
    rw [← he,g.symm_apply_apply]
    exact ha

  · rw [show Ψ = g.symm ∘ Subtype.val ∘ F from rfl,image_comp,image_comp]
    exact g.symm.isOpenMap _ (hYo.isOpenMap_subtype_val _ hFopen)

/-- Original embedded-rectangle interface. -/
theorem rectangle_in_collared_surface (hX : PlaneCov X)
    {S : Set X} (hSurf : Surf S) (C₀ C₁ : BoundaryCollarPush.Ring X)
    (s₀ : Side S C₀) (s₁ : Side S C₁)
    (hCC : Disjoint (range C₀.c) (range C₁.c))
    (H : C(Sq,X)) (hH : ∀ z, H z ∈ S)
    (u v : C(unitInterval,ℝ))
    (hu : ∀ t, u t ∈ Ioo 0 1) (hv : ∀ t, v t ∈ Ioo 0 1)
    (h₀ : ∀ t, H (t,0) = C₀.c (u t))
    (h₁ : ∀ t, H (t,1) = C₁.c (v t))
    (ha : Arc S C₀ C₁ (fun t => H (0,t)))
    (hb : Arc S C₀ C₁ (fun t => H (1,t)))
    (hab : Disjoint (range fun t => H (0,t)) (range fun t => H (1,t))) :
    ∃ Ψ : Sq → X, Continuous Ψ ∧ Injective Ψ ∧
      (∀ t, Ψ (0,t) = H (0,t)) ∧ (∀ t, Ψ (1,t) = H (1,t)) ∧
      (∀ t, Ψ (t,0) = C₀.c (lin (u 0) (u 1) t)) ∧
      (∀ t, Ψ (t,1) = C₁.c (lin (v 0) (v 1) t)) ∧
      MapsTo Ψ Os (interior S) ∧ range Ψ ⊆ S := by
  obtain ⟨Ψ,hc,hi,hl,hr,hb',ht,ho,hS',-⟩ :=
    rectangle_in_collared_surface_open hX hSurf C₀ C₁ s₀ s₁ hCC H hH u v hu hv h₀ h₁ ha hb hab
  exact ⟨Ψ,hc,hi,hl,hr,hb',ht,ho,hS'⟩

end GeneralMultibrot.CollaredRouteRectangle
