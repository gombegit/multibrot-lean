/-
Private general-degree Multibrot: actual straightening of proper homotopic
sides to their specified base and roof intervals.
Adapted from Kaarel Kurik, mandelbrot-mlc
1927e00ddc59c199d6968d699b3ab8f20c5e8296, MLC/RectFactD.lean
sections 1–2, Apache-2.0. Subsequent theorem integrates checked
coherent lifting, Schoenflies, and exterior escape.
-/
module
public import GeneralMultibrot.SchoenfliesChecked

@[expose] public section

open Set Filter Topology Function Metric
open scoped unitInterval
noncomputable section
namespace GeneralMultibrot.MarkedRectangleBoundary
open GeneralMultibrot.LiftedRectangleFill
open GeneralMultibrot.RectangleHomotopyLift

section quad
variable {T : Type*} {a b : I → T} {c d : I → T}

open Classical in
/-- the map with the values `a`, `b` on the left and right side, `c`, `d` on the base and the roof -/
def quad (a b c d : I → T) (z : Sq) : T := if z.1 = 0 then a z.2 else if z.1 = 1 then b z.2 else if z.2 = 0 then c z.1 else d z.1

/-- the values fit at the corners -/
structure Fit (a b c d : I → T) : Prop where
  h00 : a 0 = c 0
  h10 : b 0 = c 1
  h01 : a 1 = d 0
  h11 : b 1 = d 1

lemma quad_l (y : I) : quad a b c d (0, y) = a y := by simp [quad]
lemma quad_r (y : I) : quad a b c d (1, y) = b y := by simp [quad]
lemma quad_b (h : Fit a b c d) (x : I) : quad a b c d (x, 0) = c x := by
  unfold quad; split_ifs with h1 h2 h3
  · rw [show x = 0 from h1]; exact h.h00
  · rw [show x = 1 from h2]; exact h.h10
  · rfl
  · exact absurd rfl h3
lemma quad_t (h : Fit a b c d) (x : I) : quad a b c d (x, 1) = d x := by
  unfold quad; split_ifs with h1 h2 h3
  · rw [show x = 0 from h1]; exact h.h01
  · rw [show x = 1 from h2]; exact h.h11
  · exact absurd h3 one_ne_zero
  · rfl

lemma bd_cases {z : Sq} (hz : z ∈ Osᶜ) : z = (0, z.2) ∨ z = (1, z.2) ∨ z = (z.1, 0) ∨ z = (z.1, 1) := by
  have h : ∀ x : I, x = 0 ∨ x = 1 ∨ x ∈ Ioo (0 : I) 1 := fun x => by
    rcases eq_or_ne x 0 with h | h
    · exact .inl h
    · rcases eq_or_ne x 1 with h' | h'
      · exact .inr (.inl h')
      · exact .inr (.inr ⟨unitInterval.pos_iff_ne_zero.2 h, unitInterval.lt_one_iff_ne_one.2 h'⟩)
  rcases h z.1 with h1 | h1 | h1
  · exact .inl (Prod.ext h1 rfl)
  · exact .inr (.inl (Prod.ext h1 rfl))
  · rcases h z.2 with h2 | h2 | h2
    · exact .inr (.inr (.inl (Prod.ext rfl h2)))
    · exact .inr (.inr (.inr (Prod.ext rfl h2)))
    · exact absurd ⟨h1, h2⟩ hz

lemma quad_comp {T' : Type*} (f : T → T') (z : Sq) : f (quad a b c d z) = quad (f ∘ a) (f ∘ b) (f ∘ c) (f ∘ d) z := by
  unfold quad; split_ifs <;> rfl

lemma quad_cont [TopologicalSpace T] (h : Fit a b c d) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) : ContinuousOn (quad a b c d) Osᶜ := by
  have c1 : IsClosed {z : Sq | z.1 = 0} := isClosed_eq continuous_fst continuous_const
  have c2 : IsClosed {z : Sq | z.1 = 1} := isClosed_eq continuous_fst continuous_const
  have c3 : IsClosed {z : Sq | z.2 = 0} := isClosed_eq continuous_snd continuous_const
  have c4 : IsClosed {z : Sq | z.2 = 1} := isClosed_eq continuous_snd continuous_const
  have h1 : ContinuousOn (quad a b c d) {z : Sq | z.1 = 0} := (ha.comp continuous_snd).continuousOn.congr fun z hz => by obtain ⟨x, y⟩ := z; obtain rfl : x = 0 := hz; exact quad_l y
  have h2 : ContinuousOn (quad a b c d) {z : Sq | z.1 = 1} := (hb.comp continuous_snd).continuousOn.congr fun z hz => by obtain ⟨x, y⟩ := z; obtain rfl : x = 1 := hz; exact quad_r y
  have h3 : ContinuousOn (quad a b c d) {z : Sq | z.2 = 0} := (hc.comp continuous_fst).continuousOn.congr fun z hz => by obtain ⟨x, y⟩ := z; obtain rfl : y = 0 := hz; exact quad_b h x
  have h4 : ContinuousOn (quad a b c d) {z : Sq | z.2 = 1} := (hd.comp continuous_fst).continuousOn.congr fun z hz => by obtain ⟨x, y⟩ := z; obtain rfl : y = 1 := hz; exact quad_t h x
  refine (((h1.union_of_isClosed h2 c1 c2).union_of_isClosed h3 (c1.union c2) c3).union_of_isClosed h4 ((c1.union c2).union c3) c4).mono fun z hz => ?_
  rcases bd_cases hz with h | h | h | h <;> rw [h] <;> simp

/-- what is needed for injectivity on the boundary -/
structure Emb (a b c d : I → T) : Prop where
  ia : Injective a
  ib : Injective b
  ic : Injective c
  id : Injective d
  ab : ∀ y y', a y ≠ b y'
  cd : ∀ x x', c x ≠ d x'
  ac : ∀ y x, a y = c x → y = 0 ∧ x = 0
  bc : ∀ y x, b y = c x → y = 0 ∧ x = 1
  ad : ∀ y x, a y = d x → y = 1 ∧ x = 0
  bd : ∀ y x, b y = d x → y = 1 ∧ x = 1

lemma quad_inj (h : Fit a b c d) (e : Emb a b c d) : InjOn (quad a b c d) Osᶜ := by
  intro z hz w hw
  rcases bd_cases hz with h1 | h1 | h1 | h1 <;> rcases bd_cases hw with h2 | h2 | h2 | h2 <;> rw [h1, h2] <;> simp only [quad_l, quad_r, quad_b h, quad_t h] <;> intro he
  · rw [e.ia he]
  · exact absurd he (e.ab _ _)
  · obtain ⟨h3, h4⟩ := e.ac _ _ he; rw [h3, h4]
  · obtain ⟨h3, h4⟩ := e.ad _ _ he; rw [h3, h4]
  · exact absurd he.symm (e.ab _ _)
  · rw [e.ib he]
  · obtain ⟨h3, h4⟩ := e.bc _ _ he; rw [h3, h4]
  · obtain ⟨h3, h4⟩ := e.bd _ _ he; rw [h3, h4]
  · obtain ⟨h3, h4⟩ := e.ac _ _ he.symm; rw [h3, h4]
  · obtain ⟨h3, h4⟩ := e.bc _ _ he.symm; rw [h3, h4]
  · rw [e.ic he]
  · exact absurd he (e.cd _ _)
  · obtain ⟨h3, h4⟩ := e.ad _ _ he.symm; rw [h3, h4]
  · obtain ⟨h3, h4⟩ := e.bd _ _ he.symm; rw [h3, h4]
  · exact absurd he.symm (e.cd _ _)
  · rw [e.id he]

end quad

/-! ## 2. Affine parameters -/

/-- the point at the time `x` between `u` and `v` -/
def lin (u v : ℝ) (x : I) : ℝ := u + x * (v - u)

lemma lin_cont (u v : ℝ) : Continuous (lin u v) := by unfold lin; fun_prop
lemma lin_zero (u v : ℝ) : lin u v 0 = u := by simp [lin]
lemma lin_one (u v : ℝ) : lin u v 1 = v := by simp [lin]
lemma lin_inj {u v : ℝ} (h : u ≠ v) : Injective (lin u v) := fun x y e => by
  have h1 : (x : ℝ) * (v - u) = y * (v - u) := by unfold lin at e; linarith
  exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.2 h.symm) h1)
lemma lin_mem {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (x : I) : lin u v x ∈ Ioo (0 : ℝ) 1 := by
  have h1 := x.2.1; have h2 := x.2.2
  have e : lin u v x = (1 - x) * u + x * v := by unfold lin; ring
  rw [e]
  exact (convex_Ioo (0 : ℝ) 1) hu hv (sub_nonneg.2 h2) h1 (sub_add_cancel _ _)
lemma lin_image {u v : ℝ} (h : u ≠ v) : lin u v '' Ioo 0 1 = uIoo u v := by
  have key : ∀ {u v : ℝ}, u < v → lin u v '' Ioo 0 1 = Ioo u v := fun {u v} h => by
    ext t; constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 : (0 : ℝ) < x := hx.1; have h2 : (x : ℝ) < 1 := hx.2
      constructor <;> unfold lin <;> nlinarith
    · intro ht
      have h0 : 0 < v - u := by linarith
      have h1 : 0 < (t - u) / (v - u) := div_pos (by linarith [ht.1]) h0
      have h2 : (t - u) / (v - u) < 1 := (div_lt_one h0).2 (by linarith [ht.2])
      exact ⟨⟨_, h1.le, h2.le⟩, ⟨h1, h2⟩, by unfold lin; field_simp; ring⟩
  rcases h.lt_or_gt with h | h
  · rw [key h, uIoo_of_lt h]
  · rw [uIoo_comm, uIoo_of_lt h, ← key h]
    ext t; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨unitInterval.symm x, ⟨by simpa [unitInterval.pos_iff_ne_zero] using hx.2.ne, by simpa [unitInterval.lt_one_iff_ne_one] using hx.1.ne'⟩, by simp only [lin, unitInterval.coe_symm_eq]; ring⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨unitInterval.symm x, ⟨by simpa [unitInterval.pos_iff_ne_zero] using hx.2.ne, by simpa [unitInterval.lt_one_iff_ne_one] using hx.1.ne'⟩, by simp only [lin, unitInterval.coe_symm_eq]; ring⟩


/-- Actual proper homotopy between two embedded vertical sides, whose
horizontal endpoint tracks are allowed to backtrack in their own
marked real boundary intervals. Straighten those tracks in the same
lifted intervals, without changing their lifted corner germs. If the
resulting four physical side arcs are embedded and satisfy the
exterior escape condition, the whole rectangle fills injectively.
This is a topological route criterion, not the existence of a
canonical harmonic rectangle foliation. -/
theorem rectangle_of_sliding_homotopy_open {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {p : ℂ → Y} (hp : IsCoveringMap p)
    (H : C(Sq,Y)) (C₀ C₁ : C(ℝ,Y)) (u v : C(unitInterval,ℝ))
    (h₀ : ∀ t, H (t,0) = C₀ (u t))
    (h₁ : ∀ t, H (t,1) = C₁ (v t))
    (hE : Emb (fun t => H (0,t)) (fun t => H (1,t))
      (C₀ ∘ lin (u 0) (u 1)) (C₁ ∘ lin (v 0) (v 1)))
    {S : Set Y} (hS : MapsTo (quad (fun t => H (0,t)) (fun t => H (1,t))
      (C₀ ∘ lin (u 0) (u 1)) (C₁ ∘ lin (v 0) (v 1))) Osᶜ S)
    (hesc : ExteriorEscapes S) (hpoint : H (0,0) ∈ frontier S)
    (a₀ : ℂ) (ha₀ : p a₀ = H (0,0)) :
    ∃ Ψ : Sq → Y, Continuous Ψ ∧ Injective Ψ ∧
      (∀ t, Ψ (0,t) = H (0,t)) ∧ (∀ t, Ψ (1,t) = H (1,t)) ∧
      (∀ t, Ψ (t,0) = C₀ (lin (u 0) (u 1) t)) ∧
      (∀ t, Ψ (t,1) = C₁ (lin (v 0) (v 1) t)) ∧
      MapsTo Ψ Os (interior S) ∧ Set.range Ψ ⊆ S ∧ IsOpen (Ψ '' Os) := by
  obtain ⟨L,hL,hL0⟩ := square_lift hp H (0,0) a₀ ha₀
  have eqL (z : Sq) : p (L z) = H z := congrFun hL z
  have hs0 : p (L (0,0)) = C₀ (u 0) := (eqL _).trans (h₀ 0)
  have hs1 : p (L (0,1)) = C₁ (v 0) := (eqL _).trans (h₁ 0)
  obtain ⟨c₀,⟨hc₀,pc₀⟩,-⟩ := hp.existsUnique_continuousMap_lifts C₀ (u 0) (L (0,0)) hs0
  obtain ⟨c₁,⟨hc₁,pc₁⟩,-⟩ := hp.existsUnique_continuousMap_lifts C₁ (v 0) (L (0,1)) hs1
  let B₀ : C(unitInterval,ℂ) := ⟨fun t => L (t,0), L.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let B₁ : C(unitInterval,ℂ) := ⟨fun t => L (t,1), L.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let A₀ : C(unitInterval,Y) := ⟨fun t => H (t,0), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let A₁ : C(unitInterval,Y) := ⟨fun t => H (t,1), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hb₀ : ∀ t, L (t,0) = c₀ (u t) :=
    slide_on_same_interval hp A₀ B₀ (funext fun t => eqL (t,0)) u c₀
      (fun t => (congrFun pc₀ (u t)).trans (h₀ t).symm) hc₀.symm
  have hb₁ : ∀ t, L (t,1) = c₁ (v t) :=
    slide_on_same_interval hp A₁ B₁ (funext fun t => eqL (t,1)) v c₁
      (fun t => (congrFun pc₁ (v t)).trans (h₁ t).symm) hc₁.symm
  let a : unitInterval → ℂ := fun t => L (0,t)
  let b : unitInterval → ℂ := fun t => L (1,t)
  let c : unitInterval → ℂ := c₀ ∘ lin (u 0) (u 1)
  let e : unitInterval → ℂ := c₁ ∘ lin (v 0) (v 1)
  have fit : Fit a b c e := ⟨by simpa [a,c,lin_zero] using hb₀ 0,
    by simpa [b,c,lin_one] using hb₀ 1,
    by simpa [a,e,lin_zero] using hb₁ 0, by simpa [b,e,lin_one] using hb₁ 1⟩
  let B : Sq → ℂ := quad a b c e
  let Q : Sq → Y := quad (fun t => H (0,t)) (fun t => H (1,t))
    (C₀ ∘ lin (u 0) (u 1)) (C₁ ∘ lin (v 0) (v 1))
  have fQ : Fit (fun t => H (0,t)) (fun t => H (1,t))
      (C₀ ∘ lin (u 0) (u 1)) (C₁ ∘ lin (v 0) (v 1)) :=
    ⟨by simp [lin_zero,h₀], by simp [lin_one,h₀],
      by simp [lin_zero,h₁], by simp [lin_one,h₁]⟩
  have hPQ : p ∘ B = Q := by
    funext z
    change p (quad a b c e z) = Q z
    rw [quad_comp (a := a) (b := b) (c := c) (d := e) p z]
    have ha : p ∘ a = fun t => H (0,t) := funext fun t => eqL (0,t)
    have hb : p ∘ b = fun t => H (1,t) := funext fun t => eqL (1,t)
    have hc : p ∘ c = C₀ ∘ lin (u 0) (u 1) := funext fun t => congrFun pc₀ (lin (u 0) (u 1) t)
    have he : p ∘ e = C₁ ∘ lin (v 0) (v 1) := funext fun t => congrFun pc₁ (lin (v 0) (v 1) t)
    rw [ha,hb,hc,he]
  have hBc : ContinuousOn B Osᶜ := quad_cont fit
    (L.continuous.comp (continuous_const.prodMk continuous_id))
    (L.continuous.comp (continuous_const.prodMk continuous_id))
    (c₀.continuous.comp (lin_cont _ _)) (c₁.continuous.comp (lin_cont _ _))
  have hQB : InjOn (p ∘ B) Osᶜ := hPQ ▸ quad_inj fQ hE
  have hBi : InjOn B Osᶜ := fun x hx y hy h => hQB hx hy (congrArg p h)
  obtain ⟨g,F,hFc,hFi,hFb,hg,hFr,hFo⟩ := fill
    GeneralMultibrot.SchoenfliesChecked.schoenflies_checked hBc hBi
  have hJ : InjOn p (g '' sphere 0 1) := by
    intro x hx y hy he
    rw [hg] at hx hy
    obtain ⟨u',hu',rfl⟩ := hx
    obtain ⟨v',hv',rfl⟩ := hy
    exact congrArg B (hQB hu' hv' he)
  have hin : p '' (g '' sphere 0 1) ⊆ S := by
    rw [hg,image_image]
    rintro _ ⟨x,hx,rfl⟩
    change (p ∘ B) x ∈ S
    rw [hPQ]
    exact hS hx
  have z00 : (0,0) ∉ Os := by simp [Os]
  have ba : B (0,0) ∈ g '' sphere 0 1 := by rw [hg]; exact mem_image_of_mem _ z00
  have bas : p (B (0,0)) ∈ frontier S := by
    change (p ∘ B) (0,0) ∈ frontier S
    rw [hPQ]
    simpa [Q,quad_l] using hpoint
  have hI := disk_projection_from_exterior_escape hp hJ hin hesc ba bas
  have hfin : ∀ z ∉ Os, p (F z) = Q z := fun z hz =>
    (congrArg p (hFb z hz)).trans (congrFun hPQ z)
  refine ⟨p ∘ F,hp.continuous.comp hFc,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y he
    exact hFi (hI (hFr ▸ mem_range_self x) (hFr ▸ mem_range_self y) he)
  · intro t
    simpa [Q,quad_l] using hfin (0,t) (by simp [Os])
  · intro t
    simpa [Q,quad_r] using hfin (1,t) (by simp [Os])
  · intro t
    simpa [Q,quad_b fQ] using hfin (t,0) (by simp [Os])
  · intro t
    simpa [Q,quad_t fQ] using hfin (t,1) (by simp [Os])
  · intro z hz
    exact disk_projection_inside hp.isLocalHomeomorph hin hesc
      ⟨F z,hFo ▸ mem_image_of_mem _ hz,rfl⟩
  · rintro y ⟨z,rfl⟩
    by_cases hz : z ∈ Os
    · exact interior_subset (disk_projection_inside hp.isLocalHomeomorph hin hesc
        ⟨F z,hFo ▸ mem_image_of_mem _ hz,rfl⟩)
    · change p (F z) ∈ S
      rw [hfin z hz]
      exact hS hz

  · rw [image_comp,hFo]
    exact hp.isOpenMap _ (GeneralMultibrot.LiftedRectangleDisk.disk_open g)

/-- The same rectangle theorem with its original basic interface. -/
theorem rectangle_of_sliding_homotopy {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {p : ℂ → Y} (hp : IsCoveringMap p)
    (H : C(Sq,Y)) (C₀ C₁ : C(ℝ,Y)) (u v : C(unitInterval,ℝ))
    (h₀ : ∀ t, H (t,0) = C₀ (u t))
    (h₁ : ∀ t, H (t,1) = C₁ (v t))
    (hE : Emb (fun t => H (0,t)) (fun t => H (1,t))
      (C₀ ∘ lin (u 0) (u 1)) (C₁ ∘ lin (v 0) (v 1)))
    {S : Set Y} (hS : MapsTo (quad (fun t => H (0,t)) (fun t => H (1,t))
      (C₀ ∘ lin (u 0) (u 1)) (C₁ ∘ lin (v 0) (v 1))) Osᶜ S)
    (hesc : ExteriorEscapes S) (hpoint : H (0,0) ∈ frontier S)
    (a₀ : ℂ) (ha₀ : p a₀ = H (0,0)) :
    ∃ Ψ : Sq → Y, Continuous Ψ ∧ Injective Ψ ∧
      (∀ t, Ψ (0,t) = H (0,t)) ∧ (∀ t, Ψ (1,t) = H (1,t)) ∧
      (∀ t, Ψ (t,0) = C₀ (lin (u 0) (u 1) t)) ∧
      (∀ t, Ψ (t,1) = C₁ (lin (v 0) (v 1) t)) ∧
      MapsTo Ψ Os (interior S) ∧ Set.range Ψ ⊆ S := by
  obtain ⟨Ψ,hc,hi,hl,hr,hb,ht,ho,hS',-⟩ :=
    rectangle_of_sliding_homotopy_open hp H C₀ C₁ u v h₀ h₁ hE hS hesc hpoint a₀ ha₀
  exact ⟨Ψ,hc,hi,hl,hr,hb,ht,ho,hS'⟩

end GeneralMultibrot.MarkedRectangleBoundary
