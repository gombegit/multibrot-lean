/-
Private general-degree Multibrot rectangle filling.
Reference/adaptation: Kaarel Kurik, mandelbrot-mlc commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296, MLC/RectFactA.lean
§§2–3, Apache-2.0. Actual Alexander trick, unit-square to disk,
and boundary-prescribed disk filling are ported. The Jordan-Schoenflies
existence theorem is isolated explicitly: its full TauCeti dependency
chain is not imported into this limited selective-cache project.
-/
module
public import GeneralMultibrot.RectangleHomotopyLift
public import Mathlib.Analysis.Convex.GaugeRescale

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace GeneralMultibrot.LiftedRectangleFill
open GeneralMultibrot.LiftedRectangleDisk

/-- The precise plane Jordan-Schoenflies theorem, used only to produce
the actual Jordan disk bounded by the coherent lifted square. -/
def Schoenflies : Prop :=
  ∀ J : ℝ → ℂ, ContinuousOn J (Icc 0 1) → J 0 = J 1 →
    InjOn J (Ico 0 1) → ∃ h : ℂ ≃ₜ ℂ, h '' sphere 0 1 = J '' Icc 0 1

/-! ## 2. Alexander's trick -/

/-- the cone over a map of the circle -/
def cone (β : ℂ → ℂ) (z : ℂ) : ℂ := ‖z‖ * β ((‖z‖ : ℂ)⁻¹ * z)

section cone
variable {β : ℂ → ℂ}

lemma unit_mem {z : ℂ} (hz : z ≠ 0) : (‖z‖ : ℂ)⁻¹ * z ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]

lemma cone_norm (hm : MapsTo β (sphere 0 1) (sphere 0 1)) (z : ℂ) : ‖cone β z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [cone, hz]
  · rw [cone, norm_mul, norm_real, norm_norm, mem_sphere_zero_iff_norm.1 (hm (unit_mem hz)), mul_one]

lemma cone_sphere {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : cone β z = β z := by
  rw [mem_sphere_zero_iff_norm] at hz; simp [cone, hz]

lemma cone_cont (hc : ContinuousOn β (sphere 0 1)) (hm : MapsTo β (sphere 0 1) (sphere 0 1)) : Continuous (cone β) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have h0 : cone β 0 = 0 := by simp [cone]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [cone_norm hm]
    simpa using (continuous_norm (E := ℂ)).tendsto 0
  · have h1 : ContinuousAt (fun z : ℂ => (‖z‖ : ℂ)⁻¹ * z) z := by
      have : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
      exact ((continuous_ofReal.comp continuous_norm).continuousAt.inv₀ this).mul continuousAt_id
    have h2 : Tendsto (fun z : ℂ => (‖z‖ : ℂ)⁻¹ * z) (𝓝 z) (𝓝[sphere 0 1] ((‖z‖ : ℂ)⁻¹ * z)) :=
      tendsto_nhdsWithin_iff.2 ⟨h1, by filter_upwards [isOpen_ne.mem_nhds hz] with w hw using unit_mem hw⟩
    exact ((continuous_ofReal.comp continuous_norm).continuousAt).mul ((hc _ (unit_mem hz)).tendsto.comp h2)

lemma cone_inj (hm : MapsTo β (sphere 0 1) (sphere 0 1)) (hi : InjOn β (sphere 0 1)) : Injective (cone β) := by
  intro z w h
  have h1 : ‖z‖ = ‖w‖ := by rw [← cone_norm hm z, h, cone_norm hm]
  by_cases hz : z = 0
  · rw [hz, norm_zero] at h1; rw [hz, norm_eq_zero.1 h1.symm]
  · have h0 : (‖w‖ : ℂ) ≠ 0 := by rw [← h1]; exact ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    have hw : w ≠ 0 := fun h' => by rw [h', norm_zero] at h1; exact hz (norm_eq_zero.1 h1)
    have e1 := unit_mem hz
    rw [cone, cone, h1] at h
    rw [h1] at e1
    have h2 := hi e1 (unit_mem hw) (mul_left_cancel₀ h0 h)
    exact mul_left_cancel₀ (inv_ne_zero h0) h2

lemma cone_surj (hm : SurjOn β (sphere 0 1) (sphere 0 1)) (w : ℂ) : ∃ z, cone β z = w := by
  by_cases hw : w = 0
  · exact ⟨0, by simp [cone, hw]⟩
  · obtain ⟨u, hu, h⟩ := hm (unit_mem hw)
    have hn : ‖(‖w‖ : ℂ) * u‖ = ‖w‖ := by rw [norm_mul, norm_real, norm_norm, mem_sphere_zero_iff_norm.1 hu, mul_one]
    have h0 : (‖w‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
    refine ⟨‖w‖ * u, ?_⟩
    rw [cone, hn, inv_mul_cancel_left₀ h0, h, mul_inv_cancel_left₀ h0]

end cone

/-! ## 3. The square -/

abbrev Sq : Type := unitInterval × unitInterval

/-- the open square -/
def Os : Set Sq := Ioo 0 1 ×ˢ Ioo 0 1

/-- the closed square is a closed disk -/
lemma exists_sq : ∃ k : Sq → ℂ, Continuous k ∧ Injective k ∧ range k = closedBall 0 1 ∧ (∀ z, k z ∈ ball (0 : ℂ) 1 ↔ z ∈ Os) := by
  have hc : Convex ℝ (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) := ((convex_Icc (0 : ℝ) 1).linear_preimage reLm).inter ((convex_Icc (0 : ℝ) 1).linear_preimage imLm)
  have hint : interior (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) = Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1 := by rw [interior_reProdIm, interior_Icc]
  have hcl : closure (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) = Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 := (isClosed_Icc.reProdIm isClosed_Icc).closure_eq
  obtain ⟨h, h1, h2, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc
    (by rw [hint]; exact ⟨⟨1 / 2, 1 / 2⟩, by constructor <;> constructor <;> norm_num⟩) (isCompact_Icc.reProdIm isCompact_Icc).isBounded
  rw [hint] at h1
  rw [hcl] at h2
  have hι : Continuous fun z : Sq => (⟨z.1, z.2⟩ : ℂ) := by
    have : (fun z : Sq => (⟨z.1, z.2⟩ : ℂ)) = fun z : Sq => ((z.1 : ℝ) : ℂ) + ((z.2 : ℝ) : ℂ) * I := by funext z; exact (mk_eq_add_mul_I _ _)
    rw [this]; fun_prop
  refine ⟨fun z => h ⟨z.1, z.2⟩, h.continuous.comp hι, fun z w e => ?_, ?_, fun z => ?_⟩
  · have e := h.injective e
    exact Prod.ext (Subtype.ext (congrArg re e)) (Subtype.ext (congrArg im e))
  · rw [← h2]; ext w; constructor
    · rintro ⟨z, rfl⟩; exact mem_image_of_mem _ ⟨z.1.2, z.2.2⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨(⟨z.re, hz.1⟩, ⟨z.im, hz.2⟩), rfl⟩
  · rw [← h1, h.injective.mem_set_image]; rfl

/-- **Filling a Jordan curve by a square**, from Schoenflies (`hS`, ACCEPTED). -/
theorem fill (hS : Schoenflies) {B : Sq → ℂ} (hc : ContinuousOn B Osᶜ) (hi : InjOn B Osᶜ) :
    ∃ (g : ℂ ≃ₜ ℂ) (Ψ : Sq → ℂ), Continuous Ψ ∧ Injective Ψ ∧ (∀ z ∉ Os, Ψ z = B z) ∧ g '' sphere 0 1 = B '' Osᶜ ∧ range Ψ = g '' closedBall 0 1 ∧ Ψ '' Os = g '' ball 0 1 := by
  obtain ⟨k, k1, k2, k3, k4⟩ := exists_sq
  -- the inverse of `k`
  have hemb := k1.isClosedEmbedding k2
  have hk : ∀ w ∈ closedBall (0 : ℂ) 1, k (invFun k w) = w := fun w hw => invFun_eq (by rw [← k3] at hw; exact hw)
  have hkl : ∀ z, invFun k (k z) = z := leftInverse_invFun k2
  have hkc : ContinuousOn (invFun k) (closedBall 0 1) := by
    rw [hemb.isEmbedding.continuousOn_iff]; exact continuousOn_id.congr hk
  have hks : MapsTo (invFun k) (sphere 0 1) Osᶜ := fun w hw h => by
    rw [← k4, hk w (sphere_subset_closedBall hw)] at h
    exact absurd (mem_sphere.1 hw) (mem_ball.1 h).ne
  have hks' : ∀ z ∉ Os, k z ∈ sphere (0 : ℂ) 1 := fun z hz => by
    have h1 : k z ∈ closedBall (0 : ℂ) 1 := k3 ▸ mem_range_self z
    rw [← ball_union_sphere] at h1
    exact h1.resolve_left fun h => hz ((k4 z).1 h)
  let β₀ : ℂ → ℂ := fun w => B (invFun k w)
  have b1 : ContinuousOn β₀ (sphere 0 1) := hc.comp (hkc.mono sphere_subset_closedBall) hks
  have b2 : InjOn β₀ (sphere 0 1) := fun w hw w' hw' h => by
    rw [← hk w (sphere_subset_closedBall hw), ← hk w' (sphere_subset_closedBall hw'), hi (hks hw) (hks hw') h]
  have b3 : β₀ '' sphere 0 1 = B '' Osᶜ := by
    ext w; constructor
    · rintro ⟨u, hu, rfl⟩; exact mem_image_of_mem _ (hks hu)
    · rintro ⟨z, hz, rfl⟩; exact ⟨k z, hks' z hz, by simp only [β₀, hkl]⟩
  -- the loop
  let e : ℝ → ℂ := fun t => exp (2 * π * I * t)
  have e1 : ∀ t, e t ∈ sphere (0 : ℂ) 1 := fun t => by
    rw [mem_sphere_zero_iff_norm, show e t = exp ((2 * π * t : ℝ) * I) by simp only [e]; congr 1; push_cast; ring, norm_exp_ofReal_mul_I]
  have e2 : InjOn e (Ico 0 1) := fun s hs t ht h => by
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
    have h1 : (s : ℂ) = t + n := by
      have := two_pi_I_ne_zero
      apply mul_left_cancel₀ this; rw [hn]; ring
    have h2 : s = t + n := by exact_mod_cast h1
    have h3 : (n : ℝ) < 1 := by linarith [hs.2, ht.1]
    have h4 : (-1 : ℝ) < n := by linarith [hs.1, ht.2]
    have h5 : n = 0 := by
      have : n < 1 := by exact_mod_cast h3
      have : -1 < n := by exact_mod_cast h4
      omega
    rw [h2, h5]; simp
  have e3 : e '' Icc 0 1 = sphere 0 1 := by
    refine Subset.antisymm (by rintro _ ⟨t, -, rfl⟩; exact e1 t) fun w hw => ?_
    rw [mem_sphere_zero_iff_norm] at hw
    have h1 : w = exp (arg w * I) := by
      have := norm_mul_exp_arg_mul_I w; rw [hw] at this; simpa using this.symm
    have hp := Real.pi_pos
    rcases le_or_gt 0 (arg w) with h | h
    · refine ⟨arg w / (2 * π), ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [arg_le_pi w])⟩, ?_⟩
      conv_rhs => rw [h1]
      simp only [e]; congr 1; push_cast; field_simp
    · refine ⟨arg w / (2 * π) + 1, ⟨?_, ?_⟩, ?_⟩
      · have : -1 ≤ arg w / (2 * π) := by rw [le_div_iff₀ (by positivity)]; linarith [neg_pi_lt_arg w]
        linarith
      · have : arg w / (2 * π) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h.le (by positivity)
        linarith
      · conv_rhs => rw [h1]
        have : 2 * π * I * ((arg w / (2 * π) + 1 : ℝ) : ℂ) = arg w * I + 2 * π * I := by push_cast; field_simp
        simp only [e]; rw [this, exp_add, exp_two_pi_mul_I, mul_one]
  obtain ⟨g, hg⟩ := hS (fun t => β₀ (e t)) (b1.comp (by fun_prop) fun t _ => e1 t) (by
      have : e 0 = e 1 := by simp [e, exp_two_pi_mul_I]
      simp only [this]) fun s hs t ht h => e2 hs ht (b2 (e1 s) (e1 t) h)
  have hg' : g '' sphere 0 1 = β₀ '' sphere 0 1 := by rw [hg, ← e3, image_image]
  let β : ℂ → ℂ := fun w => g.symm (β₀ w)
  have c1 : ContinuousOn β (sphere 0 1) := g.symm.continuous.comp_continuousOn b1
  have c2 : InjOn β (sphere 0 1) := fun w hw w' hw' h => b2 hw hw' (g.symm.injective h)
  have c3 : MapsTo β (sphere 0 1) (sphere 0 1) := fun w hw => by
    obtain ⟨u, hu, h⟩ : β₀ w ∈ g '' sphere 0 1 := hg' ▸ mem_image_of_mem _ hw
    simp only [β]; rw [← h, g.symm_apply_apply]; exact hu
  have c4 : SurjOn β (sphere 0 1) (sphere 0 1) := fun w hw => by
    obtain ⟨u, hu, h⟩ : g w ∈ β₀ '' sphere 0 1 := hg' ▸ mem_image_of_mem _ hw
    exact ⟨u, hu, by simp only [β]; rw [h, g.symm_apply_apply]⟩
  have hb : cone β '' ball 0 1 = ball 0 1 := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; rw [mem_ball_zero_iff] at hz ⊢; rwa [cone_norm c3]
    · intro hw; obtain ⟨z, rfl⟩ := cone_surj c4 w
      exact mem_image_of_mem _ (by rw [mem_ball_zero_iff] at hw ⊢; rwa [cone_norm c3] at hw)
  have hb' : cone β '' closedBall 0 1 = closedBall 0 1 := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; rw [mem_closedBall_zero_iff] at hz ⊢; rwa [cone_norm c3]
    · intro hw; obtain ⟨z, rfl⟩ := cone_surj c4 w
      exact mem_image_of_mem _ (by rw [mem_closedBall_zero_iff] at hw ⊢; rwa [cone_norm c3] at hw)
  refine ⟨g, fun z => g (cone β (k z)), g.continuous.comp ((cone_cont c1 c3).comp k1), fun z w h => k2 (cone_inj c3 c2 (g.injective h)), fun z hz => ?_, by rw [hg', b3], ?_, ?_⟩
  · dsimp only; rw [cone_sphere (hks' z hz)]; simp only [β, β₀, hkl, g.apply_symm_apply]
  · rw [show (fun z => g (cone β (k z))) = g ∘ cone β ∘ k from rfl, range_comp, range_comp, k3, hb']
  · have h1 : k '' Os = ball 0 1 := by
      ext w; constructor
      · rintro ⟨z, hz, rfl⟩; exact (k4 z).2 hz
      · intro hw
        have h2 := hk w (ball_subset_closedBall hw)
        exact ⟨invFun k w, (k4 _).1 (by rwa [h2]), h2⟩
    rw [show (fun z => g (cone β (k z))) = g ∘ cone β ∘ k from rfl, image_comp, image_comp, h1, hb]


/-! ## The actual projected rectangle -/

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {p : ℂ → Y}

/-- A physically injective homotopy boundary is filled by an actual
embedded rectangle in the target surface as soon as its lifted Jordan
disk misses a prescribed physical boundary point in its interior.
The no-overlap condition is stated on that actual disk (later derived
from the surface's boundary collar exclusion), not assumed injectivity
of its projection. -/
theorem projected_rectangle (hS : Schoenflies)
    (hp : IsCoveringMap p) (B : Sq → ℂ)
    (hBc : ContinuousOn B Osᶜ) (hBi : InjOn (p ∘ B) Osᶜ)
    (hmiss : ∀ g : ℂ ≃ₜ ℂ, g '' sphere 0 1 = B '' Osᶜ →
      ∃ a ∈ g '' sphere 0 1, ∀ x ∈ g '' ball 0 1, p x ≠ p a) :
    ∃ Ψ : Sq → Y, Continuous Ψ ∧ Injective Ψ ∧
      (∀ z ∉ Os, Ψ z = p (B z)) := by
  have hB : InjOn B Osᶜ := fun x hx y hy he =>
    hBi hx hy (congrArg p he)
  obtain ⟨g,F,hFc,hFi,hFb,hg,hFr,hFo⟩ := fill hS hBc hB
  have hJ : InjOn p (g '' sphere 0 1) := by
    intro x hx y hy he
    rw [hg] at hx hy
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := hy
    exact congrArg B (hBi hu hv he)
  obtain ⟨a,ha,h0⟩ := hmiss g hg
  have hI := inj_disk hp.isLocalHomeomorph hJ (interior_boundary_disjoint hp hJ ha h0)
  refine ⟨p ∘ F,hp.continuous.comp hFc,?_,fun z hz => congrArg p (hFb z hz)⟩
  intro x y he
  apply hFi
  exact hI (hFr ▸ mem_range_self x) (hFr ▸ mem_range_self y) he

/-- From a single actual homotopy square, with its entire physical
boundary fixed, obtain the coherent unramified projected topological
rectangle. No separate corner lift choices or asserted interior
projection injectivity enter this statement. -/
theorem homotopy_rectangle (hS : Schoenflies) (hp : IsCoveringMap p)
    (H : C(Sq,Y)) (z₀ : Sq) (a₀ : ℂ) (h0 : p a₀ = H z₀)
    (hH : InjOn H Osᶜ)
    (hmiss : ∀ L : C(Sq,ℂ), p ∘ L = H → L z₀ = a₀ →
      ∀ g : ℂ ≃ₜ ℂ, g '' sphere 0 1 = L '' Osᶜ →
      ∃ a ∈ g '' sphere 0 1, ∀ x ∈ g '' ball 0 1, p x ≠ p a) :
    ∃ Ψ : Sq → Y, Continuous Ψ ∧ Injective Ψ ∧ ∀ z ∉ Os, Ψ z = H z := by
  obtain ⟨L,hL,hL0⟩ := GeneralMultibrot.RectangleHomotopyLift.square_lift hp H z₀ a₀ h0
  have hi : InjOn (p ∘ L) Osᶜ := hL ▸ hH
  obtain ⟨Ψ,hc,hj,hb⟩ := projected_rectangle hS hp L L.continuous.continuousOn hi (hmiss L hL hL0)
  exact ⟨Ψ,hc,hj,fun z hz => (hb z hz).trans (congrFun hL z)⟩

/-- Exact no-escape condition for a physical cut-open region: every point
outside it belongs to a connected set missing the region and escaping
every compact set of the ambient covering surface. -/
def ExteriorEscapes (S : Set Y) : Prop :=
  ∀ y ∉ S, ∃ A : Set Y, IsPreconnected A ∧ y ∈ A ∧ A ⊆ Sᶜ ∧
    ∀ K : Set Y, IsCompact K → ¬ A ⊆ K

/-- If the lifted Jordan boundary projects inside S, exterior escape
forces the entire projected open disk inside S; since the cover is open,
it is actually inside interior S. This is the physical no-lift argument
before any injectivity assertion. -/
theorem disk_projection_inside {g : ℂ ≃ₜ ℂ} (hp : IsLocalHomeomorph p)
    {S : Set Y} (hJ : p '' (g '' sphere 0 1) ⊆ S)
    (hesc : ExteriorEscapes S) :
    p '' (g '' ball 0 1) ⊆ interior S := by
  have hsub : p '' (g '' ball 0 1) ⊆ S := by
    intro y hy
    by_contra hyS
    obtain ⟨A,hA,hyA,hAS,hEsc⟩ := hesc y hyS
    obtain ⟨x,hx,he⟩ := hy
    have hdis : ∀ z ∈ g '' sphere 0 1, p z ∉ A := fun z hz h =>
      hAS h (hJ (mem_image_of_mem _ hz))
    have hne : ∃ x ∈ g '' ball 0 1, p x ∈ A := ⟨x,hx,he.symm ▸ hyA⟩
    have hA' := clopen_sub hp hA hdis hne
    exact hEsc (p '' (g '' closedBall 0 1)) ((disk_compact g).image hp.continuous)
      (hA'.trans (image_mono (disk_sub g)))
  exact interior_maximal hsub (hp.isOpenMap _ (disk_open g))

/-- The actual lifted Jordan disk misses every physical point on the
boundary of S. It suffices now that one point on its *lifted* boundary
projects to frontier S, yielding injectivity on the entire closed disk. -/
theorem disk_projection_from_exterior_escape {g : ℂ ≃ₜ ℂ}
    (hp : IsCoveringMap p) {S : Set Y}
    (hJ : InjOn p (g '' sphere 0 1))
    (hinside : p '' (g '' sphere 0 1) ⊆ S)
    (hesc : ExteriorEscapes S)
    {a : ℂ} (ha : a ∈ g '' sphere 0 1) (haS : p a ∈ frontier S) :
    InjOn p (g '' closedBall 0 1) := by
  have hsub := disk_projection_inside hp.isLocalHomeomorph hinside hesc
  have h0 : ∀ x ∈ g '' ball 0 1, p x ≠ p a := by
    intro x hx he
    have hh : p a ∈ interior S := he ▸ hsub (mem_image_of_mem _ hx)
    exact (disjoint_left.mp disjoint_interior_frontier) hh haS
  exact inj_disk hp.isLocalHomeomorph hJ (interior_boundary_disjoint hp hJ ha h0)

/-- Actual complete projected topological rectangle in the cut-open
surface under the exterior-collar escape property. Its interior lies
inside the true region, and its boundary is the given physical homotopy
boundary. This derives the formerly explicit 'missing boundary point'
input, rather than assuming projection injectivity. -/
theorem homotopy_rectangle_inside (hS : Schoenflies) (hp : IsCoveringMap p)
    (H : C(Sq,Y)) (z₀ : Sq) (a₀ : ℂ) (h0 : p a₀ = H z₀)
    (hH : InjOn H Osᶜ) {S : Set Y}
    (hHS : MapsTo H Osᶜ S) (hesc : ExteriorEscapes S)
    (hpoint : ∃ z ∉ Os, H z ∈ frontier S) :
    ∃ Ψ : Sq → Y, Continuous Ψ ∧ Injective Ψ ∧
      (∀ z ∉ Os, Ψ z = H z) ∧ MapsTo Ψ Os (interior S) ∧ Set.range Ψ ⊆ S := by
  obtain ⟨L,hL,hL0⟩ := GeneralMultibrot.RectangleHomotopyLift.square_lift hp H z₀ a₀ h0
  have hBi : InjOn (p ∘ L) Osᶜ := hL ▸ hH
  have hB : InjOn L Osᶜ := fun x hx y hy he => hBi hx hy (congrArg p he)
  obtain ⟨g,F,hFc,hFi,hFb,hg,hFr,hFo⟩ := fill hS (B := L) L.continuous.continuousOn hB
  have hJ : InjOn p (g '' sphere 0 1) := by
    intro x hx y hy he
    rw [hg] at hx hy
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := hy
    exact congrArg L (hBi hu hv he)
  have hin : p '' (g '' sphere 0 1) ⊆ S := by
    rw [hg,image_image]
    rintro _ ⟨x,hx,rfl⟩
    change (p ∘ L) x ∈ S
    rw [hL]
    exact hHS hx
  obtain ⟨z,hz,hzS⟩ := hpoint
  have ha : L z ∈ g '' sphere 0 1 := by
    rw [hg]
    exact mem_image_of_mem _ hz
  have haS : p (L z) ∈ frontier S := by
    change (p ∘ L) z ∈ frontier S
    rw [hL]
    exact hzS
  have hI := disk_projection_from_exterior_escape hp hJ hin hesc ha haS
  refine ⟨p ∘ F,hp.continuous.comp hFc,?_,fun z hz => (congrArg p (hFb z hz)).trans (congrFun hL z),?_,?_⟩
  · intro x y he
    exact hFi (hI (hFr ▸ mem_range_self x) (hFr ▸ mem_range_self y) he)
  · intro z hz
    apply (disk_projection_inside hp.isLocalHomeomorph hin hesc)
    exact ⟨F z,hFo ▸ mem_image_of_mem _ hz,rfl⟩
  · rintro y ⟨z,rfl⟩
    by_cases hz : z ∈ Os
    · exact interior_subset (disk_projection_inside hp.isLocalHomeomorph hin hesc
        ⟨F z,hFo ▸ mem_image_of_mem _ hz,rfl⟩)
    · rw [comp_apply,hFb z hz,← comp_apply (f := p) (g := L),hL]
      exact hHS hz

end GeneralMultibrot.LiftedRectangleFill
