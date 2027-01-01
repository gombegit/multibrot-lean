/-
Private general-degree Multibrot proper-homotopy rectangle geometry.
Reference/adaptation: Kaarel Kurik, mandelbrot-mlc commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296, MLC/RectFactA.lean
§1, Apache-2.0. The actual disk projection lemma is topology-neutral
and needed in Kahn–Lyubich Lemma 2.1. Here it is checked in our project
without binary-degree hypotheses.
-/
module
public import GeneralMultibrot.AnnularTurnLift
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace GeneralMultibrot.LiftedRectangleDisk

local instance : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
local instance : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace

section disk
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {p : ℂ → Y} {g : ℂ ≃ₜ ℂ}

lemma disk_union (g : ℂ ≃ₜ ℂ) {x : ℂ} (hx : x ∈ g '' closedBall 0 1) : x ∈ g '' ball 0 1 ∨ x ∈ g '' sphere 0 1 := by
  rwa [← ball_union_sphere, image_union] at hx

lemma disk_disj (g : ℂ ≃ₜ ℂ) {x : ℂ} (hx : x ∈ g '' ball 0 1) (hx' : x ∈ g '' sphere 0 1) : False := by
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨y', hy', h⟩ := hx'
  rw [g.injective h] at hy'
  exact absurd (mem_sphere.1 hy') (mem_ball.1 hy).ne

lemma disk_compact (g : ℂ ≃ₜ ℂ) : IsCompact (g '' closedBall 0 1) := (isCompact_closedBall _ _).image g.continuous
lemma disk_open (g : ℂ ≃ₜ ℂ) : IsOpen (g '' ball 0 1) := g.isOpenMap _ isOpen_ball
lemma disk_sub (g : ℂ ≃ₜ ℂ) : g '' ball 0 1 ⊆ g '' closedBall 0 1 := image_mono ball_subset_closedBall
lemma disk_closure (g : ℂ ≃ₜ ℂ) : closure (g '' ball 0 1) = g '' closedBall 0 1 := by rw [← g.image_closure, closure_ball _ one_ne_zero]

lemma clopen_sub (hp : IsLocalHomeomorph p) {A : Set Y} (hA : IsPreconnected A) (hd : ∀ x ∈ g '' sphere 0 1, p x ∉ A) (hne : ∃ x ∈ g '' ball 0 1, p x ∈ A) : A ⊆ p '' (g '' ball 0 1) := by
  obtain ⟨x, hx, hxA⟩ := hne
  refine hA.subset_of_closure_inter_subset (hp.isOpenMap _ (disk_open g)) ⟨p x, hxA, mem_image_of_mem _ hx⟩ ?_
  rintro y ⟨hy, hyA⟩
  have h1 : IsClosed (p '' (g '' closedBall 0 1)) := ((disk_compact g).image hp.continuous).isClosed
  obtain ⟨z, hz, rfl⟩ := closure_minimal (image_mono (disk_sub g)) h1 hy
  rcases disk_union g hz with h | h
  · exact mem_image_of_mem _ h
  · exact absurd hyA (hd z h)

/-- the double points form a closed set -/
lemma isClosed_dbl (hp : IsLocalHomeomorph p) : IsClosed {z : ℂ × ℂ | p z.1 = p z.2 ∧ z.1 ≠ z.2} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, x'⟩ hx
  by_cases h : p x = p x'
  · obtain rfl : x = x' := by by_contra h'; exact hx ⟨h, h'⟩
    obtain ⟨U, hU, hxU, hi⟩ := hp.isLocallyInjective x
    filter_upwards [prod_mem_nhds (hU.mem_nhds hxU) (hU.mem_nhds hxU)] with z hz hz'
    exact hz'.2 (hi hz.1 hz.2 hz'.1)
  · have h1 : IsOpen {z : ℂ × ℂ | p z.1 ≠ p z.2} := isOpen_ne_fun (hp.continuous.comp continuous_fst) (hp.continuous.comp continuous_snd)
    filter_upwards [h1.mem_nhds h] with z hz hz' using hz hz'.1

theorem inj_disk (hp : IsLocalHomeomorph p) (hJ : InjOn p (g '' sphere 0 1)) (hd : ∀ x ∈ g '' ball 0 1, ∀ y ∈ g '' sphere 0 1, p x ≠ p y) : InjOn p (g '' closedBall 0 1) := by
  set D := g '' ball 0 1 with hD
  let N : Set ℂ := {x | x ∈ D ∧ ∃ x' ∈ D, x' ≠ x ∧ p x' = p x}
  have hcl : ∀ x ∈ closure N, ∃ x' ∈ g '' closedBall 0 1, x' ≠ x ∧ p x' = p x := by
    let P : Set (ℂ × ℂ) := ((g '' closedBall 0 1) ×ˢ (g '' closedBall 0 1)) ∩ {z | p z.1 = p z.2 ∧ z.1 ≠ z.2}
    have hP : IsCompact P := ((disk_compact g).prod (disk_compact g)).inter_right (isClosed_dbl hp)
    have h1 : closure N ⊆ Prod.fst '' P := closure_minimal (by
      rintro x ⟨hx, x', hx', hne, he⟩
      exact ⟨(x, x'), ⟨⟨disk_sub g hx, disk_sub g hx'⟩, he.symm, hne.symm⟩, rfl⟩) (hP.image continuous_fst).isClosed
    intro x hx
    obtain ⟨⟨_, x'⟩, ⟨⟨-, h2⟩, h3, h4⟩, rfl⟩ := h1 hx
    exact ⟨x', h2, fun h => h4 h.symm, h3.symm⟩
  have hNo : IsOpen N := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, x', hx', hne, he⟩
    obtain ⟨U, U', hU, hU', hxU, hxU', hUU⟩ := t2_separation hne.symm
    have h1 : p '' (U' ∩ D) ∈ 𝓝 (p x) := he ▸ (hp.isOpenMap _ (hU'.inter (disk_open g))).mem_nhds (mem_image_of_mem _ ⟨hxU', hx'⟩)
    filter_upwards [hU.mem_nhds hxU, (disk_open g).mem_nhds hx, hp.continuous.continuousAt h1] with y hy hyD hyp
    obtain ⟨y', ⟨hy1, hy2⟩, hy3⟩ := hyp
    exact ⟨hyD, y', hy2, fun h => disjoint_left.1 hUU hy (h ▸ hy1), hy3⟩
  have hpre : IsPreconnected D := (convex_ball (0 : ℂ) 1).isPreconnected.image _ g.continuous.continuousOn
  have hN : N = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
    have h1 : D ⊆ N := hpre.subset_of_closure_inter_subset hNo ⟨x, hx.1, hx⟩ (by
      rintro y ⟨hy, hyD⟩
      obtain ⟨y', h2, h3, h4⟩ := hcl y hy
      rcases disk_union g h2 with h | h
      · exact ⟨hyD, y', h, h3, h4⟩
      · exact absurd h4.symm (hd y hyD y' h))
    have h2 : g 1 ∈ g '' sphere 0 1 := mem_image_of_mem _ (by simp)
    have h3 : g 1 ∈ closure N := closure_mono h1 (by rw [hD, disk_closure]; exact image_mono sphere_subset_closedBall h2)
    obtain ⟨y', h4, h5, h6⟩ := hcl _ h3
    rcases disk_union g h4 with h | h
    · exact hd y' h _ h2 h6
    · exact h5 (hJ h h2 h6)
  intro x hx y hy he
  rcases disk_union g hx with h | h <;> rcases disk_union g hy with h' | h'
  · by_contra hne
    exact (hN ▸ (⟨h, y, h', Ne.symm hne, he.symm⟩ : x ∈ N) : x ∈ (∅ : Set ℂ))
  · exact absurd he (hd x h y h')
  · exact absurd he.symm (hd y h' x h)
  · exact hJ h h' he

omit [T2Space Y] in
theorem no_lift (hp : IsCoveringMap p) (hJ : InjOn p (g '' sphere 0 1)) {α : unitInterval → ℂ} (hα : Continuous α) (hαJ : ∀ y, α y ∈ g '' sphere 0 1)
    (h0 : ∀ x ∈ g '' ball 0 1, p x ≠ p (α 0)) (y : unitInterval) : ∀ x ∈ g '' ball 0 1, p x ≠ p (α y) := by
  intro x hx he
  obtain ⟨Γ, ⟨h1, h2⟩, -⟩ := hp.existsUnique_continuousMap_lifts (⟨p ∘ α, hp.continuous.comp hα⟩ : C(unitInterval, Y)) y x he
  have h2' : ∀ t, p (Γ t) = p (α t) := fun t => congrFun h2 t
  let T : Set unitInterval := Γ ⁻¹' (g '' ball 0 1)
  have hT : IsOpen T := (disk_open g).preimage Γ.continuous
  have hy : y ∈ T := show Γ y ∈ _ from h1 ▸ hx
  have h0' : (0 : unitInterval) ∉ T := fun h => h0 _ h (h2' 0)
  have h3 : ∃ t ∈ closure T, t ∉ T := by
    by_contra! h
    have h4 : IsClopen T := ⟨closure_eq_iff_isClosed.1 (subset_closure.antisymm' h), hT⟩
    exact h0' (h4.eq_univ ⟨y, hy⟩ ▸ mem_univ _)
  obtain ⟨t, ht, htT⟩ := h3
  have h4 : Γ t ∈ g '' closedBall 0 1 := by
    rw [← disk_closure]; exact map_mem_closure Γ.continuous ht fun s hs => hs
  have h5 : Γ t ∈ g '' sphere 0 1 := (disk_union g h4).resolve_left htT
  have h6 : (Γ : unitInterval → ℂ) = α := hp.eq_of_comp_eq Γ.continuous hα h2 t (hJ h5 (hαJ t) (h2' t))
  exact disk_disj g hx (by rw [← h1, h6]; exact hαJ y)

end disk

section ActualDisk
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  {p : ℂ → Y} {g : ℂ ≃ₜ ℂ}

omit [T2Space Y] in
/-- From one missing physical boundary point and actual injectivity of
the entire lifted Jordan boundary, every interior point projects away
from every boundary point. This checks the passage from one endpoint to
the entire boundary, using a true continuous boundary path lift. -/
theorem interior_boundary_disjoint (hp : IsCoveringMap p)
    (hJ : InjOn p (g '' sphere 0 1))
    {a : ℂ} (ha : a ∈ g '' sphere 0 1)
    (h0 : ∀ x ∈ g '' ball 0 1, p x ≠ p a) :
    ∀ x ∈ g '' ball 0 1, ∀ y ∈ g '' sphere 0 1, p x ≠ p y := by
  have hcon : IsPathConnected (g '' sphere (0 : ℂ) 1) :=
    (isPathConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ)
      (show (0:ℝ) ≤ 1 by norm_num)).image g.continuous
  intro x hx y hy
  let α := (hcon.joinedIn a ha y hy).somePath
  have hα : ∀ t, α t ∈ g '' sphere 0 1 := (hcon.joinedIn a ha y hy).somePath_mem
  have H := no_lift hp hJ α.continuous hα
    (fun u hu => by simpa using h0 u hu) 1 x hx
  simpa using H

/-- The entire actual lifted Jordan disk projects injectively into the
surface, from boundary injectivity and one verified missing boundary
point. This is the key covering-space no-overlap lemma of the proper
rectangle construction. -/
theorem actual_disk_projection_embedding (hp : IsCoveringMap p)
    (hJ : InjOn p (g '' sphere 0 1))
    {a : ℂ} (ha : a ∈ g '' sphere 0 1)
    (h0 : ∀ x ∈ g '' ball 0 1, p x ≠ p a) :
    IsClosedEmbedding (fun x : g '' closedBall 0 1 => p x) := by
  have : CompactSpace (g '' closedBall (0 : ℂ) 1) := isCompact_iff_compactSpace.mp (disk_compact g)
  have h := inj_disk hp.isLocalHomeomorph hJ (interior_boundary_disjoint hp hJ ha h0)
  exact (hp.continuous.comp continuous_subtype_val).isClosedEmbedding
    (fun u v he => Subtype.ext (h u.2 v.2 he))

end ActualDisk

end GeneralMultibrot.LiftedRectangleDisk
