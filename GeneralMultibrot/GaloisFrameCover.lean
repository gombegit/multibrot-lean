/-
Private general-degree Galois regularization. Reference: Kurik,
mandelbrot-mlc pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
MLC/SurfaceCoverJ-L.lean (fiber-power/frame-cover construction), Apache-2.0.
The frame space here is an actual topological space of distinct tuples in
a single fiber of the given covering. Local covering trivializations are
constructed explicitly. No branched holomorphic surface extension is
asserted by this module.
-/
module
public import GeneralMultibrot.ActualMonodromyQA
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

open Set Filter Topology Function
open unitInterval
open GeneralMultibrot.ActualMonodromyQA

namespace GeneralMultibrot.GaloisFrameCover

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- An actual frame of n+1 distinct points in one physical fiber. Positivity
    of the frame size is built into the index, so the first point is defined. -/
abbrev Frame (p : E → X) (n : ℕ) :=
  {u : Fin (n + 1) → E // Function.Injective u ∧ ∀ i, p (u i) = p (u 0)}

/-- Actual frame projection. -/
def frameProjection (p : E → X) (n : ℕ) (u : Frame p n) : X := p (u.1 0)

/-- Local discrete frame labels consist of distinct labels of the actual
    evenly covered fiber. -/
abbrev LabelFrame (Lab : Type*) (n : ℕ) := {l : Fin (n + 1) → Lab // Function.Injective l}

variable {p : E → X} {n : ℕ}

omit [TopologicalSpace X] in
lemma frame_eval_cont (i : Fin (n + 1)) : Continuous (fun u : Frame p n => u.1 i) :=
  (continuous_apply i).comp continuous_subtype_val

lemma frame_projection_cont (hp : Continuous p) : Continuous (frameProjection p n) :=
  hp.comp (frame_eval_cont 0)

/-- Extract any coordinate of a frame over a specified open set U, as an
    actual point of the original covering preimage of U. -/
def frameOverCoord {U : Set X} (u : frameProjection p n ⁻¹' U) (i : Fin (n + 1)) : p ⁻¹' U :=
  ⟨u.1.1 i, by change p (u.1.1 i) ∈ U; rw [u.1.2.2 i]; exact u.2⟩

omit [TopologicalSpace X] in
lemma frameOverCoord_cont {U : Set X} (i : Fin (n + 1)) :
    Continuous (fun u : frameProjection p n ⁻¹' U => frameOverCoord u i) :=
  ((frame_eval_cont i).comp continuous_subtype_val).subtype_mk _

section LocalTrivialization
variable {U : Set X} {Lab : Type*} [TopologicalSpace Lab]
variable (H : (p ⁻¹' U) ≃ₜ U × Lab) (hH : ∀ u, (H u).1.1 = p u)
include hH

/-- Over U, each coordinate has the same physical basepoint and a distinct
    local label. -/
lemma frame_coord_base (u : frameProjection p n ⁻¹' U) (i : Fin (n + 1)) :
    (H (frameOverCoord u i)).1 = ⟨frameProjection p n u, u.2⟩ :=
  Subtype.ext ((hH _).trans (u.1.2.2 i))

/-- The actual frame map to base point and ordered distinct local labels. -/
def frameForward (u : frameProjection p n ⁻¹' U) : U × LabelFrame Lab n :=
  ⟨⟨frameProjection p n u, u.2⟩,
    ⟨fun i => (H (frameOverCoord u i)).2,
      fun i j h => u.1.2.1 (congrArg Subtype.val (H.injective
        (Prod.ext ((frame_coord_base H hH u i).trans (frame_coord_base H hH u j).symm) h)))⟩⟩

/-- Local inverse: take each actual sheet point using the same physical
    base and its respective distinct label. -/
def frameBackward (v : U × LabelFrame Lab n) : frameProjection p n ⁻¹' U := by
  let u : Fin (n + 1) → E := fun i => (H.symm (v.1, v.2.1 i)).1
  have hu : ∀ i, p (u i) = v.1.1 := fun i =>
    (hH _).symm.trans (congrArg (fun x : U × Lab => x.1.1) (H.apply_symm_apply (v.1, v.2.1 i)))
  have hi : Function.Injective u := fun i j he =>
    v.2.2 (congrArg Prod.snd (H.symm.injective (Subtype.ext he)))
  exact ⟨⟨u, hi, fun i => (hu i).trans (hu 0).symm⟩,
    by change p (u 0) ∈ U; rw [hu 0]; exact v.1.2⟩

lemma frameBackward_coord (v : U × LabelFrame Lab n) (i : Fin (n + 1)) :
    frameOverCoord (frameBackward H hH v) i = H.symm (v.1, v.2.1 i) := by
  apply Subtype.ext
  rfl

lemma frameBackward_base (v : U × LabelFrame Lab n) :
    frameProjection p n (frameBackward H hH v) = v.1.1 := by
  change p (H.symm (v.1, v.2.1 0)) = v.1.1
  exact (hH _).symm.trans (congrArg (fun x : U × Lab => x.1.1) (H.apply_symm_apply (v.1, v.2.1 0)))

/-- Local frame trivialization over U. Its inverse and continuity are
    explicit in actual tuples and the original covering's homeomorphism. -/
noncomputable def frameTrivialization (hp : Continuous p) :
    (frameProjection p n ⁻¹' U) ≃ₜ U × LabelFrame Lab n where
  toFun := frameForward H hH
  invFun := frameBackward H hH
  left_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change (H.symm ((frameForward H hH u).1, (frameForward H hH u).2.1 i) : E) = u.1.1 i
    have he : H (frameOverCoord u i) = ((frameForward H hH u).1, (frameForward H hH u).2.1 i) :=
      Prod.ext (frame_coord_base H hH u i) rfl
    rw [← he, H.symm_apply_apply]
    rfl
  right_inv v := by
    apply Prod.ext
    · apply Subtype.ext
      exact frameBackward_base H hH v
    · apply Subtype.ext
      funext i
      change (H (frameOverCoord (frameBackward H hH v) i)).2 = v.2.1 i
      rw [frameBackward_coord, H.apply_symm_apply]
  continuous_toFun := by
    apply Continuous.prodMk
    · exact ((frame_projection_cont (n := n) hp).comp continuous_subtype_val).subtype_mk _
    · exact (continuous_pi fun i => continuous_snd.comp (H.continuous.comp (frameOverCoord_cont i))).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_pi fun i => continuous_subtype_val.comp (H.symm.continuous.comp
      (continuous_fst.prodMk ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))))

end LocalTrivialization

/-- The actual frame projection is itself a true covering map. Every local
    trivialization is explicitly constructed from the given covering, not a
    postulated regularity or a symbolic sheet permutation. -/
theorem frame_isCoveringMap (hp : IsCoveringMap p) (n : ℕ) : IsCoveringMap (frameProjection p n) := by
  intro x
  obtain ⟨hI, U, hxU, hU, hpU, H, hH⟩ := hp x
  have : DiscreteTopology (p ⁻¹' {x}) := hI
  have : DiscreteTopology (LabelFrame (p ⁻¹' {x}) n) := inferInstance
  have hcov : IsEvenlyCovered (frameProjection p n) x (LabelFrame (p ⁻¹' {x}) n) :=
    ⟨inferInstance, U, hxU, hU, hU.preimage (frame_projection_cont hp.continuous),
      frameTrivialization H hH hp.continuous, fun u => rfl⟩
  exact hcov.to_isEvenlyCovered_preimage

/-- Exact fiber equivalence between actual frames over x and ordered distinct
    labels of the original actual fiber over x. -/
def frameFiberEquiv (x : X) : (frameProjection p n ⁻¹' {x}) ≃ LabelFrame (p ⁻¹' {x}) n where
  toFun u := ⟨fun i => ⟨u.1.1 i, (u.1.2.2 i).trans u.2⟩,
    fun _i _j he => u.1.2.1 (congrArg Subtype.val he)⟩
  invFun l := ⟨⟨fun i => (l.1 i : E),
    fun _i _j he => l.2 (Subtype.ext he), fun i => (l.1 i).2.trans (l.1 0).2.symm⟩, (l.1 0).2⟩
  left_inv _u := Subtype.ext (Subtype.ext rfl)
  right_inv _l := Subtype.ext (funext fun _i => Subtype.ext rfl)


/-- With exactly n+1 sheets, a distinct ordered frame is a full bijective
    labeling of the real covering fiber. -/
noncomputable def fullLabelEquiv {Lab : Type*} [Fintype Lab]
    (hcard : Fintype.card Lab = n + 1) : LabelFrame Lab n ≃ (Fin (n + 1) ≃ Lab) where
  toFun l := Equiv.ofBijective l.1 ((Fintype.bijective_iff_injective_and_card l.1).mpr
    ⟨l.2, by simpa using hcard.symm⟩)
  invFun e := ⟨e, e.injective⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := by apply Equiv.ext; intro i; rfl

omit [TopologicalSpace E] [TopologicalSpace X] in
/-- The actual full-frame covering has D! sheets at a D-point base fiber. -/
theorem full_frame_fiber_card (x : X) [Finite (p ⁻¹' {x})]
    (hcard : Nat.card (p ⁻¹' {x}) = n + 1) :
    Nat.card (frameProjection p n ⁻¹' {x}) = (n + 1).factorial := by
  classical
  let : Fintype (p ⁻¹' {x}) := Fintype.ofFinite _
  have hcard' : Fintype.card (p ⁻¹' {x}) = n + 1 := by simpa [Nat.card_eq_fintype_card] using hcard
  let e : Fin (n + 1) ≃ (p ⁻¹' {x}) := Fintype.equivOfCardEq (by simpa using hcard'.symm)
  calc
    Nat.card (frameProjection p n ⁻¹' {x}) = Nat.card (Fin (n + 1) ≃ (p ⁻¹' {x})) :=
      Nat.card_congr ((frameFiberEquiv x).trans (fullLabelEquiv hcard'))
    _ = Nat.card (Equiv.Perm (Fin (n + 1))) := Nat.card_congr (Equiv.equivCongr (Equiv.refl _) e.symm)
    _ = (n + 1).factorial := by rw [Nat.card_perm, Nat.card_fin]

/-- Each frame monodromy coordinate is the actual lifted monodromy of the
    original covering, via the actual continuous coordinate evaluation map.
    This proves the link of the frame cover to real monodromy, rather than
    assigning a combinatorial permutation to the frame. -/
theorem frame_monodromy_coordinate (hp : IsCoveringMap p) {x y : X} (γ : Path x y)
    (a : frameProjection p n ⁻¹' {x}) (i : Fin (n + 1)) :
    ((frame_isCoveringMap hp n).monodromy (.mk γ) a).1.1 i =
      (hp.monodromy (.mk γ) ((frameFiberEquiv x a).1 i) : E) := by
  let hc := frame_isCoveringMap hp n
  let Γ := hc.liftPath γ.toContinuousMap (a : Frame p n) (γ.source.trans a.2.symm)
  let Γi : C(↑unitInterval, E) := ⟨fun t => (Γ t).1 i, (frame_eval_cont i).comp Γ.continuous⟩
  have hΓi : p ∘ Γi = γ := funext fun t =>
    ((Γ t).2.2 i).trans (congrFun (hc.liftPath_lifts γ.toContinuousMap (a : Frame p n) (γ.source.trans a.2.symm)) t)
  have hΓi0 : Γi 0 = ((frameFiberEquiv x a).1 i : E) := by
    change (Γ 0).1 i = a.1.1 i
    exact congrArg (fun u : Frame p n => u.1 i) (hc.liftPath_zero γ.toContinuousMap (a : Frame p n) (γ.source.trans a.2.symm))
  have hE := hp.monodromy_eq_apply_one (γ := γ) (Γ := Γi) hΓi hΓi0
  have hF := congrArg (fun u : Frame p n => u.1 i) (hc.coe_monodromy_mk γ a)
  exact hF.trans hE.symm

/-- Permuting actual local labels, with injectivity maintained. -/
def actOnLabels {Lab : Type*} (g : Equiv.Perm Lab) (l : LabelFrame Lab n) : LabelFrame Lab n :=
  ⟨g ∘ l.1, g.injective.comp l.2⟩

/-- Monodromy transport of an actual frame is exactly pointwise transport of
    its original physical labels, for all homotopy classes of loops. -/
theorem frame_monodromy_label (hp : IsCoveringMap p) {x : X} (γ : Path.Homotopic.Quotient x x)
    (a : frameProjection p n ⁻¹' {x}) :
    frameFiberEquiv x ((frame_isCoveringMap hp n).monodromy γ a) =
      actOnLabels (hp.monodromyPerm x (FundamentalGroup.fromPath γ)) (frameFiberEquiv x a) := by
  obtain ⟨γ⟩ := γ
  apply Subtype.ext
  funext i
  apply Subtype.ext
  exact frame_monodromy_coordinate hp γ a i

/-- The physical regular-component fiber: frames joined to the one marked
    full frame by an actual path in the total frame-cover space. -/
def regularFrameFiber {x : X} (a : frameProjection p n ⁻¹' {x}) : Set (frameProjection p n ⁻¹' {x}) :=
  {b | Joined (a : Frame p n) (b : Frame p n)}

/-- The true connected-path-component fiber of the frame covering is exactly
    a torsor for the original actual monodromy permutation group. This
    removes the arbitrary regular sheet group assumption from the unbranched
    portion of the Galois closure construction. -/
noncomputable def regularFrameFiberEquivMonodromy (hp : IsCoveringMap p)
    {x : X} (a : frameProjection p n ⁻¹' {x})
    (hFull : Surjective (frameFiberEquiv x a).1) :
    monodromyGroup hp x ≃ regularFrameFiber a := by
  let hc := frame_isCoveringMap hp n
  let gToFrame : monodromyGroup hp x → frameProjection p n ⁻¹' {x} := fun g =>
    (frameFiberEquiv x).symm (actOnLabels g.1 (frameFiberEquiv x a))
  have hEq (g : monodromyGroup hp x) (β : FundamentalGroup X x) (hg : hp.monodromyPerm x β = g.1) :
      gToFrame g = hc.monodromy β.toPath a := by
    apply (frameFiberEquiv x).injective
    change frameFiberEquiv x ((frameFiberEquiv x).symm (actOnLabels g.1 (frameFiberEquiv x a))) = _
    rw [Equiv.apply_symm_apply, ← hg, frame_monodromy_label hp β.toPath a]
  have hmem (g : monodromyGroup hp x) : gToFrame g ∈ regularFrameFiber a := by
    obtain ⟨β, hβ⟩ := g.2
    have he := hEq g β hβ
    let γ := Quotient.out β.toPath
    have hrep : Path.Homotopic.Quotient.mk γ = β.toPath := Quotient.out_eq _
    have hm : ∃ γ : Path x x, (∀ t, γ t ∈ (univ : Set X)) ∧ hc.monodromy (.mk γ) a = gToFrame g :=
      ⟨γ, fun _ => trivial, by rw [hrep, ← he]⟩
    have hj := (actual_local_loop_iff_joinedIn hc).mp hm
    exact hj.joined
  let G : monodromyGroup hp x → regularFrameFiber a := fun g => ⟨gToFrame g, hmem g⟩
  have hGinj : Injective G := by
    intro g g' he
    apply Subtype.ext
    apply Equiv.ext
    intro z
    obtain ⟨i, hi⟩ := hFull z
    have hlabel := congrArg (fun b : regularFrameFiber a => frameFiberEquiv x b.1) he
    change actOnLabels g.1 (frameFiberEquiv x a) = actOnLabels g'.1 (frameFiberEquiv x a) at hlabel
    have hcoord := congrFun (congrArg Subtype.val hlabel) i
    change g.1 ((frameFiberEquiv x a).1 i) = g'.1 ((frameFiberEquiv x a).1 i) at hcoord
    rwa [hi] at hcoord
  have hGsurj : Surjective G := by
    intro b
    have hj : JoinedIn (frameProjection p n ⁻¹' (univ : Set X)) (a : Frame p n) (b.1 : Frame p n) := by
      rw [preimage_univ, joinedIn_univ]
      exact b.2
    obtain ⟨γ, -, hmon⟩ := (actual_local_loop_iff_joinedIn hc).mpr hj
    let β := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
    let g : monodromyGroup hp x := ⟨hp.monodromyPerm x β, ⟨β, rfl⟩⟩
    refine ⟨g, Subtype.ext ?_⟩
    change gToFrame g = b.1
    rw [hEq g β rfl]
    exact hmon
  exact Equiv.ofBijective G ⟨hGinj, hGsurj⟩

/-- In particular the actual regular frame component has the genuine
    monodromy degree at every chosen full frame fiber, bounded by D!.
    The covering projection is actual, and the cardinal is not postulated. -/
theorem regular_frame_fiber_degree (hp : IsCoveringMap p) {x : X} (a : frameProjection p n ⁻¹' {x})
    [Finite (p ⁻¹' {x})] (hcard : Nat.card (p ⁻¹' {x}) = n + 1) :
    Nat.card (regularFrameFiber a) = Nat.card (monodromyGroup hp x) ∧
      Nat.card (regularFrameFiber a) ≤ (n + 1).factorial := by
  classical
  let : Fintype (p ⁻¹' {x}) := Fintype.ofFinite _
  have hcard' : Fintype.card (p ⁻¹' {x}) = n + 1 := by simpa [Nat.card_eq_fintype_card] using hcard
  have hFull : Surjective (frameFiberEquiv x a).1 :=
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(frameFiberEquiv x a).2, by simpa using hcard'.symm⟩).2
  have he := (Nat.card_congr (regularFrameFiberEquivMonodromy hp a hFull)).symm
  have hbound := monodromy_degree_le_factorial hp x
  rw [hcard] at hbound
  exact ⟨he, he.le.trans hbound⟩


/-- A path component of a genuine covering is itself a covering over a
    locally path-connected base. In a connected refinement V of an evenly
    covered neighbourhood, each entire local sheet either belongs to the
    chosen component or is absent. We construct the restricted covering's
    actual local homeomorphism explicitly. -/
theorem component_isCoveringMap [LocallyPathConnectedSpace X]
    (hp : IsCoveringMap p) (e₀ : E) :
    IsCoveringMap (fun z : pathComponent e₀ => p z) := by
  intro x
  obtain ⟨hdisc, U, hxU, hU, hpU, H, hH⟩ := hp x
  have : DiscreteTopology (p ⁻¹' {x}) := hdisc
  let V := pathComponentIn U x
  have hVo : IsOpen V := hU.pathComponentIn x
  have hxV : x ∈ V := mem_pathComponentIn_self hxU
  have hVU : V ⊆ U := pathComponentIn_subset
  let J : Set (p ⁻¹' {x}) := {i | (H.symm (⟨x, hxU⟩, i) : E) ∈ pathComponent e₀}
  have : DiscreteTopology J := inferInstance
  let f : pathComponent e₀ → X := fun z => p z
  have hf : Continuous f := hp.continuous.comp continuous_subtype_val
  have hsheet (w : p ⁻¹' U) (hw : p w ∈ V) : (w : E) ∈ pathComponent e₀ ↔ (H w).2 ∈ J := by
    have hj : JoinedIn U x ((H w).1 : X) := by rw [hH]; exact hw
    have hjoinU : Joined (⟨x, hxU⟩ : U) (H w).1 := hj.joined_subtype
    have hjoin := (hjoinU.prod (Joined.refl (H w).2)).map (continuous_subtype_val.comp H.symm.continuous)
    have he : Joined (H.symm (⟨x, hxU⟩, (H w).2) : E) (w : E) := by simpa using hjoin
    exact ⟨fun h => h.trans he.symm, fun h => h.trans he⟩
  let coord : (f ⁻¹' V) → (p ⁻¹' U) := fun z => ⟨z.1.1, hVU z.2⟩
  have hc : Continuous coord := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let backCoord : V × J → (p ⁻¹' U) := fun v => H.symm (⟨v.1, hVU v.1.2⟩, v.2)
  have hbc : Continuous backCoord := H.symm.continuous.comp
    (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk (continuous_subtype_val.comp continuous_snd))
  have hbP (v : V × J) : p (backCoord v) = v.1.1 :=
    (hH _).symm.trans (congrArg (fun z : U × (p ⁻¹' {x}) => z.1.1) (H.apply_symm_apply _))
  have hbV (v : V × J) : p (backCoord v) ∈ V := hbP v ▸ v.1.2
  have hbZ (v : V × J) : (backCoord v : E) ∈ pathComponent e₀ :=
    (hsheet _ (hbV v)).mpr (by dsimp [backCoord]; rw [H.apply_symm_apply]; exact v.2.2)
  let fwd : (f ⁻¹' V) → V × J := fun z =>
    ⟨⟨f z, z.2⟩, ⟨(H (coord z)).2, (hsheet (coord z) z.2).mp z.1.2⟩⟩
  let bwd : V × J → (f ⁻¹' V) := fun v => ⟨⟨backCoord v, hbZ v⟩, hbV v⟩
  let e : (f ⁻¹' V) ≃ₜ V × J := {
    toFun := fwd
    invFun := bwd
    left_inv := by
      intro z
      apply Subtype.ext
      apply Subtype.ext
      change (H.symm ((⟨(fwd z).1.1, hVU (fwd z).1.2⟩ : U), (fwd z).2.1) : E) = z.1.1
      have he : H (coord z) = ((⟨(fwd z).1.1, hVU (fwd z).1.2⟩ : U), (fwd z).2.1) :=
        Prod.ext (Subtype.ext (hH _)) rfl
      rw [← he, H.symm_apply_apply]
    right_inv := by
      intro v
      apply Prod.ext
      · exact Subtype.ext (hbP v)
      · apply Subtype.ext
        change (H (backCoord v)).2 = v.2.1
        dsimp [backCoord]
        rw [H.apply_symm_apply]
    continuous_toFun := by
      exact ((hf.comp continuous_subtype_val).subtype_mk _).prodMk
        ((continuous_snd.comp (H.continuous.comp hc)).subtype_mk _)
    continuous_invFun := ((continuous_subtype_val.comp hbc).subtype_mk _).subtype_mk _ }
  have hcov : IsEvenlyCovered f x J := ⟨inferInstance, V, hxV, hVo, hVo.preimage hf, e, fun _ => rfl⟩
  exact hcov.to_isEvenlyCovered_preimage

/-- The actual regular unbranched frame-cover component of a chosen frame.
    Its projection is a true covering of the original base. -/
theorem regular_frame_component_cover [LocallyPathConnectedSpace X] (hp : IsCoveringMap p)
    (a : Frame p n) : IsCoveringMap (fun b : pathComponent a => frameProjection p n b) :=
  component_isCoveringMap (frame_isCoveringMap hp n) a

omit [TopologicalSpace X] in
/-- The factor map to the original actual covering is continuous and
    commutes with the base projection. -/
theorem regular_frame_component_factor (a : Frame p n) :
    ∃ F : C(pathComponent a, E), ∀ b, p (F b) = frameProjection p n b :=
  ⟨⟨fun b => b.1.1 0, (frame_eval_cont 0).comp continuous_subtype_val⟩, fun _ => rfl⟩


/-! Regularity of the actual unbranched component. Reordering a frame is an
actual deck homeomorphism; the permutations preserving the chosen path
component act transitively on its fibers. -/

/-- Actual frame reordering (right permutation of the ordered tuple). -/
def permuteFrame (sig : Equiv.Perm (Fin (n + 1))) (u : Frame p n) : Frame p n :=
  ⟨u.1 ∘ sig, u.2.1.comp sig.injective, fun i => (u.2.2 (sig i)).trans (u.2.2 (sig 0)).symm⟩

omit [TopologicalSpace E] [TopologicalSpace X] in
/-- Reordering does not change the actual projection. -/
lemma permuteFrame_projection (sig : Equiv.Perm (Fin (n + 1))) (u : Frame p n) :
    frameProjection p n (permuteFrame sig u) = frameProjection p n u := u.2.2 (sig 0)

/-- The reordering is a genuine deck homeomorphism of the total frame space. -/
def framePermutationHomeomorph (sig : Equiv.Perm (Fin (n + 1))) : Frame p n ≃ₜ Frame p n where
  toFun := permuteFrame sig
  invFun := permuteFrame sig.symm
  left_inv u := Subtype.ext (funext fun i => by change u.1 (sig (sig.symm i)) = u.1 i; simp)
  right_inv u := Subtype.ext (funext fun i => by change u.1 (sig.symm (sig i)) = u.1 i; simp)
  continuous_toFun := (continuous_pi fun i => (frame_eval_cont (sig i) : Continuous (fun u : Frame p n => u.1 (sig i)))).subtype_mk _
  continuous_invFun := (continuous_pi fun i => (frame_eval_cont (sig.symm i) : Continuous (fun u : Frame p n => u.1 (sig.symm i)))).subtype_mk _

omit [TopologicalSpace E] [TopologicalSpace X] in
/-- Two actual full frames over the same physical point differ by exactly
    a reordering. Surjectivity here means every point of the actual original
    fiber is enumerated. -/
theorem full_frames_reorder {x : X} (a b : frameProjection p n ⁻¹' {x})
    (ha : Surjective (frameFiberEquiv x a).1) (hb : Surjective (frameFiberEquiv x b).1) :
    ∃ sig : Equiv.Perm (Fin (n + 1)), permuteFrame sig (a : Frame p n) = b := by
  let ea := Equiv.ofBijective (frameFiberEquiv x a).1 ⟨(frameFiberEquiv x a).2, ha⟩
  let eb := Equiv.ofBijective (frameFiberEquiv x b).1 ⟨(frameFiberEquiv x b).2, hb⟩
  let sig : Equiv.Perm (Fin (n + 1)) := eb.trans ea.symm
  refine ⟨sig, Subtype.ext (funext fun i => ?_)⟩
  have he : ea (sig i) = eb i := by dsimp [sig]; simp
  exact congrArg Subtype.val he

/-- A homeomorphism carrying one point of a path component to another point
    of the same component preserves that entire component. Its inverse
    does likewise, so it restricts to a genuine deck homeomorphism there. -/
lemma homeomorph_maps_pathComponent {A : Type*} [TopologicalSpace A] (H : A ≃ₜ A)
    {base u : A} (hu : u ∈ pathComponent base) (hHu : H u ∈ pathComponent base) :
    MapsTo H (pathComponent base) (pathComponent base) := fun _z hz =>
  hHu.trans ((hu.symm.trans hz).map H.continuous)

/-- Restriction of a component-preserving deck homeomorphism to the actual
    path component, with all continuity and inverse conditions. -/
def restrictToPathComponent {A : Type*} [TopologicalSpace A] (H : A ≃ₜ A)
    {base u : A} (hu : u ∈ pathComponent base) (hHu : H u ∈ pathComponent base) :
    pathComponent base ≃ₜ pathComponent base := by
  have hmap := homeomorph_maps_pathComponent H hu hHu
  have hmap' : MapsTo H.symm (pathComponent base) (pathComponent base) :=
    homeomorph_maps_pathComponent H.symm hHu (by simpa using hu)
  exact {
    toFun := hmap.restrict
    invFun := hmap'.restrict
    left_inv := fun z => Subtype.ext (H.symm_apply_apply z.1)
    right_inv := fun z => Subtype.ext (H.apply_symm_apply z.1)
    continuous_toFun := (H.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (H.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

omit [TopologicalSpace X] in
/-- Actual deck transitivity on every fiber of the chosen regular frame
    component, assuming the original covering has finite constant degree
    n+1. Every deck map is an actual homeomorphism preserving the base
    projection. Combined with `regular_frame_component_cover`, this gives
    the unbranched regular covering required for Galois regularization. -/
theorem regular_frame_deck_transitive (a₀ : Frame p n)
    [∀ x : X, Finite (p ⁻¹' {x})]
    (hcard : ∀ x : X, Nat.card (p ⁻¹' {x}) = n + 1)
    (u v : pathComponent a₀) (he : frameProjection p n u = frameProjection p n v) :
    ∃ H : pathComponent a₀ ≃ₜ pathComponent a₀,
      H u = v ∧ ∀ z, frameProjection p n (H z) = frameProjection p n z := by
  let x := frameProjection p n u
  let a : frameProjection p n ⁻¹' {x} := ⟨u, rfl⟩
  let b : frameProjection p n ⁻¹' {x} := ⟨v, he.symm⟩
  let : Fintype (p ⁻¹' {x}) := Fintype.ofFinite _
  have hc : Fintype.card (p ⁻¹' {x}) = n + 1 := by simpa [Nat.card_eq_fintype_card] using hcard x
  have hFull (r : frameProjection p n ⁻¹' {x}) : Surjective (frameFiberEquiv x r).1 :=
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(frameFiberEquiv x r).2, by simpa using hc.symm⟩).2
  obtain ⟨sig, hsig⟩ := full_frames_reorder a b (hFull a) (hFull b)
  let H := framePermutationHomeomorph (p := p) sig
  have hHu : H (u : Frame p n) ∈ pathComponent a₀ := by
    change permuteFrame sig (a : Frame p n) ∈ pathComponent a₀
    rw [hsig]
    exact v.2
  let H' := restrictToPathComponent H u.2 hHu
  refine ⟨H', ?_, fun z => ?_⟩
  · apply Subtype.ext
    change permuteFrame sig (a : Frame p n) = (b : Frame p n)
    exact hsig
  · change frameProjection p n (permuteFrame sig z.1) = frameProjection p n z.1
    exact permuteFrame_projection sig z.1


/-- The fiber of the *restricted actual covering projection* agrees with the
    regular component fiber already identified by monodromy. -/
def regularComponentFiberEquiv {x : X} (a : frameProjection p n ⁻¹' {x}) :
    ((fun b : pathComponent (a : Frame p n) => frameProjection p n b) ⁻¹' {x}) ≃ regularFrameFiber a where
  toFun b := ⟨⟨b.1, b.2⟩, b.1.2⟩
  invFun b := ⟨⟨b.1, b.2⟩, b.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The true restricted regular-cover projection at its chosen base point
    has degree L=|monodromy|≤D!, not merely the full D!-sheet frame degree. -/
theorem regular_component_projection_degree (hp : IsCoveringMap p) {x : X}
    (a : frameProjection p n ⁻¹' {x}) [Finite (p ⁻¹' {x})]
    (hcard : Nat.card (p ⁻¹' {x}) = n + 1) :
    Nat.card ((fun b : pathComponent (a : Frame p n) => frameProjection p n b) ⁻¹' {x}) =
        Nat.card (monodromyGroup hp x) ∧
      Nat.card ((fun b : pathComponent (a : Frame p n) => frameProjection p n b) ⁻¹' {x}) ≤
        (n + 1).factorial := by
  rw [Nat.card_congr (regularComponentFiberEquiv a)]
  exact regular_frame_fiber_degree hp a hcard

/-- The actual regular frame factor map onto the original connected source is
    surjective. Lift the physical projection of a path in the original source
    through the frame cover component; its zeroth coordinate is the unique
    lift of that very path. -/
theorem regular_component_factor_surjective [LocallyPathConnectedSpace X] [PathConnectedSpace E]
    (hp : IsCoveringMap p) (a : Frame p n) :
    Surjective (fun b : pathComponent a => b.1.1 0) := by
  intro z
  let Γ := PathConnectedSpace.somePath (a.1 0) z
  let f : pathComponent a → E := fun b => b.1.1 0
  let g : pathComponent a → X := fun b => frameProjection p n b
  have hf : Continuous f := (frame_eval_cont 0).comp continuous_subtype_val
  let a' : pathComponent a := ⟨a, Joined.refl a⟩
  let γ := Γ.map hp.continuous
  have hbase : γ 0 = g a' := by simp [γ, g, a', frameProjection]
  let hcover := regular_frame_component_cover hp a
  obtain ⟨L, hL, hL0⟩ := hcover.exists_path_lifts γ.toContinuousMap a' hbase
  have hEq : (fun t => f (L t)) = Γ := hp.eq_of_comp_eq (hf.comp L.continuous) Γ.continuous
    (funext fun t => congrFun hL t) 0 (by simp [hL0, f, a'])
  exact ⟨L 1, (congrFun hEq 1).trans Γ.target⟩

end GeneralMultibrot.GaloisFrameCover


-- NOTICE OF MODIFICATION: Revised for Lean 4.37.1 in this Multibrot formalization. See ported/CHANGES.md.
