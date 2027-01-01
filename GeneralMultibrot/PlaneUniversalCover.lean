/-
Private general-degree Multibrot.
Reference Kaarel Kurik, mandelbrot-mlc 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
MLC/UzC.lean, Apache-2.0. Replaces its unbounded analytic uniformization
argument with global topological compression followed by the exact
proved bounded analytic cover.
-/
module

public import GeneralMultibrot.BoundedUniversalCoverCore
public import GeneralMultibrot.TauCeti.Topology.Covering.Factorization
public import GeneralMultibrot.TauCeti.Topology.Covering.Homeomorph
public import GeneralMultibrot.TauCeti.Topology.IsLocalHomeomorph
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Coverings by the plane, in the sense of topology

* `cov_comp`: a composition of coverings is a covering, if the base is locally simply connected;
* `cov_plane`: every nonempty open subset of `ℂ` has a covering by `ℂ` (onto a component), through each of its points;
* `PlaneCov X`: `X` is a covering of an open subset of the plane;
* **`exists_univ`**: a path connected open subset `Y` of such a space `X` has a covering `ℂ → Y`.
Only Mathlib and Tau Ceti are used, and no hypotheses.
-/

open Set Filter Topology Metric Complex Function

namespace GeneralMultibrot.PlaneUniversalCover
open GeneralMultibrot.BoundedUniversalCoverCore

/-- each point has an open simply connected neighborhood that is locally path connected -/
def LSC (X : Type*) [TopologicalSpace X] : Prop := ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ SimplyConnectedSpace U ∧ LocallyPathConnectedSpace U

/-- a lift over a simply connected open set -/
lemma lift_on {E X A : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace A] {p : E → X} (hp : IsCoveringMap p) {U : Set A} [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    {f : A → X} (hf : ContinuousOn f U) {a : A} (ha : a ∈ U) {e : E} (he : p e = f a) : ∃ s : A → E, ContinuousOn s U ∧ (∀ x ∈ U, p (s x) = f x) ∧ s a = e := by
  obtain ⟨L, ⟨h1, h2⟩, -⟩ := hp.existsUnique_continuousMap_lifts (⟨U.domRestrict f, continuousOn_iff_continuous_domRestrict.1 hf⟩ : C(U, X)) ⟨a, ha⟩ e he
  classical
  have hs : ∀ x (hx : x ∈ U), (if h : x ∈ U then L ⟨x, h⟩ else e) = L ⟨x, hx⟩ := fun x hx => dite_eq_left hx
  refine ⟨fun x => if h : x ∈ U then L ⟨x, h⟩ else e, ?_, fun x hx => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact L.continuous.congr fun x => (hs x x.2).symm
  · beta_reduce; rw [hs x hx]; exact congrFun h2 ⟨x, hx⟩
  · beta_reduce; rw [hs a ha, h1]

/-- **A composition of coverings is a covering**, if the base is locally simply connected. -/
theorem cov_comp {E F X : Type*} [TopologicalSpace E] [T2Space E] [TopologicalSpace F] [TopologicalSpace X] [LocallyConnectedSpace X] (hX : LSC X) {p : E → F} {q : F → X} (hp : IsCoveringMap p) (hq : IsCoveringMap q) :
    IsCoveringMap (q ∘ p) := by
  refine IsCoveringMap.of_isLocallyInjective_of_forall_exists_section (hq.continuous.comp hp.continuous) (hq.isLocalHomeomorph.comp hp.isLocalHomeomorph).isLocallyInjective (T2Space.isSeparatedMap _) fun x => ?_
  obtain ⟨U, hU, hx, _, _⟩ := hX x
  refine ⟨U, hU.mem_nhds hx, fun e he => ?_⟩
  obtain ⟨s, s1, s2, s3⟩ := lift_on hq (f := id) continuousOn_id he (e := p e) rfl
  obtain ⟨t, t1, t2, t3⟩ := lift_on hp s1 he (e := e) s3.symm
  exact ⟨t, t1, fun y hy => by rw [comp_apply, t2 y hy, s2 y hy]; rfl, t3⟩

lemma lsc_ball {c : ℂ} {r : ℝ} (hr : 0 < r) : SimplyConnectedSpace (ball c r) ∧ LocallyPathConnectedSpace (ball c r) := by
  have : ContractibleSpace (ball c r) := (convex_ball c r).contractibleSpace ⟨c, mem_ball_self hr⟩
  exact ⟨inferInstance, isOpen_ball.locallyPathConnectedSpace⟩

/-- a space with a local homeomorphism to the plane -/
lemma lsc_of_loc {X : Type*} [TopologicalSpace X] {π : X → ℂ} (hπ : IsLocalHomeomorph π) : LSC X := fun x => by
  obtain ⟨e, hx, -⟩ := hπ x
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hx)
  have ho : IsOpen (e.symm '' ball (e x) r) := e.symm.isOpen_image_of_subset_source isOpen_ball hb
  let h : ball (e x) r ≃ₜ e.symm '' ball (e x) r := e.symm.homeomorphOfImageSubsetSource hb rfl
  obtain ⟨_, _⟩ := lsc_ball (c := e x) hr
  have : ContractibleSpace (ball (e x) r) := (convex_ball _ r).contractibleSpace ⟨_, mem_ball_self hr⟩
  have : ContractibleSpace (e.symm '' ball (e x) r) := h.symm.contractibleSpace
  exact ⟨_, ho, ⟨_, mem_ball_self hr, e.left_inv hx⟩, inferInstance, h.locallyPathConnectedSpace⟩


/-- Every nonempty open subset of the plane has an actual plane covering
through each of its points. We use the checked bounded analytic disk
cover after homeomorphically compressing the whole plane to the unit
disk; this is a purely topological conclusion, with no holomorphic
claim about the unbounded original domain. -/
theorem cov_plane {D : Set ℂ} (hD : IsOpen D) (d : D) :
    ∃ c : ℂ → D, IsCoveringMap c ∧ ∃ z, c z = d := by
  let e : ℂ ≃ₜ ball (0 : ℂ) 1 := Homeomorph.unitBall
  let a : ℂ ≃ₜ ℂ := (Homeomorph.addRight (-(e d : ℂ))).trans
    (Homeomorph.mulRight₀ (1/2 : ℂ) (by norm_num))
  let f : ℂ → ℂ := a ∘ Subtype.val ∘ e
  have hf : IsOpenEmbedding f := a.isOpenEmbedding.comp
    (isOpen_ball.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding)
  let V : Set ℂ := f '' D
  have hV : IsOpen V := hf.isOpenMap _ hD
  have f_eq (z : ℂ) : f z = ((e z : ℂ) - (e d : ℂ)) / 2 := by
    change ((e z : ℂ) + -(e d : ℂ)) * (1/2) = _
    ring
  have hv : V ⊆ ball 0 1 := by
    rintro _ ⟨z,hz,rfl⟩
    rw [f_eq,mem_ball_zero_iff,norm_div]
    norm_num
    have h1 : ‖(e z : ℂ)‖ < 1 := mem_ball_zero_iff.mp (e z).2
    have h2 : ‖(e d : ℂ)‖ < 1 := mem_ball_zero_iff.mp (e d).2
    have h3 := norm_sub_le (e z : ℂ) (e d : ℂ)
    linarith
  have h0 : (0 : ℂ) ∈ V := ⟨d,d.2,by rw [f_eq,sub_self,zero_div]⟩
  obtain ⟨P,hP,hc⟩ := bounded hV hv h0
  let h : D ≃ₜ V := hf.isEmbedding.homeomorphImage _
  let c : ℂ → V := hc.maps.restrict ∘ (Homeomorph.unitBall : ℂ ≃ₜ ball (0 : ℂ) 1)
  have hcov : IsCoveringMap c := (hc.isCov isOpen_ball hV).comp_homeomorph _
  refine ⟨h.symm ∘ c,hcov.homeomorph_comp _,?_⟩
  refine ⟨Homeomorph.unitBall.symm ⟨0,mem_ball_self one_pos⟩,?_⟩
  apply h.injective
  rw [comp_apply,Homeomorph.apply_symm_apply]
  unfold c
  rw [comp_apply,Homeomorph.apply_symm_apply]
  apply Subtype.ext
  change P 0 = f d
  rw [hP,f_eq,sub_self,zero_div]

/-- `X` is a covering of an open subset of the plane -/
def PlaneCov (X : Type*) [TopologicalSpace X] : Prop := ∃ (D : Set ℂ) (π : X → D), IsOpen D ∧ IsCoveringMap π

/-- a map to the plane that is a covering over an open set which contains all its values -/
lemma PlaneCov.of_on {X : Type*} [TopologicalSpace X] {D : Set ℂ} (hD : IsOpen D) {π : X → ℂ} (h : IsCoveringMapOn π D) (hm : ∀ x, π x ∈ D) : PlaneCov X := by
  let e : X ≃ₜ π ⁻¹' D := { toFun := fun x => ⟨x, hm x⟩, invFun := Subtype.val, left_inv := fun _ => rfl, right_inv := fun _ => rfl, continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  exact ⟨D, _, hD, (h.isCoveringMap_restrictPreimage).comp_homeomorph e⟩

lemma PlaneCov.loc {X : Type*} [TopologicalSpace X] (h : PlaneCov X) : ∃ π : X → ℂ, IsLocalHomeomorph π := by
  obtain ⟨D, π, hD, hπ⟩ := h
  exact ⟨_, hD.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp hπ.isLocalHomeomorph⟩

/-- **The universal covering of a part of a covering of a plane domain.** -/
theorem exists_univ {X : Type*} [TopologicalSpace X] (hX : PlaneCov X) {Y : Set X} (hY : IsOpen Y) [PathConnectedSpace Y] : ∃ p : ℂ → Y, IsCoveringMap p ∧ Surjective p := by
  obtain ⟨ψ, hψ⟩ := hX.loc
  obtain ⟨D, π, hD, hπ⟩ := hX
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  have : LocallyPathConnectedSpace X := hψ.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace Y := hY.locallyPathConnectedSpace
  -- a covering of `X`
  obtain ⟨c, hc, z, hz⟩ := cov_plane hD (π y)
  obtain ⟨r, ⟨r1, r2⟩, -⟩ := hπ.existsUnique_continuousMap_lifts (⟨c, hc.continuous⟩ : C(ℂ, D)) z (y : X) hz.symm
  have hr : IsCoveringMap r := hc.of_comp_eq hπ r.continuous r2
  -- the preimage of `Y`
  have hO : IsOpen (r ⁻¹' Y) := hY.preimage r.continuous
  obtain ⟨p, hp, -⟩ := cov_plane hO ⟨z, by rw [mem_preimage, r1]; exact y.2⟩
  have hq := cov_comp (lsc_of_loc (hψ.comp hY.isOpenEmbedding_subtypeVal.isLocalHomeomorph)) hp (hr.restrictPreimage Y)
  refine ⟨_, hq, fun y' => ?_⟩
  let γ := PathConnectedSpace.somePath ((Y.restrictPreimage r ∘ p) 0) y'
  refine ⟨hq.liftPath γ.toContinuousMap 0 γ.source 1, ?_⟩
  exact (congrFun (hq.liftPath_lifts γ.toContinuousMap 0 γ.source) 1).trans γ.target

end GeneralMultibrot.PlaneUniversalCover


-- NOTICE OF MODIFICATION: Revised for Lean 4.37.1 in this Multibrot formalization. See ported/CHANGES.md.
