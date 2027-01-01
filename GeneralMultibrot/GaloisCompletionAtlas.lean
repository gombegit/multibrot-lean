/-
Private general-degree Multibrot actual holomorphic Galois completion.
Build the old local projection charts and the filled cyclic power charts
on the explicit glued Hausdorff topology. Verify all transition maps:
old-old identity, new-new identity/disjoint, new-old actual power
polynomial, old-new its unramified local holomorphic inverse.
-/
module
public import GeneralMultibrot.GaloisCompletionTopology
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs

@[expose] public section

open Set Filter Topology Complex Function
open scoped Manifold ContDiff

noncomputable section
namespace GeneralMultibrot.GaloisCompletionAtlas
open GeneralMultibrot.CyclicPunctureFilling GeneralMultibrot.GaloisCompletionTopology

variable {E J : Type*} [TopologicalSpace E] [Nonempty E]
variable (D : PunctureCollars E J) (P : PowerProjection D)
variable (hp : IsLocalHomeomorph P.p)

/-- Old projection chart supplied by actual local homeomorphism. -/
def oldLocal (e : E) : OpenPartialHomeomorph E ℂ := (hp e).choose

omit [Nonempty E] in
lemma oldLocal_mem (e : E) : e ∈ (oldLocal D P hp e).source :=
  (hp e).choose_spec.1

omit [Nonempty E] in
lemma oldLocal_eq (e : E) : (oldLocal D P hp e : E → ℂ) = P.p :=
  (hp e).choose_spec.2.symm

def oldInclusionPH : OpenPartialHomeomorph E (Filled D) :=
  (old_openEmbedding D).toOpenPartialHomeomorph (old D)

/-- Projection chart on the old part, transplanted into the glued space. -/
def oldChart (e : E) : OpenPartialHomeomorph (Filled D) ℂ :=
  (oldInclusionPH D).symm.trans (oldLocal D P hp e)

theorem oldChart_mem (e : E) : old D e ∈ (oldChart D P hp e).source := by
  unfold oldChart
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨?_,?_⟩
  · simp [oldInclusionPH]
  · change (oldInclusionPH D).symm (old D e) ∈ (oldLocal D P hp e).source
    rw [show (oldInclusionPH D).symm (old D e) = e from
      (old_openEmbedding D).toOpenPartialHomeomorph_left_inv]
    exact oldLocal_mem D P hp e

lemma oldChart_source_old (e : E) {z : Filled D} (hz : z ∈ (oldChart D P hp e).source) :
    ∃ u : E, z = old D u := by
  have h : z ∈ (oldInclusionPH D).target := by
    rw [oldChart] at hz
    exact hz.1
  simpa [oldInclusionPH,eq_comm] using h

/-- An old coordinate really is the filled projection on its whole chart
source. -/
theorem oldChart_projection (e : E) {z : Filled D} (hz : z ∈ (oldChart D P hp e).source) :
    oldChart D P hp e z = filledProjection D P z := by
  obtain ⟨u,rfl⟩ := oldChart_source_old D P hp e hz
  rw [oldChart,OpenPartialHomeomorph.trans_apply]
  rw [show (oldInclusionPH D).symm (old D u) = u from
    (old_openEmbedding D).toOpenPartialHomeomorph_left_inv]
  exact congrFun (oldLocal_eq D P hp e) u

/-- The whole attached disk chart embeds its true open disk in the
filled surface. -/
def attachmentPH (i : J) : OpenPartialHomeomorph unitDisk (Filled D) :=
  letI : Nonempty unitDisk := ⟨diskZero⟩
  (attachChart_openEmbedding D i).toOpenPartialHomeomorph (attachChart D i)

def diskInclusionPH : OpenPartialHomeomorph unitDisk ℂ :=
  letI : Nonempty unitDisk := ⟨diskZero⟩
  unitDisk_open.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val

def newChart (i : J) : OpenPartialHomeomorph (Filled D) ℂ :=
  (attachmentPH D i).symm.trans diskInclusionPH

omit [Nonempty E] in
theorem newChart_source (i : J) :
    (newChart D i).source = Set.range (attachChart D i) := by
  simp [newChart,attachmentPH,diskInclusionPH]

omit [Nonempty E] in
theorem newChart_mem (i : J) : added D i ∈ (newChart D i).source := by
  rw [newChart_source]
  exact ⟨diskZero,attachChart_zero D i⟩

omit [Nonempty E] in
lemma newChart_at_attach (i : J) (w : unitDisk) :
    newChart D i (attachChart D i w) = w := by
  have : Nonempty unitDisk := ⟨diskZero⟩
  rw [newChart,OpenPartialHomeomorph.trans_apply]
  rw [show (attachmentPH D i).symm (attachChart D i w) = w from
    (attachChart_openEmbedding D i).toOpenPartialHomeomorph_left_inv]
  rfl

omit [Nonempty E] in
/-- Exact power projection in a genuine whole-disk chart. -/
theorem newChart_projection (i : J) {z : Filled D} (hz : z ∈ (newChart D i).source) :
    filledProjection D P z =
      P.b i + (P.R i : ℂ) * (newChart D i z)^(P.order i) := by
  rw [newChart_source] at hz
  obtain ⟨w,rfl⟩ := hz
  rw [filledProjection_chart D P i w,newChart_at_attach]

/-- Chosen chart around every actual point. -/
def endChart (z : Filled D) : OpenPartialHomeomorph (Filled D) ℂ :=
  Sum.elim (oldChart D P hp) (newChart D) z.val

lemma endChart_mem (z : Filled D) : z ∈ (endChart D P hp z).source := by
  rcases z with ⟨e | i⟩
  · exact oldChart_mem D P hp e
  · exact newChart_mem D i

/-- Actual charted surface structure. -/
@[implicit_reducible] def endChartedSpace : ChartedSpace ℂ (Filled D) where
  atlas := Set.range (endChart D P hp)
  chartAt := endChart D P hp
  mem_chart_source := endChart_mem D P hp
  chart_mem_atlas := fun z => mem_range_self z

omit [Nonempty E] in
/-- Common elementary description of the actual transition overlap. -/
lemma transition_mem {a b : OpenPartialHomeomorph (Filled D) ℂ} {w : ℂ}
    (hw : w ∈ (a.symm.trans b).source) :
    w ∈ a.target ∧ a.symm w ∈ b.source := by
  simpa [OpenPartialHomeomorph.trans_source] using hw

theorem old_old_transition (e e' : E) :
    DifferentiableOn ℂ ((oldChart D P hp e).symm.trans (oldChart D P hp e'))
      ((oldChart D P hp e).symm.trans (oldChart D P hp e')).source := by
  refine differentiableOn_id.congr ?_
  intro w hw
  obtain ⟨hwt,hws⟩ := transition_mem D hw
  change oldChart D P hp e' ((oldChart D P hp e).symm w) = w
  rw [oldChart_projection D P hp e' hws,
    ← oldChart_projection D P hp e ((oldChart D P hp e).map_target hwt),
    (oldChart D P hp e).right_inv hwt]

theorem new_old_transition (i : J) (e : E) :
    DifferentiableOn ℂ ((newChart D i).symm.trans (oldChart D P hp e))
      ((newChart D i).symm.trans (oldChart D P hp e)).source := by
  have hpw : Differentiable ℂ (fun w : ℂ => P.b i + (P.R i : ℂ)*w^(P.order i)) := by fun_prop
  refine hpw.differentiableOn.congr ?_
  intro w hw
  obtain ⟨hwt,hws⟩ := transition_mem D hw
  change oldChart D P hp e ((newChart D i).symm w) = _
  rw [oldChart_projection D P hp e hws,
    newChart_projection D P i ((newChart D i).map_target hwt),
    (newChart D i).right_inv hwt]

omit [Nonempty E] in
theorem new_new_transition (i j : J) :
    DifferentiableOn ℂ ((newChart D i).symm.trans (newChart D j))
      ((newChart D i).symm.trans (newChart D j)).source := by
  by_cases h : i = j
  · subst j
    refine differentiableOn_id.congr ?_
    intro w hw
    exact (newChart D i).right_inv (transition_mem D hw).1
  · intro w hw
    exact False.elim (by
      obtain ⟨hwt,hws⟩ := transition_mem D hw
      have hwi := (newChart D i).map_target hwt
      rw [newChart_source] at hwi hws
      exact (Set.disjoint_left.mp (attachChart_range_disjoint D h)) hwi hws)

/-- Old to new chart is a true holomorphic inverse branch on the overlap.
The overlap omits the branch center because the old projection omits
the actual branch value. -/
theorem old_new_transition (e : E) (i : J) :
    DifferentiableOn ℂ ((oldChart D P hp e).symm.trans (newChart D i))
      ((oldChart D P hp e).symm.trans (newChart D i)).source := by
  let T := (oldChart D P hp e).symm.trans (newChart D i)
  have hEq (w : ℂ) (hw : w ∈ T.source) :
      P.b i + (P.R i : ℂ) * (T w)^(P.order i) = w := by
    obtain ⟨hwt,hws⟩ := transition_mem D hw
    change P.b i + (P.R i : ℂ) * (newChart D i ((oldChart D P hp e).symm w))^(P.order i) = w
    rw [← newChart_projection D P i hws,
      ← oldChart_projection D P hp e ((oldChart D P hp e).map_target hwt),
      (oldChart D P hp e).right_inv hwt]
  intro w hw
  change DifferentiableWithinAt ℂ T T.source w
  have hT0 : T w ≠ 0 := by
    intro ht
    obtain ⟨hwt,hws⟩ := transition_mem D hw
    have he := hEq w hw
    rw [ht,zero_pow (P.order_pos i).ne',mul_zero,add_zero] at he
    obtain ⟨u,hu⟩ := oldChart_source_old D P hp e ((oldChart D P hp e).map_target hwt)
    have h' := oldChart_projection D P hp e ((oldChart D P hp e).map_target hwt)
    rw [(oldChart D P hp e).right_inv hwt,hu,filledProjection_old] at h'
    exact P.avoids u i (h'.symm.trans he.symm)
  let F : ℂ → ℂ := fun z => P.b i + (P.R i : ℂ) * z^(P.order i)
  have hF : HasDerivAt F ((P.R i : ℂ) * ((P.order i : ℕ) : ℂ) *
      (T w)^(P.order i-1)) (T w) := by
    simpa [F,mul_assoc] using (((hasDerivAt_pow (P.order i) (T w)).const_mul (P.R i : ℂ)).const_add (P.b i))
  have hFn : (P.R i : ℂ) * ((P.order i : ℕ) : ℂ) * (T w)^(P.order i-1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast (P.Rpos i).ne') (by exact_mod_cast (P.order_pos i).ne')) (pow_ne_zero _ hT0)
  have hTc : ContinuousAt T w := T.continuousOn.continuousAt (T.open_source.mem_nhds hw)
  have hEv : ∀ᶠ z in 𝓝 w, F (T z) = id z :=
    Filter.eventually_of_mem (T.open_source.mem_nhds hw) fun z hz => hEq z hz
  exact (HasDerivAt.of_comp_left hTc hF (hasDerivAt_id w) hFn hEv).differentiableAt.differentiableWithinAt

/-- All actual glued atlas coordinate changes are complex differentiable. -/
theorem endChart_transition (x y : Filled D) :
    DifferentiableOn ℂ ((endChart D P hp x).symm.trans (endChart D P hp y))
      ((endChart D P hp x).symm.trans (endChart D P hp y)).source := by
  rcases x with ⟨e | i⟩ <;> rcases y with ⟨e' | j⟩
  · exact old_old_transition D P hp e e'
  · exact old_new_transition D P hp e j
  · exact new_old_transition D P hp i e'
  · exact new_new_transition D i j

/-- The actual globally glued chart structure is a complex analytic
manifold. The transition proof includes the branch-center exclusion for
old-to-new inverse charts. -/
theorem filled_isManifold :
    letI : ChartedSpace ℂ (Filled D) := endChartedSpace D P hp
    IsManifold 𝓘(ℂ) ω (Filled D) := by
  let : ChartedSpace ℂ (Filled D) := endChartedSpace D P hp
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
  simpa [mfld_simps] using (endChart_transition D P hp x y).contDiffOn
    ((endChart D P hp x).symm.trans (endChart D P hp y)).open_source

/-- The filled projection is holomorphic in every actual chart, including
the added points where it is the full power polynomial. -/
theorem filledProjection_coordDiff (z : Filled D) :
    DifferentiableOn ℂ (filledProjection D P ∘ (endChart D P hp z).symm)
      (endChart D P hp z).target := by
  rcases z with ⟨e | i⟩
  · change DifferentiableOn ℂ (filledProjection D P ∘ (oldChart D P hp e).symm)
      (oldChart D P hp e).target
    refine differentiableOn_id.congr ?_
    intro w hw
    rw [Function.comp_apply, ← oldChart_projection D P hp e ((oldChart D P hp e).map_target hw),
      (oldChart D P hp e).right_inv hw]
    rfl
  · change DifferentiableOn ℂ (filledProjection D P ∘ (newChart D i).symm)
      (newChart D i).target
    have hd : Differentiable ℂ (fun w : ℂ => P.b i + (P.R i : ℂ) * w^(P.order i)) := by fun_prop
    refine hd.differentiableOn.congr ?_
    intro w hw
    rw [Function.comp_apply,newChart_projection D P i ((newChart D i).map_target hw),
      (newChart D i).right_inv hw]

/-- The actual filled projection is a holomorphic manifold map. -/
theorem filledProjection_holomorphic :
    letI : ChartedSpace ℂ (Filled D) := endChartedSpace D P hp
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (filledProjection D P) := by
  let : ChartedSpace ℂ (Filled D) := endChartedSpace D P hp
  have : IsManifold 𝓘(ℂ) ω (Filled D) := filled_isManifold D P hp
  apply contMDiff_iff.mpr
  refine ⟨filledProjection_continuous D P,?_⟩
  intro x y
  have he : chartAt ℂ x = endChart D P hp x := rfl
  simpa [mfld_simps,he] using
    (filledProjection_coordDiff D P hp x).contDiffOn (endChart D P hp x).open_target

end GeneralMultibrot.GaloisCompletionAtlas
