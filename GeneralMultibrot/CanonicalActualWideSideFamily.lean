/-
Private general-degree Multibrot. A genuinely wide physical side
family with separated actual ordinary intervals supplies a true
wide marked HP class, not an assumed rectangle width. This is the
direct physical-to-simultaneous-representative interface for AL 5.2.
-/
module
public import GeneralMultibrot.CanonicalWideSimultaneous
public import GeneralMultibrot.CanonicalActualFirstVertical

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open ParametricWidth (Curve width)

lemma actual_physicalHP_diff {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h) (base : ι) :
    DifferentiableOn ℂ (physicalHP (P base) (h base)) upperHP :=
  (H.af base).diff.comp (sl_diff _) (sl_maps (H.pos base))

lemma actual_physicalHP_deriv_ne {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h) (base : ι) :
    ∀ z∈upperHP,deriv (physicalHP (P base) (h base)) z≠0 := by
  intro z hz
  have hi : InjOn (sl (h base)) upperHP := fun u hu v hv he=>by
    have e := congrArg (se (h base)) he
    rwa [se_sl (H.pos _) hu,se_sl (H.pos _) hv] at e
  have hd₁ := (H.af base).diff.differentiableAt
    ((CanonicalQuadCore.isOpen_S _).mem_nhds (sl_maps (H.pos base) hz))
  have hd₂ := (sl_diff (h base)).differentiableAt (isOpen_upperHP.mem_nhds hz)
  have he := (hd₁.hasDerivAt.comp z hd₂.hasDerivAt).deriv
  change deriv (physicalHP (P base) (h base)) z=deriv (P base) (sl (h base) z)*deriv (sl (h base)) z at he
  rw [he]
  exact mul_ne_zero ((H.af base).deriv_ne _ (sl_maps (H.pos _) hz))
    (TauCeti.deriv_ne_zero_of_injOn (sl_diff _) isOpen_upperHP hi hz)

/-- True physical smooth marked side family of width greater than
one yields the actual wide class for which simultaneous geodesics
are available. Separation is precisely exclusion of adjacent marks
and of the same side. -/
theorem actual_wide_class_from_physical_family {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h)
    {Q : MarkedSidePartition ι} {base : ι} (A B : LiftedHPSide H Q base)
    (hsep : A.right<B.left) (Γ : Set (Curve PathI ℂ))
    (hwide : 1<width volume Γ)
    (hΓ : ∀ γ∈Γ,SmoothHPMarkedSide (physicalHP (P base) (h base))
      (actual_physicalHP_diff H base) A.ideal B.ideal γ) :
    ∃ R : WideMarkedSideClass H Q base,R.left=A∧R.right=B := by
  obtain ⟨W,F,G,R⟩ := actual_hp_four_sides A.left_lt_right B.left_lt_right (Or.inr hsep)
  have R' : FullMarkedHPRectangle W A.ideal B.ideal F G := by rw [A.interval,B.interval];exact R
  have hW := physical_marked_HP_width R' (actual_physicalHP_diff H base) (actual_physicalHP_deriv_ne H base) Γ hΓ
  have hw : 1<W := by
    by_contra! hn
    exact not_lt_of_ge (hW.trans ((ENNReal.ofReal_le_ofReal hn).trans_eq ENNReal.ofReal_one)) hwide
  have hA := A.chosen_mem
  have hB := B.chosen_mem
  rw [A.interval] at hA
  rw [B.interval] at hB
  exact ⟨⟨A,B,hA.2.trans (hsep.trans hB.1),W,hw,F,G,R'.rect⟩,rfl,rfl⟩

end GeneralMultibrot.CanonicalIdeal
