/-
The width calculus for a nonproper actual locally injective map,
as required for AL's iterated immersions. Source measure is the true
coordinate pullback area, not postulated multiplicativity. In the
finite-degree direction only a fiber bound is needed.
-/
module
public import GeneralMultibrot.CoverPathWidthTransfer

@[expose] public section
open Set Filter Topology Function MeasureTheory
open scoped ENNReal
noncomputable section

namespace GeneralMultibrot.LocalPathWidthTransfer
open GeneralMultibrot.GaloisModulus GeneralMultibrot.GaloisMeasure
open GeneralMultibrot.PathModulusSeries GeneralMultibrot.CoverPathWidthTransfer

variable {A B : Type*} [TopologicalSpace A] [PolishSpace A]
  [MeasurableSpace A] [BorelSpace A] [TopologicalSpace B] [T2Space B]
  [MeasurableSpace B] [BorelSpace B] {p : A→B}

/-- An actual open locally injective map need not be a covering. -/
def locallyInjective (p : A→B) : Prop := ∀ a,∃ V∈𝓝 a,InjOn p V

def localArea (hp : Continuous p) (hl : locallyInjective p) (ν : Measure B) : Measure A :=
  (exists_area hp hl ν).choose

theorem localArea_apply (hp : Continuous p) (hl : locallyInjective p) (ν : Measure B)
    {S : Set A} (hS : MeasurableSet S) :
    localArea hp hl ν S=∫⁻ b,((S∩p ⁻¹' {b}).encard:ℝ≥0∞) ∂ν :=
  (exists_area hp hl ν).choose_spec S hS

theorem local_fiber_measurable (hp : Continuous p) (hl : locallyInjective p)
    {f : A→ℝ≥0∞} (hf : Measurable f) : Measurable (fiberMass p f) := by
  refine Measurable.ennreal_induction (motive := fun f => Measurable (fiberMass p f)) ?_ ?_ ?_ hf
  · intro c S hS
    have H : fiberMass p (S.indicator fun _ => c) =
      fun y => c * ((S ∩ p ⁻¹' {y}).encard : ℝ≥0∞) := by
      funext y
      unfold fiberMass
      rw [lintegral_indicator_const hS,Measure.restrict_apply hS,
        Measure.count_apply (hS.inter (isClosed_singleton.preimage hp).measurableSet)]
    rw [H]
    exact (measurable_encard hp hl hS).const_mul c
  · intro g h _ hg _ mg mh
    have H : fiberMass p (g+h)=fun y=>fiberMass p g y+fiberMass p h y := by
      funext y; exact lintegral_add_left hg h
    rw [H]; exact mg.add mh
  · intro g hg hmono mg
    have H : fiberMass p (fun x=>⨆ n,g n x)=fun y=>⨆ n,fiberMass p (g n) y := by
      funext y; exact lintegral_iSup hg hmono
    rw [H]; exact Measurable.iSup mg

theorem local_integral_fiber (hp : Continuous p) (hl : locallyInjective p) (ν : Measure B)
    {f : A→ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ b,fiberMass p f b ∂ν = ∫⁻ a,f a ∂localArea hp hl ν := by
  refine Measurable.ennreal_induction (motive:=fun f=>
    ∫⁻ b,fiberMass p f b ∂ν = ∫⁻ a,f a ∂localArea hp hl ν) ?_ ?_ ?_ hf
  · intro c S hS
    have H : fiberMass p (S.indicator fun _=>c)=fun y=>c*((S∩p ⁻¹' {y}).encard:ℝ≥0∞) := by
      funext y
      unfold fiberMass
      rw [lintegral_indicator_const hS,Measure.restrict_apply hS,
        Measure.count_apply (hS.inter (isClosed_singleton.preimage hp).measurableSet)]
    rw [H,lintegral_const_mul _ (measurable_encard hp hl hS),lintegral_indicator_const hS,localArea_apply hp hl ν hS]
  · intro g h _ hg hh mg mh
    have H : fiberMass p (g+h)=fun y=>fiberMass p g y+fiberMass p h y := by
      funext y; exact lintegral_add_left hg h
    rw [H,lintegral_add_left (local_fiber_measurable hp hl hg),mg,mh]
    exact (lintegral_add_left hg h).symm
  · intro g hg hmono mg
    have H : fiberMass p (fun x=>⨆ n,g n x)=fun y=>⨆ n,fiberMass p (g n) y := by
      funext y; exact lintegral_iSup hg hmono
    have hm : Monotone (fun n=>fiberMass p (g n)) := by
      intro n m hnm y; exact lintegral_mono (hmono hnm)
    rw [H,lintegral_iSup (fun n=>local_fiber_measurable hp hl (hg n)) hm,
      lintegral_iSup hg hmono]
    congr 1; funext n; exact mg n

theorem local_le_squarePush (ρ : A→ℝ≥0∞) (a : A) :
    ρ a≤squarePush p ρ (p a) := by
  have h : (ρ a)^2≤fiberMass p (fun a=>(ρ a)^2) (p a) := by
    unfold fiberMass
    calc
      _ = ∫⁻ x in {a},(ρ x)^2 ∂Measure.count := by rw [lintegral_singleton]; simp
      _ ≤ _ := lintegral_mono_set (by intro x hx; simpa [mem_singleton_iff.1 hx])
  have h' := ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ)≤1/2)
  rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul] at h'
  norm_num at h'
  exact h'

def project (hp : Continuous p) (β : MeasuredPath A) : MeasuredPath B :=
  ⟨⟨p ∘ β.curve,hp.comp β.curve.continuous⟩,β.lengthMeasure⟩

/-- W3 for arbitrarily many sheets of a genuine local immersion,
including an inclusion immersion with incomplete lifts. -/
theorem immersion_overflow_width (hp : Continuous p) (hl : locallyInjective p) (ν : Measure B)
    (Γ : Set (MeasuredPath B)) (Γ' : Set (MeasuredPath A))
    (hsub : ∀ γ∈Γ,∃ β∈Γ',Subpath γ (project hp β)) :
    pathModulus ν Γ≤pathModulus (localArea hp hl ν) Γ' := by
  unfold pathModulus at ⊢
  refine le_iInf fun ρ=>?_
  let f := squarePush p ρ.1
  have hf : Measurable f := ENNReal.continuous_rpow_const.measurable.comp
    (local_fiber_measurable hp hl (ρ.2.1.pow_const 2))
  have ha : admissible Γ f := by
    refine ⟨hf,?_⟩
    intro γ hγ
    obtain ⟨β,hβ,hβγ⟩ := hsub γ hγ
    calc
      1≤pathLength β ρ.1 := ρ.2.2 β hβ
      _≤pathLength (project hp β) f := by
        unfold pathLength project f
        exact lintegral_mono (fun t=>local_le_squarePush ρ.1 (β.curve t))
      _≤pathLength γ f := subpath_length_le hβγ hf
  change pathModulus ν Γ≤_
  have harea : (∫⁻ b,(f b)^2 ∂ν) = ∫⁻ a,(ρ.1 a)^2 ∂localArea hp hl ν := by
    simp only [f,squarePush_sq]
    exact local_integral_fiber hp hl ν (ρ.2.1.pow_const 2)
  rw [←harea]
  exact pathModulus_le_area ν ha

theorem map_localArea_le (hp : Continuous p) (hl : locallyInjective p) (ν : Measure B)
    (L : ℕ) (hL : ∀ b,(p ⁻¹' {b}).encard≤L) :
    Measure.map p (localArea hp hl ν)≤(L:ℝ≥0∞) • ν := by
  refine Measure.le_iff.2 fun S hS=>?_
  rw [Measure.map_apply hp.measurable hS,localArea_apply hp hl ν (hS.preimage hp.measurable),smul_apply]
  have hcmp (y : B) : ((p ⁻¹' S ∩ p ⁻¹' {y}).encard:ℝ≥0∞)≤S.indicator (fun _=>(L:ℝ≥0∞)) y := by
    by_cases hy : y∈S
    · rw [indicator_of_mem hy]
      exact_mod_cast (Set.encard_mono inter_subset_right).trans (hL y)
    · rw [indicator_of_notMem hy]
      have H : p ⁻¹' S ∩ p ⁻¹' {y}=(∅ : Set A) := by
        rw [←preimage_inter,disjoint_singleton_right.mpr hy |>.inter_eq,preimage_empty]
      simp [H]
  exact (lintegral_mono hcmp).trans_eq (by simpa only [smul_eq_mul] using (lintegral_indicator_const (μ:=ν) hS (L:ℝ≥0∞)))

theorem immersion_projection_width (hp : Continuous p) (hl : locallyInjective p) (ν : Measure B)
    (L : ℕ) (hL0 : 0<L) (hL : ∀ b,(p ⁻¹' {b}).encard≤L)
    (Γ' : Set (MeasuredPath A)) :
    pathModulus (localArea hp hl ν) Γ'≤
      (L:ℝ≥0∞)*pathModulus ν (project hp '' Γ') := by
  let Γ := project hp '' Γ'
  have hLt : (L:ℝ≥0∞)≠∞ := by simp
  by_cases H : Nonempty {f : B→ℝ≥0∞ // admissible Γ f}
  · let := H
    change pathModulus (localArea hp hl ν) Γ'≤(L:ℝ≥0∞)*pathModulus ν Γ
    unfold pathModulus
    rw [ENNReal.mul_iInf (fun h=>False.elim (hLt h))]
    refine le_iInf fun ρ=>?_
    have ha : admissible Γ' (ρ.1 ∘ p) := by
      refine ⟨ρ.2.1.comp hp.measurable,?_⟩
      intro β hβ; exact ρ.2.2 (project hp β) ⟨β,hβ,rfl⟩
    refine (pathModulus_le_area _ ha).trans ?_
    simp only [Function.comp_apply]
    rw [←lintegral_map (ρ.2.1.pow_const 2) hp.measurable]
    change _≤(L:ℝ≥0∞) • (∫⁻ x,(ρ.1 x)^2 ∂ν)
    rw [←lintegral_smul_measure]
    exact lintegral_mono' (map_localArea_le hp hl ν L hL) le_rfl
  · have hi : IsEmpty {f : B→ℝ≥0∞ // admissible Γ f} := not_nonempty_iff.mp H
    have he : pathModulus ν Γ=∞ := by simp [pathModulus]
    change pathModulus (localArea hp hl ν) Γ'≤(L:ℝ≥0∞)*pathModulus ν Γ
    rw [he,ENNReal.mul_top (by exact_mod_cast hL0.ne')]
    exact le_top

end GeneralMultibrot.LocalPathWidthTransfer
