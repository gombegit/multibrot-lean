/-
Private general-degree Multibrot extremal metric transfer.
The actual covering measure is constructed in GaloisMeasure (Kurik §12
licensed adaptation); here the sheet-summed metric and its area identity
are derived directly via measurable induction. This is the metric
transfer input to Kahn–Lyubich covering and quasi-additivity laws, not
the quasi-additivity theorem itself.
-/
module
public import GeneralMultibrot.GaloisMeasure

@[expose] public section

open Set Filter Topology Function MeasureTheory
open scoped ENNReal Classical

noncomputable section
namespace GeneralMultibrot.GaloisModulus
open GeneralMultibrot.GaloisMeasure

variable {A B : Type*} [TopologicalSpace A] [PolishSpace A]
  [MeasurableSpace A] [BorelSpace A] [TopologicalSpace B] [T2Space B]
  [MeasurableSpace B] [BorelSpace B] {p : A → B}

/-- Actual fiberwise sum of a metric density, expressed as an integral
against counting measure; this extends to unbounded measurable densities. -/
def fiberMass (p : A → B) (f : A → ℝ≥0∞) (b : B) : ℝ≥0∞ :=
  ∫⁻ x in p ⁻¹' {b}, f x ∂Measure.count

/-- Sheet-summed metrics are measurable on the base. -/
theorem measurable_fiberMass (hp : IsCoveringMap p) {f : A → ℝ≥0∞}
    (hf : Measurable f) : Measurable (fiberMass p f) := by
  have hl : ∀ x, ∃ V ∈ 𝓝 x, InjOn p V := fun x => by
    obtain ⟨U,hU,hx,hi⟩ := hp.isLocalHomeomorph.isLocallyInjective x
    exact ⟨U,hU.mem_nhds hx,hi⟩
  refine Measurable.ennreal_induction (motive := fun f => Measurable (fiberMass p f)) ?_ ?_ ?_ hf
  · intro c S hS
    have H : fiberMass p (S.indicator fun _ => c) =
      fun y => c * ((S ∩ p ⁻¹' {y}).encard : ℝ≥0∞) := by
      funext y
      unfold fiberMass
      rw [lintegral_indicator_const hS,Measure.restrict_apply hS,
        Measure.count_apply (hS.inter (isClosed_singleton.preimage hp.continuous).measurableSet)]
    rw [H]
    exact (measurable_encard hp.continuous hl hS).const_mul c
  · intro g h _ hg _ mg mh
    have H : fiberMass p (g + h) = fun y => fiberMass p g y + fiberMass p h y := by
      funext y
      exact lintegral_add_left hg h
    rw [H]
    exact mg.add mh
  · intro g hg hmono mg
    have H : fiberMass p (fun x => ⨆ n, g n x) = fun y => ⨆ n, fiberMass p (g n) y := by
      funext y
      exact lintegral_iSup hg hmono
    rw [H]
    exact Measurable.iSup mg

/-- Tonelli along the actual sheets of the covering: arbitrary measurable
metric density (not just a pulled-back metric from the base). -/
theorem integral_fiberMass (hp : IsCoveringMap p) (ν : Measure B)
    {f : A → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, fiberMass p f y ∂ν = ∫⁻ x, f x ∂coverArea hp ν := by
  refine Measurable.ennreal_induction (motive := fun f =>
    ∫⁻ y, fiberMass p f y ∂ν = ∫⁻ x, f x ∂coverArea hp ν) ?_ ?_ ?_ hf
  · intro c S hS
    have hl : ∀ x, ∃ V ∈ 𝓝 x, InjOn p V := fun x => by
      obtain ⟨U,hU,hx,hi⟩ := hp.isLocalHomeomorph.isLocallyInjective x
      exact ⟨U,hU.mem_nhds hx,hi⟩
    have H : fiberMass p (S.indicator fun _ => c) =
      fun y => c * ((S ∩ p ⁻¹' {y}).encard : ℝ≥0∞) := by
      funext y
      unfold fiberMass
      rw [lintegral_indicator_const hS,Measure.restrict_apply hS,
        Measure.count_apply (hS.inter (isClosed_singleton.preimage hp.continuous).measurableSet)]
    rw [H,lintegral_const_mul _ (measurable_encard hp.continuous hl hS),
      lintegral_indicator_const hS,coverArea_apply hp ν hS]
  · intro g h _ hg hh mg mh
    have H : fiberMass p (g + h) = fun y => fiberMass p g y + fiberMass p h y := by
      funext y
      exact lintegral_add_left hg h
    rw [H,lintegral_add_left (measurable_fiberMass hp hg),mg,mh]
    exact (lintegral_add_left hg h).symm
  · intro g hg hmono mg
    have H : fiberMass p (fun x => ⨆ n, g n x) = fun y => ⨆ n, fiberMass p (g n) y := by
      funext y
      exact lintegral_iSup hg hmono
    have hm : Monotone (fun n => fiberMass p (g n)) := by
      intro n m hnm y
      exact lintegral_mono (hmono hnm)
    rw [H,lintegral_iSup (fun n => measurable_fiberMass hp (hg n)) hm,
      lintegral_iSup hg hmono]
    congr 1
    funext n
    exact mg n

omit [PolishSpace A] [MeasurableSpace B] [BorelSpace B] in
/-- Counting the actual fiber in the base-density sum agrees with counting
the corresponding subset of the source. -/
theorem map_fiber_count (hp : IsCoveringMap p) (y : B) :
    Measure.map (Subtype.val : p ⁻¹' {y} → A) Measure.count =
      Measure.count.restrict (p ⁻¹' {y}) := by
  ext S hS
  have hy : MeasurableSet (p ⁻¹' {y}) := (isClosed_singleton.preimage hp.continuous).measurableSet
  have hm : Measurable (Subtype.val : p ⁻¹' {y} → A) := measurable_subtype_coe
  rw [Measure.map_apply hm hS,Measure.restrict_apply hS,Measure.count_apply (hS.preimage hm),
    Measure.count_apply (hS.inter hy)]
  congr 1
  apply Set.encard_congr
  exact {
    toFun := fun z => ⟨(z.1 : A),z.2,z.1.2⟩
    invFun := fun z => ⟨⟨(z : A),z.2.2⟩,z.2.1⟩
    left_inv := fun z => Subtype.ext (Subtype.ext rfl)
    right_inv := fun z => Subtype.ext rfl
  }

omit [MeasurableSpace B] [BorelSpace B] in
/-- Fiber integration is the actual sum over sheets. -/
theorem fiberMass_eq_tsum (hp : IsCoveringMap p) (f : A → ℝ≥0∞) (y : B) :
    fiberMass p f y = ∑' x : p ⁻¹' {y}, f (x : A) := by
  unfold fiberMass
  have hm : MeasurableEmbedding (Subtype.val : p ⁻¹' {y} → A) :=
    MeasurableEmbedding.subtype_coe (isClosed_singleton.preimage hp.continuous).measurableSet
  rw [← map_fiber_count hp y, hm.lintegral_map, lintegral_count]

omit [MeasurableSpace B] [BorelSpace B] in
/-- The exact fiberwise finite sum form, available for every actual finite
degree regular cover or island. -/
theorem fiberMass_eq_sum (hp : IsCoveringMap p) (f : A → ℝ≥0∞) (y : B)
    [Fintype (p ⁻¹' {y})] : fiberMass p f y = ∑ x : p ⁻¹' {y}, f (x : A) := by
  rw [fiberMass_eq_tsum hp,tsum_fintype]

/-- Cauchy–Schwarz for nonnegative extended densities, including a density
taking the value infinity on a sheet. -/
theorem finite_sheet_cauchy {I : Type*} [Fintype I] [Nonempty I]
    (f : I → ℝ≥0∞) :
    (∑ i, f i)^2 ≤ (Fintype.card I : ℝ≥0∞) * ∑ i, (f i)^2 := by
  by_cases ht : ∃ i, f i = ∞
  · obtain ⟨i,hi⟩ := ht
    have H : (∑ i, (f i)^2) = ∞ :=
      ENNReal.sum_eq_top.mpr ⟨i,Finset.mem_univ _, by simp [hi]⟩
    rw [H,ENNReal.mul_top (by exact_mod_cast Fintype.card_ne_zero)]
    exact le_top
  · push Not at ht
    have hl : (∑ i, f i)^2 ≠ ∞ :=
      ENNReal.pow_ne_top (ENNReal.sum_ne_top.mpr (fun i _ => ht i))
    have hr : (Fintype.card I : ℝ≥0∞) * ∑ i, (f i)^2 ≠ ∞ :=
      ENNReal.mul_ne_top (by simp) (ENNReal.sum_ne_top.mpr (fun i _ => ENNReal.pow_ne_top (ht i)))
    apply (ENNReal.toReal_le_toReal hl hr).mp
    simp only [ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun i _ => ht i), ENNReal.toReal_sum (fun i _ => ENNReal.pow_ne_top (ht i))]
    simpa [mul_comm] using (Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ
      (fun i : I => (f i).toReal) (fun _ => 1))

/-- The actual pulled-down mean density, with constant normalization by
the true global cover degree. -/
def averageDensity (p : A → B) (L : ℕ) (f : A → ℝ≥0∞) : B → ℝ≥0∞ :=
  fun b => (L : ℝ≥0∞)⁻¹ * fiberMass p f b

theorem averageDensity_measurable (hp : IsCoveringMap p) (L : ℕ)
    {f : A → ℝ≥0∞} (hf : Measurable f) :
    Measurable (averageDensity p L f) :=
  (measurable_fiberMass hp hf).const_mul _

/-- For a genuine finite covering, the energy of the sheet average is at
most 1/L times the original energy. The multiplicity in Cauchy–Schwarz is
the actual cardinality of each fiber, transported along a base path. -/
theorem averageDensity_area [PathConnectedSpace B] (hp : IsCoveringMap p)
    (ν : Measure B) (b₀ : B) [Finite (p ⁻¹' {b₀})]
    (a₀ : p ⁻¹' {b₀}) {f : A → ℝ≥0∞} (hf : Measurable f) :
    let L := Nat.card (p ⁻¹' {b₀})
    ∫⁻ y, (averageDensity p L f y)^2 ∂ν ≤
      (L : ℝ≥0∞)⁻¹ * ∫⁻ x, (f x)^2 ∂coverArea hp ν := by
  classical
  let L := Nat.card (p ⁻¹' {b₀})
  have : Nonempty (p ⁻¹' {b₀}) := ⟨a₀⟩
  have hL0 : (L : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := p ⁻¹' {b₀})).ne'
  have hLtop : (L : ℝ≥0∞) ≠ ∞ := by simp
  change ∫⁻ y, (averageDensity p L f y)^2 ∂ν ≤ _
  rw [← integral_fiberMass hp ν (hf.pow_const 2),
    ← lintegral_const_mul _ (measurable_fiberMass hp (hf.pow_const 2))]
  apply lintegral_mono
  intro y
  let e := GeneralMultibrot.ActualMonodromyQA.fiberTransport hp ⟦PathConnectedSpace.somePath b₀ y⟧
  have : Finite (p ⁻¹' {y}) := Finite.of_equiv _ e
  let : Fintype (p ⁻¹' {y}) := Fintype.ofFinite _
  have : Nonempty (p ⁻¹' {y}) := ⟨e a₀⟩
  have hcard : Fintype.card (p ⁻¹' {y}) = L := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr e]
  have hs := finite_sheet_cauchy (fun i : p ⁻¹' {y} => f i)
  rw [hcard] at hs
  change ((L : ℝ≥0∞)⁻¹ * fiberMass p f y)^2 ≤ (L : ℝ≥0∞)⁻¹ * fiberMass p (fun x => (f x)^2) y
  rw [fiberMass_eq_sum hp f y, fiberMass_eq_sum hp (fun x => (f x)^2) y]
  rw [mul_pow]
  calc
    (L : ℝ≥0∞)⁻¹ ^ 2 * (∑ i : p ⁻¹' {y}, f i)^2 ≤
        (L : ℝ≥0∞)⁻¹ ^ 2 * ((L : ℝ≥0∞) * ∑ i : p ⁻¹' {y}, (f i)^2) := by
      gcongr
    _ = (L : ℝ≥0∞)⁻¹ * ∑ i : p ⁻¹' {y}, (f i)^2 := by
      rw [pow_two]
      calc
        _ = (L : ℝ≥0∞)⁻¹ * (((L : ℝ≥0∞)⁻¹ * (L : ℝ≥0∞)) *
          ∑ i : p ⁻¹' {y}, (f i)^2) := by ac_rfl
        _ = _ := by rw [ENNReal.inv_mul_cancel hL0 hLtop,one_mul]

/-! ## Actual lifted paths and sheet averaging

A base path carries its arclength measure in the base coordinate. The
pullback chart uses that same measure on the lifted path parameter. The
formal transfer below works for any such measure, thus also for actual
arclength measures of rectifiable base paths. It does not manufacture a
geometric family of crosscuts or rectangles. -/

open unitInterval

/-- Paths with their given base-coordinate length measure. -/
structure MeasuredPath (X : Type*) [TopologicalSpace X] where
  curve : C(unitInterval,X)
  lengthMeasure : Measure unitInterval

def pathLength {X : Type*} [TopologicalSpace X] (γ : MeasuredPath X)
    (ρ : X → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ t, ρ (γ.curve t) ∂γ.lengthMeasure

/-- The actual lift through the given covering, with the base-coordinate
measure kept unchanged. -/
def measuredLift (hp : IsCoveringMap p) (γ : MeasuredPath B)
    (a : p ⁻¹' {γ.curve 0}) : MeasuredPath A :=
  ⟨hp.liftPath γ.curve a a.2.symm,γ.lengthMeasure⟩

omit [PolishSpace A] [MeasurableSpace A] [BorelSpace A] [T2Space B] [MeasurableSpace B] [BorelSpace B] in
lemma measuredLift_lifts (hp : IsCoveringMap p) (γ : MeasuredPath B)
    (a : p ⁻¹' {γ.curve 0}) (t : unitInterval) :
    p ((measuredLift hp γ a).curve t) = γ.curve t :=
  congrFun (hp.liftPath_lifts γ.curve a a.2.symm) t

omit [PolishSpace A] [MeasurableSpace A] [BorelSpace A] [T2Space B] [MeasurableSpace B] [BorelSpace B] in
lemma measuredLift_zero (hp : IsCoveringMap p) (γ : MeasuredPath B)
    (a : p ⁻¹' {γ.curve 0}) : (measuredLift hp γ a).curve 0 = a :=
  hp.liftPath_zero γ.curve a a.2.symm

/-- Evaluation at each point of an actual path bijects the original fiber
with the current fiber. We derive injectivity by uniqueness of actual
lifts and then surjectivity from equality of the physically transported
finite fiber cardinalities. -/
def liftEvaluation (hp : IsCoveringMap p) (γ : MeasuredPath B) (t : unitInterval)
    (a : p ⁻¹' {γ.curve 0}) : p ⁻¹' {γ.curve t} :=
  ⟨(measuredLift hp γ a).curve t, measuredLift_lifts hp γ a t⟩

omit [PolishSpace A] [MeasurableSpace A] [BorelSpace A] [T2Space B] [MeasurableSpace B] [BorelSpace B] in
theorem liftEvaluation_injective (hp : IsCoveringMap p) (γ : MeasuredPath B)
    (t : unitInterval) : Function.Injective (liftEvaluation hp γ t) := by
  intro a b h
  have h' : (measuredLift hp γ a).curve t = (measuredLift hp γ b).curve t :=
    congrArg Subtype.val h
  have hh := hp.eq_of_comp_eq
    (measuredLift hp γ a).curve.continuous (measuredLift hp γ b).curve.continuous
    (funext fun u => (measuredLift_lifts hp γ a u).trans (measuredLift_lifts hp γ b u).symm)
    t h'
  exact Subtype.ext (by simpa only [measuredLift_zero] using congrFun hh 0)

/-- The actual family of all physical lifts of every base path. -/
def liftedFamily (hp : IsCoveringMap p) (Γ : Set (MeasuredPath B)) : Set (MeasuredPath A) :=
  {γ | ∃ β ∈ Γ, ∃ a : p ⁻¹' {β.curve 0}, γ = measuredLift hp β a}

def admissible {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (Γ : Set (MeasuredPath X)) (ρ : X → ℝ≥0∞) : Prop :=
  Measurable ρ ∧ ∀ γ ∈ Γ, 1 ≤ pathLength γ ρ

omit [PolishSpace A] [T2Space B] in
/-- Pullback preserves path admissibility for every actual lift. -/
theorem admissible_pullback (hp : IsCoveringMap p) {Γ : Set (MeasuredPath B)}
    {ρ : B → ℝ≥0∞} (hρ : admissible Γ ρ) :
    admissible (liftedFamily hp Γ) (ρ ∘ p) := by
  refine ⟨hρ.1.comp hp.continuous.measurable,?_⟩
  rintro γ ⟨β,hβ,a,rfl⟩
  have hEq : pathLength (measuredLift hp β a) (ρ ∘ p) = pathLength β ρ := by
    unfold pathLength
    apply lintegral_congr
    intro t
    exact congrArg ρ (measuredLift_lifts hp β a t)
  exact hEq ▸ hρ.2 β hβ

/-- The actual sheet-average density is admissible downstairs as soon as
the density upstairs is admissible on all actual path lifts. Neither
pathwise deck choices nor path-family lifting are assumed. -/
theorem admissible_average [PathConnectedSpace B] (hp : IsCoveringMap p)
    {Γ : Set (MeasuredPath B)} {f : A → ℝ≥0∞}
    (hf : admissible (liftedFamily hp Γ) f) (b₀ : B)
    [Finite (p ⁻¹' {b₀})] (a₀ : p ⁻¹' {b₀}) :
    admissible Γ (averageDensity p (Nat.card (p ⁻¹' {b₀})) f) := by
  classical
  let L := Nat.card (p ⁻¹' {b₀})
  refine ⟨averageDensity_measurable hp L hf.1, ?_⟩
  intro γ hγ
  let e (t : unitInterval) := GeneralMultibrot.ActualMonodromyQA.fiberTransport hp
    ⟦PathConnectedSpace.somePath b₀ (γ.curve t)⟧
  let : ∀ t : unitInterval, Finite (p ⁻¹' {γ.curve t}) := fun t => Finite.of_equiv _ (e t)
  let : ∀ t : unitInterval, Fintype (p ⁻¹' {γ.curve t}) := fun t => Fintype.ofFinite _
  have hcard (t : unitInterval) : Fintype.card (p ⁻¹' {γ.curve t}) = L := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (e t)]
  have hBij (t : unitInterval) : Function.Bijective (liftEvaluation hp γ t) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨liftEvaluation_injective hp γ t,(hcard 0).trans (hcard t).symm⟩
  have hpull (t : unitInterval) :
      fiberMass p f (γ.curve t) = ∑ a : p ⁻¹' {γ.curve 0}, f ((measuredLift hp γ a).curve t) := by
    rw [fiberMass_eq_sum hp f]
    exact (Equiv.sum_comp (Equiv.ofBijective _ (hBij t)) _).symm
  have hH : (fun t : unitInterval => averageDensity p L f (γ.curve t)) =
      fun t => (L : ℝ≥0∞)⁻¹ * ∑ a : p ⁻¹' {γ.curve 0}, f ((measuredLift hp γ a).curve t) :=
    funext fun t => congrArg ((L : ℝ≥0∞)⁻¹ * ·) (hpull t)
  have hmeas (a : p ⁻¹' {γ.curve 0}) :
      Measurable (fun t => f ((measuredLift hp γ a).curve t)) :=
    hf.1.comp (measuredLift hp γ a).curve.continuous.measurable
  have hl0 : (L : ℝ≥0∞) ≠ 0 := by
    have : Nonempty (p ⁻¹' {b₀}) := ⟨a₀⟩
    exact_mod_cast (Nat.card_pos (α := p ⁻¹' {b₀})).ne'
  have hlTop : (L : ℝ≥0∞) ≠ ∞ := by simp
  change 1 ≤ pathLength γ (averageDensity p L f)
  unfold pathLength
  rw [hH,lintegral_const_mul _ (Finset.measurable_sum _ fun a _ => hmeas a),
    lintegral_finsetSum _ (fun a _ => hmeas a)]
  calc
    1 = (L : ℝ≥0∞)⁻¹ * ∑ a : p ⁻¹' {γ.curve 0}, (1 : ℝ≥0∞) := by
      simp [hcard 0, ENNReal.inv_mul_cancel hl0 hlTop]
    _ ≤ _ := by
      gcongr with a
      exact hf.2 (measuredLift hp γ a) ⟨γ,hγ,a,rfl⟩

/-- 2-modulus (extremal width) of a measured path family: infimum of
L²-areas of all measurable admissible metrics. An empty collection of
admissible metrics has infimum infinity. -/
def pathModulus {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (ν : Measure X) (Γ : Set (MeasuredPath X)) : ℝ≥0∞ :=
  ⨅ ρ : {f : X → ℝ≥0∞ // admissible Γ f}, ∫⁻ x, (ρ.1 x)^2 ∂ν

theorem pathModulus_le_area {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (ν : Measure X) {Γ : Set (MeasuredPath X)} {ρ : X → ℝ≥0∞}
    (hρ : admissible Γ ρ) : pathModulus ν Γ ≤ ∫⁻ x, (ρ x)^2 ∂ν := by
  unfold pathModulus
  exact iInf_le _ (⟨ρ,hρ⟩ : {f : X → ℝ≥0∞ // admissible Γ f})

/-- Exact extremal-width law (the unramified multiplicative cover law):
the family of all actual path lifts has L times the base path modulus.
Both metric transformations and true covering multiplicity are proved.
This is for the pullback base-coordinate arclength model; no assertion
that a particular family in Multibrot geometry is this full lifted
family is made by this theorem. -/
theorem liftedFamily_modulus_eq_degree [PathConnectedSpace B] (hp : IsCoveringMap p)
    (ν : Measure B) (Γ : Set (MeasuredPath B)) (b₀ : B)
    [Finite (p ⁻¹' {b₀})] (a₀ : p ⁻¹' {b₀}) :
    pathModulus (coverArea hp ν) (liftedFamily hp Γ) =
      (Nat.card (p ⁻¹' {b₀}) : ℝ≥0∞) * pathModulus ν Γ := by
  classical
  let L := Nat.card (p ⁻¹' {b₀})
  have hL0 : (L : ℝ≥0∞) ≠ 0 := by
    have : Nonempty (p ⁻¹' {b₀}) := ⟨a₀⟩
    exact_mod_cast (Nat.card_pos (α := p ⁻¹' {b₀})).ne'
  have hLtop : (L : ℝ≥0∞) ≠ ∞ := by simp
  apply le_antisymm
  · by_cases H : Nonempty {f : B → ℝ≥0∞ // admissible Γ f}
    · let := H
      unfold pathModulus
      rw [ENNReal.mul_iInf (fun h => False.elim (hLtop h))]
      refine le_iInf fun ρ => ?_
      calc
        _ ≤ ∫⁻ x, (ρ.1 (p x))^2 ∂coverArea hp ν :=
          pathModulus_le_area _ (admissible_pullback hp ρ.2)
        _ = _ := pulled_density_area hp ν b₀ ρ.2.1
    · have : IsEmpty {f : B → ℝ≥0∞ // admissible Γ f} := not_nonempty_iff.mp H
      have hm : pathModulus ν Γ = ∞ := by simp [pathModulus]
      rw [hm,ENNReal.mul_top hL0]
      exact le_top
  · unfold pathModulus at ⊢
    refine le_iInf fun ρ => ?_
    have h := pathModulus_le_area ν (admissible_average hp ρ.2 b₀ a₀)
    have h' := averageDensity_area hp ν b₀ a₀ ρ.2.1
    have h'' := mul_le_mul' (show (L : ℝ≥0∞) ≤ L from le_rfl) (h.trans h')
    change (L : ℝ≥0∞) * pathModulus ν Γ ≤ _ at h''
    rw [← mul_assoc, ENNReal.mul_inv_cancel hL0 hLtop, one_mul] at h''
    exact h''

end GeneralMultibrot.GaloisModulus
