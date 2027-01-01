/-
Private general-degree Multibrot geometric modulus calculus.
Source context: Kahn–Lyubich, Annals 169 (2009), Appendix §4.2
(overflow and series laws). The notion of measured paths is the actual
base-coordinate arclength model of GaloisModulus. Subpaths are continuous
reparametrizations with dominated transported length measure, not an
uninterpreted overflow predicate.
-/
module
public import GeneralMultibrot.GaloisModulus

@[expose] public section

open Set Filter Topology Function MeasureTheory
open scoped ENNReal Classical BigOperators

noncomputable section
namespace GeneralMultibrot.PathModulusSeries
open GeneralMultibrot.GaloisModulus

open unitInterval

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A physical measured subpath, with actual reparametrization of its
underlying continuous path and domination of its transported arclength. -/
structure Subpath (γ β : MeasuredPath X) : Prop where
  reparam : ∃ τ : C(unitInterval, unitInterval),
    β.curve = γ.curve.comp τ ∧
      Measure.map τ β.lengthMeasure ≤ γ.lengthMeasure

/-- Overflow is valid for every measurable nonnegative metric density. -/
theorem subpath_length_le {γ β : MeasuredPath X} (h : Subpath γ β)
    {ρ : X → ℝ≥0∞} (hρ : Measurable ρ) :
    pathLength β ρ ≤ pathLength γ ρ := by
  obtain ⟨τ,hτ,hm⟩ := h.reparam
  unfold pathLength
  rw [hτ]
  change ∫⁻ t, (ρ ∘ γ.curve) (τ t) ∂β.lengthMeasure ≤ _
  rw [← lintegral_map (hρ.comp γ.curve.continuous.measurable) τ.continuous.measurable]
  exact lintegral_mono' hm le_rfl

/-- All curves in a physical family are contained in the marked region. -/
def inside (Γ : Set (MeasuredPath X)) (U : Set X) : Prop :=
  ∀ γ ∈ Γ, ∀ t, γ.curve t ∈ U

omit [BorelSpace X] in
/-- Truncating a metric to the actual marked region does not remove
admissibility for a family wholly contained in that region. -/
theorem admissible_indicator {Γ : Set (MeasuredPath X)} {U : Set X}
    (hU : MeasurableSet U) (hΓ : inside Γ U) {ρ : X → ℝ≥0∞}
    (hρ : admissible Γ ρ) : admissible Γ (U.indicator ρ) := by
  refine ⟨hρ.1.indicator hU,?_⟩
  intro γ hγ
  have he : pathLength γ (U.indicator ρ) = pathLength γ ρ := by
    unfold pathLength
    apply lintegral_congr
    intro t
    exact indicator_of_mem (hΓ γ hγ t) _
  rw [he]
  exact hρ.2 γ hγ

omit [TopologicalSpace X] [BorelSpace X] in
/-- The supported metric's area is no greater than its original area. -/
theorem indicator_area_le (ν : Measure X) (U : Set X) (ρ : X → ℝ≥0∞) :
    ∫⁻ x, (U.indicator ρ x)^2 ∂ν ≤ ∫⁻ x, (ρ x)^2 ∂ν := by
  apply lintegral_mono
  intro x
  by_cases h : x ∈ U <;> simp [h]

omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Disjoint marked regions guarantee exact addition of the squared
densities, including any infinite density values on one region. -/
theorem disjoint_density_square
    {J : Type*} (S : Finset J) (U : J → Set X)
    (hdis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (U i) (U j))
    (ρ : J → X → ℝ≥0∞) (w : J → ℝ≥0∞) (x : X) :
    (∑ i ∈ S, w i * (U i).indicator (ρ i) x)^2 =
      ∑ i ∈ S, (w i)^2 * ((U i).indicator (ρ i) x)^2 := by
  classical
  by_cases H : ∃ i ∈ S, x ∈ U i
  · obtain ⟨i,hi,hu⟩ := H
    have hz : ∀ j ∈ S, j ≠ i → (U j).indicator (ρ j) x = 0 :=
      fun j hj hji => indicator_of_notMem (fun h => (Set.disjoint_left.mp (hdis j hj i hi hji)) h hu) _
    rw [Finset.sum_eq_single i (fun j hj hji => by rw [hz j hj hji,mul_zero]) (fun h => False.elim (h hi)),
      Finset.sum_eq_single i (fun j hj hji => by rw [hz j hj hji,zero_pow (by norm_num),mul_zero]) (fun h => False.elim (h hi)),
      mul_pow]
  · have hz : ∀ i ∈ S, (U i).indicator (ρ i) x = 0 := fun i hi =>
      indicator_of_notMem (fun h => H ⟨i,hi,h⟩) _
    have h1 : ∑ i ∈ S, w i * (U i).indicator (ρ i) x = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hz i hi,mul_zero]
    have h2 : ∑ i ∈ S, (w i)^2 * ((U i).indicator (ρ i) x)^2 = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hz i hi,zero_pow (by norm_num),mul_zero]
    simp [h1,h2]

/-- Genuine series metric construction on disjoint actual regions. Every
crossing of the large family contains a subpath from each small family.
The metric is supported in those regions; both its path admissibility and
the weighted energy bound are conclusions. -/
theorem series_metric {J : Type*} (S : Finset J) (ν : Measure X)
    (Γ : Set (MeasuredPath X)) (Γs : J → Set (MeasuredPath X))
    (U : J → Set X) (hU : ∀ i ∈ S, MeasurableSet (U i))
    (hdis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (U i) (U j))
    (hinside : ∀ i ∈ S, inside (Γs i) (U i))
    (hover : ∀ γ ∈ Γ, ∀ i ∈ S, ∃ β ∈ Γs i, Subpath γ β)
    (ρ : J → X → ℝ≥0∞) (hρ : ∀ i ∈ S, admissible (Γs i) (ρ i))
    (w : J → ℝ≥0∞) (hw : ∑ i ∈ S, w i = 1) :
    pathModulus ν Γ ≤
      ∑ i ∈ S, (w i)^2 * ∫⁻ x, (ρ i x)^2 ∂ν := by
  classical
  let ρ' : J → X → ℝ≥0∞ := fun i => (U i).indicator (ρ i)
  have hρ' (i : J) (hi : i ∈ S) : admissible (Γs i) (ρ' i) :=
    admissible_indicator (hU i hi) (hinside i hi) (hρ i hi)
  let F : X → ℝ≥0∞ := fun x => ∑ i ∈ S, w i * ρ' i x
  have hF : Measurable F := Finset.measurable_sum _ fun i hi => (hρ' i hi).1.const_mul _
  have hFa : admissible Γ F := by
    refine ⟨hF,?_⟩
    intro γ hγ
    have hlen (i : J) (hi : i ∈ S) : 1 ≤ pathLength γ (ρ' i) := by
      obtain ⟨β,hβ,hsub⟩ := hover γ hγ i hi
      exact ((hρ' i hi).2 β hβ).trans (subpath_length_le hsub (hρ' i hi).1)
    unfold pathLength
    change 1 ≤ ∫⁻ t, ∑ i ∈ S, w i * ρ' i (γ.curve t) ∂γ.lengthMeasure
    have hM (i : J) (hi : i ∈ S) : Measurable (fun t : unitInterval => ρ' i (γ.curve t)) :=
      (hρ' i hi).1.comp γ.curve.continuous.measurable
    rw [lintegral_finsetSum S (f := fun i t => w i * ρ' i (γ.curve t))
      (fun i hi => (hM i hi).const_mul _)]
    calc
      1 = ∑ i ∈ S, w i := hw.symm
      _ ≤ _ := Finset.sum_le_sum fun i hi => by
        rw [lintegral_const_mul _ (hM i hi)]
        have h := mul_le_mul' (show w i ≤ w i from le_rfl) (hlen i hi)
        simpa only [mul_one,pathLength] using h
  apply (pathModulus_le_area ν hFa).trans
  have heq : (fun x => (F x)^2) = fun x => ∑ i ∈ S, (w i)^2 * (ρ' i x)^2 :=
    funext (disjoint_density_square S U hdis ρ w)
  rw [heq,lintegral_finsetSum _ (fun i hi => ((hρ' i hi).1.pow_const 2).const_mul _)]
  apply Finset.sum_le_sum
  intro i hi
  rw [lintegral_const_mul _ ((hρ' i hi).1.pow_const 2)]
  exact mul_le_mul' le_rfl (indicator_area_le ν (U i) (ρ i))

/-- Exact series law for positive finite extremal widths of the little
path families. All approximating metric choices come from the definition
of actual path modulus, and the limit uses arbitrary positive ε (no
existence of an extremal density is assumed). -/
theorem series_modulus {J : Type*} (S : Finset J) (hS : S.Nonempty) (ν : Measure X)
    (Γ : Set (MeasuredPath X)) (Γs : J → Set (MeasuredPath X))
    (U : J → Set X) (hU : ∀ i ∈ S, MeasurableSet (U i))
    (hdis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (U i) (U j))
    (hinside : ∀ i ∈ S, inside (Γs i) (U i))
    (hover : ∀ γ ∈ Γ, ∀ i ∈ S, ∃ β ∈ Γs i, Subpath γ β)
    (W : J → ℝ) (hW : ∀ i ∈ S, 0 < W i)
    (hwidth : ∀ i ∈ S, pathModulus ν (Γs i) = ENNReal.ofReal (W i)) :
    pathModulus ν Γ ≤ ENNReal.ofReal (∑ i ∈ S, (W i)⁻¹)⁻¹ := by
  classical
  let H := (∑ i ∈ S, (W i)⁻¹)⁻¹
  have hs : 0 < ∑ i ∈ S, (W i)⁻¹ := Finset.sum_pos (fun i hi => inv_pos.mpr (hW i hi)) hS
  have hH : 0 < H := inv_pos.mpr hs
  let w : J → ℝ := fun i => H * (W i)⁻¹
  have hw (i : J) (hi : i ∈ S) : 0 ≤ w i := mul_nonneg hH.le (inv_nonneg.mpr (hW i hi).le)
  have hws : ∑ i ∈ S, w i = 1 := by
    simp only [w,← Finset.mul_sum,H,inv_mul_cancel₀ hs.ne']
  have hwo : ∑ i ∈ S, (w i)^2 * W i = H := by
    have heq (i : J) (hi : i ∈ S) : (w i)^2 * W i = H^2 * (W i)⁻¹ := by
      dsimp [w]
      field_simp [(hW i hi).ne']
    rw [Finset.sum_congr rfl heq,← Finset.mul_sum,pow_two,mul_assoc]
    have he : H * ∑ i ∈ S, (W i)⁻¹ = 1 := inv_mul_cancel₀ hs.ne'
    rw [he,mul_one]
  have hwle (i : J) (hi : i ∈ S) : w i ≤ 1 := by
    rw [← hws]
    exact Finset.single_le_sum (fun j hj => hw j hj) hi
  have hsq : ∑ i ∈ S, (w i)^2 ≤ 1 := by
    rw [← hws]
    exact Finset.sum_le_sum (fun i hi => by
      rw [pow_two]
      simpa using mul_le_mul_of_nonneg_left (hwle i hi) (hw i hi))
  have happrox (ε : ℝ) (hε : 0 < ε) :
      pathModulus ν Γ ≤ ENNReal.ofReal (H+ε) := by
    have hex (i : J) (hi : i ∈ S) : ∃ ρ : X → ℝ≥0∞, admissible (Γs i) ρ ∧
      ∫⁻ x, (ρ x)^2 ∂ν < ENNReal.ofReal (W i+ε) := by
      have hl : pathModulus ν (Γs i) < ENNReal.ofReal (W i+ε) := by
        rw [hwidth i hi,ENNReal.ofReal_lt_ofReal_iff (by linarith [hW i hi])]
        linarith
      unfold pathModulus at hl
      obtain ⟨f,hf⟩ := iInf_lt_iff.mp hl
      exact ⟨f.1,f.2,hf⟩
    let ρ (i : J) : X → ℝ≥0∞ := if hi : i ∈ S then Classical.choose (hex i hi) else 0
    have hρ (i : J) (hi : i ∈ S) : admissible (Γs i) (ρ i) := by
      simpa [ρ,hi] using (Classical.choose_spec (hex i hi)).1
    have harea (i : J) (hi : i ∈ S) : ∫⁻ x, (ρ i x)^2 ∂ν ≤ ENNReal.ofReal (W i+ε) := by
      simpa [ρ,hi] using (Classical.choose_spec (hex i hi)).2.le
    have hw' : ∑ i ∈ S, ENNReal.ofReal (w i) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg hw,hws,ENNReal.ofReal_one]
    have h := series_metric S ν Γ Γs U hU hdis hinside hover ρ hρ (fun i => ENNReal.ofReal (w i)) hw'
    apply h.trans
    calc
      _ ≤ ∑ i ∈ S, (ENNReal.ofReal (w i))^2 * ENNReal.ofReal (W i+ε) :=
        Finset.sum_le_sum (fun i hi => mul_le_mul' le_rfl (harea i hi))
      _ = ENNReal.ofReal (∑ i ∈ S, (w i)^2 * (W i+ε)) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg (sq_nonneg _) (by linarith [hW i hi]))]
        apply Finset.sum_congr rfl
        intro i hi
        rw [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (hw i hi)]
      _ ≤ ENNReal.ofReal (H+ε) := by
        apply ENNReal.ofReal_le_ofReal
        simp only [mul_add,Finset.sum_add_distrib,hwo,← Finset.sum_mul]
        linarith [mul_le_mul_of_nonneg_right hsq hε.le]
  have htop : pathModulus ν Γ ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (happrox 1 zero_lt_one) (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top))
  have hreal : (pathModulus ν Γ).toReal ≤ H := by
    by_contra h
    push Not at h
    let ε := ((pathModulus ν Γ).toReal-H)/2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (happrox ε hε)
    rw [ENNReal.toReal_ofReal (by linarith)] at he
    dsimp [ε] at *
    linarith
  change pathModulus ν Γ ≤ ENNReal.ofReal H
  rw [← ENNReal.ofReal_toReal htop]
  exact ENNReal.ofReal_le_ofReal hreal

omit [BorelSpace X] in
/-- Parallel-law lower bound for disjoint actual small path families within
a larger family. This is the direction used in KL's estimates b1≤X and
b≤Z after disjoint roof matching. -/
theorem parallel_modulus_lower {J : Type*} (S : Finset J) (ν : Measure X)
    (Γ : Set (MeasuredPath X)) (Γs : J → Set (MeasuredPath X))
    (U : J → Set X) (hU : ∀ i ∈ S, MeasurableSet (U i))
    (hdis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (U i) (U j))
    (hinside : ∀ i ∈ S, inside (Γs i) (U i))
    (hsub : ∀ i ∈ S, Γs i ⊆ Γ) :
    ∑ i ∈ S, pathModulus ν (Γs i) ≤ pathModulus ν Γ := by
  classical
  unfold pathModulus
  refine le_iInf fun ρ => ?_
  have hρ (i : J) (hi : i ∈ S) : admissible (Γs i) ((U i).indicator ρ.1) :=
    admissible_indicator (hU i hi) (hinside i hi) ⟨ρ.2.1,fun γ hγ => ρ.2.2 γ (hsub i hi hγ)⟩
  calc
    _ ≤ ∑ i ∈ S, ∫⁻ x, ((U i).indicator ρ.1 x)^2 ∂ν :=
      Finset.sum_le_sum (fun i hi => pathModulus_le_area ν (hρ i hi))
    _ = ∫⁻ x, ∑ i ∈ S, ((U i).indicator ρ.1 x)^2 ∂ν := by
      rw [lintegral_finsetSum S (fun i hi => (hρ i hi).1.pow_const 2)]
    _ ≤ _ := by
      apply lintegral_mono
      intro x
      change (∑ i ∈ S, ((U i).indicator ρ.1 x)^2) ≤ (ρ.1 x)^2
      by_cases H : ∃ i ∈ S, x ∈ U i
      · obtain ⟨i,hi,hx⟩ := H
        have hz : ∀ j ∈ S, j ≠ i → (U j).indicator ρ.1 x = 0 :=
          fun j hj hji => indicator_of_notMem (fun hxj => (Set.disjoint_left.mp (hdis j hj i hi hji)) hxj hx) _
        rw [Finset.sum_eq_single i (fun j hj hji => by rw [hz j hj hji,zero_pow (by norm_num)])
          (fun h => False.elim (h hi)),indicator_of_mem hx]
      · have hs : ∑ i ∈ S, ((U i).indicator ρ.1 x)^2 = 0 :=
          Finset.sum_eq_zero fun i hi => by
            rw [indicator_of_notMem (fun hx => H ⟨i,hi,hx⟩),zero_pow (by norm_num)]
        rw [hs]
        exact bot_le

end GeneralMultibrot.PathModulusSeries
