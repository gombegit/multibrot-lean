/-
Private general-degree Multibrot.
Kurik mandelbrot-mlc 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
MLC/Walks.lean length-area and MLC/Surface.lean §§14,16,
Apache-2.0. Constructs an actual non-atomic measured vertical
lamination and local area-energy inequality from disjoint embedded
holomorphic rectangles and any smooth map with the stated distortion.
No quadratic-only or abstract flow-existence assumption.
-/
module
public import GeneralMultibrot.ConformalMetricTransfer
public import GeneralMultibrot.KoebeQuarter
public import GeneralMultibrot.PathModulusSeries
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit true

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real Classical ENNReal

noncomputable section
namespace GeneralMultibrot.FoliatedRectangleFlow

lemma sq_lintegral_unit_le {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y in Ioo (0:ℝ) 1, f y) ^ 2 ≤ ∫⁻ y in Ioo (0:ℝ) 1, f y ^ 2 := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo (0:ℝ) 1))
    Real.HolderConjugate.two_two hf.aemeasurable (aemeasurable_const (b := (1:ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one] at h
  calc _ ≤ ((∫⁻ y in Ioo (0:ℝ) 1, f y ^ (2:ℝ)) ^ (1 / (2:ℝ))) ^ 2 := by gcongr
    _ = _ := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- Cauchy-Schwarz with squares. -/
lemma sq_lintegral_mul_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {f g : α → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ a, f a * g a ∂μ) ^ 2 ≤ (∫⁻ a, f a ^ 2 ∂μ) * ∫⁻ a, g a ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf.aemeasurable hg.aemeasurable
  calc _ ≤ ((∫⁻ y, f y ^ (2:ℝ) ∂μ) ^ (1 / (2:ℝ)) * (∫⁻ y, g y ^ (2:ℝ) ∂μ) ^ (1 / (2:ℝ))) ^ 2 := by
        gcongr; exact h
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num

/-- Flat coordinates of a family of pairwise disjoint lifted leaves: `pos (ℓ, y)` is the point at height
`y ∈ (0,1)` of the lift of `ℓ`, and `speed` the norm of its velocity, 0 where nothing is lifted. `area_le` is the
change of variables for the inverse branches `ψ` of the `κ`-quasiregular map, with `|∂_y ψ|² ≤ κ J_ψ`, in
integrated form (Appendix A.6). It is all that Lemma 2.3 uses. `ACCEPTED` (textbook). -/
structure Flow {Λ Y : Type*} [MeasurableSpace Λ] [MeasurableSpace Y] (μ : Measure Λ)
    (A : Measure Y) (κ : ℝ≥0∞) where
  /-- position of a leaf at a height -/
  pos : Λ × ℝ → Y
  /-- norm of the velocity -/
  speed : Λ × ℝ → ℝ≥0∞
  /-- measurability -/
  pos_meas : Measurable pos
  /-- measurability -/
  speed_meas : Measurable speed
  /-- `∫ |∂_y ψ|² ≤ κ · area`. `ACCEPTED` (change of variables) -/
  area_le : ∀ S, MeasurableSet S →
    ∫⁻ z in pos ⁻¹' S, speed z ^ 2 ∂(μ.prod (volume.restrict (Ioo 0 1))) ≤ κ * A S

namespace Flow
variable {Λ Y : Type*} [MeasurableSpace Λ] [MeasurableSpace Y] {μ : Measure Λ}
  {A : Measure Y} {κ : ℝ≥0∞} (F : Flow μ A κ)

/-- `ρ`-length of the part of the leaf `ℓ` over the heights `J`. -/
def len (ρ : Y → ℝ≥0∞) (ℓ : Λ) (J : Set ℝ) : ℝ≥0∞ := ∫⁻ y in J, ρ (F.pos (ℓ, y)) * F.speed (ℓ, y)

lemma energy_le {ρ : Y → ℝ≥0∞} (hρ : Measurable ρ) :
    ∫⁻ z, ρ (F.pos z) ^ 2 * F.speed z ^ 2 ∂(μ.prod (volume.restrict (Ioo 0 1))) ≤
      κ * ∫⁻ y, ρ y ^ 2 ∂A := by
  set P := μ.prod (volume.restrict (Ioo (0:ℝ) 1))
  have h1 : Measure.map F.pos (P.withDensity fun z => F.speed z ^ 2) ≤ κ • A := by
    refine Measure.le_iff.2 fun S hS => ?_
    rw [Measure.map_apply F.pos_meas hS, withDensity_apply _ (F.pos_meas hS)]
    exact F.area_le S hS
  calc _ = ∫⁻ z, ρ (F.pos z) ^ 2 ∂(P.withDensity fun z => F.speed z ^ 2) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ (F.speed_meas.pow_const 2)
          (g := fun z => ρ (F.pos z) ^ 2) ((hρ.comp F.pos_meas).pow_const 2)]
        simp only [Pi.mul_apply, mul_comm]
    _ = ∫⁻ y, ρ y ^ 2 ∂(Measure.map F.pos (P.withDensity fun z => F.speed z ^ 2)) := by
        rw [lintegral_map (hρ.pow_const 2) F.pos_meas]
    _ ≤ ∫⁻ y, ρ y ^ 2 ∂(κ • A) := lintegral_mono' h1 le_rfl
    _ = _ := by rw [lintegral_smul_measure, smul_eq_mul]

/-- **Lemma 2.3**: `L² · mass ≤ κ · area`. The set of leaves need not be measurable (outer measure). -/
theorem length_area [SFinite μ] {ρ : Y → ℝ≥0∞} (hρ : Measurable ρ) {S : Set Λ} {L : ℝ≥0∞}
    (h : ∀ ℓ ∈ S, L ≤ F.len ρ ℓ (Ioo 0 1)) : L ^ 2 * μ S ≤ κ * ∫⁻ y, ρ y ^ 2 ∂A := by
  have hm : Measurable fun z => ρ (F.pos z) * F.speed z := (hρ.comp F.pos_meas).mul F.speed_meas
  have hm2 : Measurable fun ℓ => ∫⁻ y in Ioo (0:ℝ) 1, (ρ (F.pos (ℓ, y)) * F.speed (ℓ, y)) ^ 2 :=
    (hm.pow_const 2).lintegral_prod_right'
  calc L ^ 2 * μ S
      ≤ L ^ 2 * μ {ℓ | L ^ 2 ≤ ∫⁻ y in Ioo (0:ℝ) 1, (ρ (F.pos (ℓ, y)) * F.speed (ℓ, y)) ^ 2} := by
        gcongr
        intro ℓ hℓ
        exact (pow_le_pow_left' (h ℓ hℓ) 2).trans
          (sq_lintegral_unit_le (hm.comp (measurable_const.prodMk measurable_id)))
    _ ≤ ∫⁻ ℓ, (∫⁻ y in Ioo (0:ℝ) 1, (ρ (F.pos (ℓ, y)) * F.speed (ℓ, y)) ^ 2) ∂μ :=
        mul_meas_ge_le_lintegral hm2 _
    _ = ∫⁻ z, ρ (F.pos z) ^ 2 * F.speed z ^ 2 ∂(μ.prod (volume.restrict (Ioo 0 1))) := by
        simp only [← mul_pow]
        exact (lintegral_prod _ (hm.pow_const 2).aemeasurable).symm
    _ ≤ _ := F.energy_le hρ

lemma len_mono_set {ρ : Y → ℝ≥0∞} {ℓ : Λ} {J J' : Set ℝ} (h : J ⊆ J') : F.len ρ ℓ J ≤ F.len ρ ℓ J' :=
  lintegral_mono_set h

lemma len_mono {ρ ρ' : Y → ℝ≥0∞} {ℓ : Λ} {J : Set ℝ} (h : ∀ y, ρ y ≤ ρ' y) : F.len ρ ℓ J ≤ F.len ρ' ℓ J :=
  lintegral_mono fun _ => by dsimp only; gcongr; exact h _

/-- Lengths over disjoint pieces add. -/
lemma sum_len_le {ι : Type*} (s : Finset ι) {ρ : Y → ℝ≥0∞} {ℓ : Λ} {J : ι → Set ℝ} {J' : Set ℝ}
    (hJ : ∀ i ∈ s, MeasurableSet (J i)) (hd : (s : Set ι).PairwiseDisjoint J)
    (hs : ∀ i ∈ s, J i ⊆ J') :
    ∑ i ∈ s, F.len ρ ℓ (J i) ≤ F.len ρ ℓ J' := by
  unfold len
  rw [← lintegral_biUnion_finset hd hJ]
  exact lintegral_mono_set (Set.iUnion₂_subset hs)

end Flow

/-- the rectangle `(0, x) × (0, 1)`; its leaves are vertical -/
def Bx (x : ℝ) : Set ℂ := Ioo 0 x ×ℂ Ioo 0 1

lemma isOpen_Bx (x : ℝ) : IsOpen (Bx x) := isOpen_Ioo.reProdIm isOpen_Ioo

/-- Finitely many foliated rectangles, embedded holomorphically and disjointly in `V`. -/
structure Rects (V : Set ℂ) {m : ℕ} (X : Fin m → ℝ) (q : Fin m → ℂ → ℂ) : Prop where
  nonneg : ∀ a, 0 ≤ X a
  hol : ∀ a, DifferentiableOn ℂ (q a) (Bx (X a))
  inj : ∀ a, InjOn (q a) (Bx (X a))
  maps : ∀ a, MapsTo (q a) (Bx (X a)) V
  disj : ∀ a b, a ≠ b → Disjoint (q a '' Bx (X a)) (q b '' Bx (X b))

/-- The transverse measure `dx` on the set of leaves `(a, x)`. -/
noncomputable def lm {m : ℕ} (X : Fin m → ℝ) : Measure (Fin m × ℝ) := ∑ a, (volume.restrict (Ioo 0 (X a))).map (Prod.mk a)

section
variable {m : ℕ} {X : Fin m → ℝ}

lemma lint_lm {f : Fin m × ℝ → ℝ≥0∞} (hf : Measurable f) : ∫⁻ ℓ, f ℓ ∂(lm X) = ∑ a, ∫⁻ x in Ioo 0 (X a), f (a, x) := by
  rw [lm, lintegral_finsetSum_measure]
  exact Finset.sum_congr rfl fun a _ => lintegral_map hf measurable_prodMk_left

lemma lm_apply {T : Set (Fin m × ℝ)} (hT : MeasurableSet T) : lm X T = ∑ a, volume ({x | (a, x) ∈ T} ∩ Ioo 0 (X a)) := by
  rw [lm, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Measure.map_apply measurable_prodMk_left hT, Measure.restrict_apply (measurable_prodMk_left hT)]; rfl

/-- the set of leaves -/
def Lv (X : Fin m → ℝ) : Set (Fin m × ℝ) := {ℓ | ℓ.2 ∈ Ioo 0 (X ℓ.1)}

lemma meas_Lv : MeasurableSet (Lv X) := by
  have : Lv X = ⋃ a, {a} ×ˢ Ioo 0 (X a) := by ext ⟨a, x⟩; simp [Lv]
  rw [this]; exact .iUnion fun a => (measurableSet_singleton a).prod measurableSet_Ioo

lemma lm_Lv (hX : ∀ a, 0 ≤ X a) : lm X (Lv X) = ENNReal.ofReal (∑ a, X a) := by
  rw [lm_apply meas_Lv, ENNReal.ofReal_sum_of_nonneg fun a _ => hX a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show {x | (a, x) ∈ Lv X} = Ioo 0 (X a) from rfl, inter_self, Real.volume_Ioo, sub_zero]

lemma lm_univ (hX : ∀ a, 0 ≤ X a) : lm X univ = ENNReal.ofReal (∑ a, X a) := by
  rw [← lm_Lv hX, lm_apply .univ, lm_apply meas_Lv]
  exact Finset.sum_congr rfl fun a _ => congrArg _ (by ext x; simp [Lv])

instance : IsFiniteMeasure (lm X) := ⟨by
  rw [lm_apply .univ]; exact ENNReal.sum_lt_top.2 fun a _ => (measure_mono inter_subset_right).trans_lt (by simp)⟩

lemma lm_noatom (ℓ : Fin m × ℝ) : lm X {ℓ} = 0 := by
  rw [lm_apply (measurableSet_singleton ℓ)]
  refine Finset.sum_eq_zero fun a _ => measure_mono_null (inter_subset_left.trans fun x hx => ?_) (measure_singleton ℓ.2)
  exact congrArg Prod.snd (hx : (a, x) = ℓ)

lemma box_int {x : ℝ} {h : ℂ → ℝ≥0∞} (hh : Measurable h) : ∫⁻ s in Ioo 0 x, ∫⁻ y in Ioo (0 : ℝ) 1, h (s + y * I) = ∫⁻ z in Bx x, h z := by
  have e : Measurable fun z : ℝ × ℝ => h (z.1 + z.2 * I) := hh.comp (by fun_prop)
  have h1 : Bx x = Complex.measurableEquivRealProd ⁻¹' (Ioo 0 x ×ˢ Ioo 0 1) := by ext z; rfl
  have h2 := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage (measurableSet_Ioo.prod measurableSet_Ioo) (s := Ioo 0 x ×ˢ Ioo (0 : ℝ) 1) e
  rw [← h1] at h2
  have h3 : ∀ z : ℂ, h ((Complex.measurableEquivRealProd z).1 + (Complex.measurableEquivRealProd z).2 * I) = h z := fun z =>
    congrArg h (Complex.re_add_im z)
  simp only [h3] at h2
  rw [h2, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ e.aemeasurable]

/-- the point of the leaf `ℓ` at the height `y` -/
def lp (q : Fin m → ℂ → ℂ) (z : (Fin m × ℝ) × ℝ) : ℂ := q z.1.1 (z.1.2 + z.2 * I)

/-- The area of the metric pulled back by `g`. -/
noncomputable def AN (g : ℂ → ℂ) (V : Set ℂ) : Measure ℂ := (volume.restrict V).withDensity fun w => ENNReal.ofReal (fderiv ℝ g w).det

lemma meas_app (g : ℂ → ℂ) : Measurable fun v : ℂ × ℂ => fderiv ℝ g v.1 v.2 := by
  have h1 : Continuous fun u : (ℂ →L[ℝ] ℂ) × ℂ => u.1 u.2 := continuous_fst.clm_apply continuous_snd
  exact h1.measurable.comp (((measurable_fderiv ℝ g).comp measurable_fst).prodMk measurable_snd)

/-- **The flow along the leaves**, on open parts `O a` of the rectangles. -/
theorem exists_flowO {O : Fin m → Set ℂ} {V : Set ℂ} {q : Fin m → ℂ → ℂ} (hO : ∀ a, IsOpen (O a)) (hOX : ∀ a, O a ⊆ Bx (X a)) (hol : ∀ a, DifferentiableOn ℂ (q a) (O a))
    (hinj : ∀ a, InjOn (q a) (O a)) (hdisj : ∀ a b, a ≠ b → Disjoint (q a '' O a) (q b '' O b)) {g : ℂ → ℂ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hdil : ∀ z ∈ V, ‖fderiv ℝ g z‖ ^ 2 ≤ κ * (fderiv ℝ g z).det) {D : Set ((Fin m × ℝ) × ℝ)} (hD : MeasurableSet D)
    (hDB : ∀ z ∈ D, (z.1.2 + z.2 * I : ℂ) ∈ O z.1.1) (hDV : ∀ z ∈ D, lp q z ∈ V) :
    ∃ Fl : Flow (lm X) (AN g V) (ENNReal.ofReal κ), (∀ z ∈ D, Fl.pos z = lp q z) ∧
      (∀ z ∈ D, Fl.speed z = ENNReal.ofReal ‖fderiv ℝ g (lp q z) (deriv (q z.1.1) (z.1.2 + z.2 * I) * I)‖) ∧ ∀ z ∉ D, Fl.speed z = 0 := by
  -- measurable versions
  let Q : Fin m × ℂ → ℂ := fun u => (O u.1).piecewise (q u.1) 0 u.2
  have hQ : Measurable Q := measurable_from_prod_countable_right fun a =>
    (hol a).continuousOn.measurable_piecewise continuousOn_const (hO a).measurableSet
  have hQ' : Measurable fun u : Fin m × ℂ => deriv (q u.1) u.2 := measurable_from_prod_countable_right fun a => measurable_deriv (q a)
  let c : (Fin m × ℝ) × ℝ → Fin m × ℂ := fun z => (z.1.1, z.1.2 + z.2 * I)
  have hc : Measurable c := by fun_prop
  let sp : Fin m × ℂ → ℝ≥0∞ := fun u => ENNReal.ofReal ‖fderiv ℝ g (Q u) (deriv (q u.1) u.2 * I)‖
  have hsp : Measurable sp := by
    exact ((meas_app g).comp (hQ.prodMk (hQ'.mul_const I))).norm.ennreal_ofReal
  have hQq : ∀ z ∈ D, Q (c z) = lp q z := fun z hz => piecewise_eq_of_mem _ _ _ (hDB z hz)
  refine ⟨⟨D.piecewise (fun z => Q (c z)) 0, D.indicator fun z => sp (c z), (hQ.comp hc).piecewise hD measurable_const, (hsp.comp hc).indicator hD,
    fun T hT => ?_⟩, fun z hz => (piecewise_eq_of_mem D (fun z => Q (c z)) 0 hz).trans (hQq z hz), fun z hz => (indicator_of_mem hz (fun z => sp (c z))).trans (by rw [← hQq z hz]),
    fun z hz => (indicator_of_notMem hz _ : D.indicator (fun z => sp (c z)) z = 0)⟩
  -- the part of `D` over `T`, as a set in the rectangles
  let D' : Set (Fin m × ℂ) := {u | ((u.1, u.2.re), u.2.im) ∈ D ∧ Q u ∈ T}
  have hD' : MeasurableSet D' := MeasurableSet.inter (hD.preimage (by fun_prop : Measurable fun u : Fin m × ℂ => ((u.1, u.2.re), u.2.im))) (hQ hT)
  have hcD : ∀ z, c z ∈ D' ↔ z ∈ D ∧ Q (c z) ∈ T := fun z => by
    have : (((c z).1, (c z).2.re), (c z).2.im) = z := by simp [c]
    simp only [D', mem_ofPred_eq, this]
  let Ta : Fin m → Set ℂ := fun a => {w | (a, w) ∈ D'}
  have hTa : ∀ a, MeasurableSet (Ta a) := fun a => hD'.preimage measurable_prodMk_left
  have hre : ∀ w : ℂ, ((w.re : ℂ) + w.im * I) = w := Complex.re_add_im
  have hTB : ∀ a, Ta a ⊆ O a := fun a w hw => by have := hDB _ hw.1; simpa only [hre] using this
  have hQa : ∀ a, ∀ w ∈ Ta a, Q (a, w) = q a w := fun a w hw => piecewise_eq_of_mem _ _ _ (hTB a hw)
  have hTV : ∀ a, ∀ w ∈ Ta a, q a w ∈ V := fun a w hw => by have := hDV _ hw.1; simpa only [lp, hre] using this
  have hpos : MeasurableSet (D.piecewise (fun z => Q (c z)) 0 ⁻¹' T) := ((hQ.comp hc).piecewise hD measurable_const) hT
  have e1 : ∫⁻ z in D.piecewise (fun z => Q (c z)) 0 ⁻¹' T, D.indicator (fun z => sp (c z)) z ^ 2 ∂((lm X).prod (volume.restrict (Ioo 0 1))) =
      ∫⁻ z, D'.indicator (fun u => sp u ^ 2) (c z) ∂((lm X).prod (volume.restrict (Ioo 0 1))) := by
    rw [← lintegral_indicator hpos]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ D
    · by_cases hz' : Q (c z) ∈ T
      · rw [indicator_of_mem (show z ∈ _ from by rw [mem_preimage, piecewise_eq_of_mem _ _ _ hz]; exact hz'), indicator_of_mem hz,
          indicator_of_mem ((hcD z).2 ⟨hz, hz'⟩)]
      · rw [indicator_of_notMem (show z ∉ _ from by rw [mem_preimage, piecewise_eq_of_mem _ _ _ hz]; exact hz'),
          indicator_of_notMem fun h => hz' ((hcD z).1 h).2]
    · rw [indicator_of_notMem fun h => hz ((hcD z).1 h).1]
      by_cases h : z ∈ D.piecewise (fun z => Q (c z)) 0 ⁻¹' T
      · rw [indicator_of_mem h, indicator_of_notMem hz]; simp
      · rw [indicator_of_notMem h]
  have hm1 : Measurable (D'.indicator fun u => sp u ^ 2) := (hsp.pow_const 2).indicator hD'
  have e2 : ∫⁻ z, D'.indicator (fun u => sp u ^ 2) (c z) ∂((lm X).prod (volume.restrict (Ioo 0 1))) = ∑ a, ∫⁻ w in Ta a, sp (a, w) ^ 2 := by
    have hm2 : Measurable fun z => D'.indicator (fun u => sp u ^ 2) (c z) := hm1.comp hc
    rw [lintegral_prod _ hm2.aemeasurable, lint_lm hm2.lintegral_prod_right']
    refine Finset.sum_congr rfl fun a _ => ?_
    have := box_int (x := X a) (h := fun w => D'.indicator (fun u => sp u ^ 2) (a, w)) (hm1.comp measurable_prodMk_left)
    refine this.trans ?_
    rw [← lintegral_indicator (hTa a), ← lintegral_indicator (isOpen_Bx _).measurableSet]
    refine lintegral_congr fun w => ?_
    by_cases hw : w ∈ Ta a
    · rw [indicator_of_mem (hOX a (hTB a hw)), indicator_of_mem hw, indicator_of_mem (show (a, w) ∈ D' from hw)]
    · rw [indicator_of_notMem hw]
      by_cases hw' : w ∈ Bx (X a)
      · rw [indicator_of_mem hw', indicator_of_notMem (show (a, w) ∉ D' from hw)]
      · rw [indicator_of_notMem hw']
  have him : ∀ a, MeasurableSet (q a '' Ta a) := fun a => (hTa a).image_of_continuousOn_injOn ((hol a).continuousOn.mono (hTB a)) ((hinj a).mono (hTB a))
  have e3 : ∀ a, ∫⁻ w in Ta a, sp (a, w) ^ 2 ≤ ENNReal.ofReal κ * AN g V (q a '' Ta a) := fun a => by
    have h1 := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hTa a) (f := q a)
      (f' := fun s => (ContinuousLinearMap.toSpanSingleton ℂ (deriv (q a) s)).restrictScalars ℝ)
      (fun s hs => (((hol a).differentiableAt ((hO a).mem_nhds (hTB a hs))).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
      ((hinj a).mono (hTB a)) fun w => ENNReal.ofReal κ * ENNReal.ofReal (fderiv ℝ g w).det
    have h2 : ENNReal.ofReal κ * AN g V (q a '' Ta a) = ∫⁻ w in q a '' Ta a, ENNReal.ofReal κ * ENNReal.ofReal (fderiv ℝ g w).det := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, AN, withDensity_apply _ (him a), Measure.restrict_restrict (him a),
        inter_eq_left.2 (by rintro _ ⟨w, hw, rfl⟩; exact hTV a w hw)]
    rw [h2, h1]
    refine setLIntegral_mono' (hTa a) fun w hw => ?_
    simp only [sp]
    rw [GeneralMultibrot.KoebeQuarter.abs_det_smulRight, hQa a w hw, ← ENNReal.ofReal_mul hκ, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := (fderiv ℝ g (q a w)).le_opNorm (deriv (q a) w * I)
    rw [norm_mul, norm_I, mul_one] at h3
    calc _ ≤ (‖fderiv ℝ g (q a w)‖ * ‖deriv (q a) w‖) ^ 2 := by gcongr
      _ = ‖deriv (q a) w‖ ^ 2 * ‖fderiv ℝ g (q a w)‖ ^ 2 := by ring
      _ ≤ _ := by gcongr; exact hdil _ (hTV a w hw)
  show ∫⁻ z in _, _ ^ 2 ∂_ ≤ _
  rw [e1, e2]
  refine (Finset.sum_le_sum fun a _ => e3 a).trans ?_
  rw [← Finset.mul_sum]
  gcongr
  rw [← measure_biUnion_finset (fun a _ b _ hab => (hdisj a b hab).mono (image_mono (hTB a)) (image_mono (hTB b))) fun a _ => him a]
  refine measure_mono (iUnion₂_subset fun a _ => ?_)
  rintro _ ⟨w, hw, rfl⟩
  rw [← hQa a w hw]; exact hw.2

/-- **The flow along the leaves.** Let `D` be a measurable set of points of leaves, inside a set `V` on which `g` is `κ`-quasiregular. In the metric pulled back by
`g`, the flow along the leaves satisfies the length-area inequality of [Jas26a, Lemma 2.3]. -/
theorem exists_flow {V₀ V : Set ℂ} {q : Fin m → ℂ → ℂ} (R : Rects V₀ X q) {g : ℂ → ℂ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hdil : ∀ z ∈ V, ‖fderiv ℝ g z‖ ^ 2 ≤ κ * (fderiv ℝ g z).det) {D : Set ((Fin m × ℝ) × ℝ)} (hD : MeasurableSet D)
    (hDB : ∀ z ∈ D, (z.1.2 + z.2 * I : ℂ) ∈ Bx (X z.1.1)) (hDV : ∀ z ∈ D, lp q z ∈ V) :
    ∃ Fl : Flow (lm X) (AN g V) (ENNReal.ofReal κ), (∀ z ∈ D, Fl.pos z = lp q z) ∧
      (∀ z ∈ D, Fl.speed z = ENNReal.ofReal ‖fderiv ℝ g (lp q z) (deriv (q z.1.1) (z.1.2 + z.2 * I) * I)‖) ∧ ∀ z ∉ D, Fl.speed z = 0 :=
  exists_flowO (O := fun a => Bx (X a)) (fun _ => isOpen_Bx _) (fun _ => subset_rfl) R.hol R.inj R.disj hκ hdil hD hDB hDV

end


lemma leaf_deriv {q : ℂ → ℂ} {x t : ℝ} (h : DifferentiableAt ℂ q (x + t * I)) :
    HasDerivAt (fun t : ℝ => q (x + t * I)) (deriv q (x + t * I) * I) t := by
  have h2 : HasDerivAt (fun t : ℝ => (x : ℂ) + t * I) (1 * I) t := ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add _
  rw [one_mul] at h2
  exact HasDerivAt.comp t h.hasDerivAt h2

lemma finite_comap {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ} [IsFiniteMeasure μ] {L : Set Λ} (hL : MeasurableSet L) :
    IsFiniteMeasure (μ.comap ((↑) : L → Λ)) := ⟨by
  rw [(MeasurableEmbedding.subtype_coe hL).comap_apply]; exact measure_lt_top _ _⟩

/-- a flow along a measurable set of leaves -/
noncomputable def flowOn {Λ Y : Type*} [MeasurableSpace Λ] [MeasurableSpace Y] {μ : Measure Λ} [IsFiniteMeasure μ] {A : Measure Y} {κ : ℝ≥0∞}
    (Fl : Flow μ A κ) (L : Set Λ) (hL : MeasurableSet L) : Flow (μ.comap ((↑) : L → Λ)) A κ where
  pos z := Fl.pos (z.1, z.2)
  speed z := Fl.speed (z.1, z.2)
  pos_meas := Fl.pos_meas.comp (by fun_prop)
  speed_meas := Fl.speed_meas.comp (by fun_prop)
  area_le T hT := by
    have he := MeasurableEmbedding.subtype_coe hL
    have hs := finite_comap (μ := μ) hL
    let ι : L × ℝ → Λ × ℝ := Prod.map (↑) id
    have hι : Measurable ι := by fun_prop
    have h1 : ((μ.comap ((↑) : L → Λ)).prod (volume.restrict (Ioo (0 : ℝ) 1))).map ι = (μ.restrict L).prod (volume.restrict (Ioo 0 1)) := by
      rw [← Measure.map_prod_map _ _ measurable_subtype_coe measurable_id, he.map_comap, Subtype.range_coe, Measure.map_id]
    have h2 := setLIntegral_map (μ := (μ.comap ((↑) : L → Λ)).prod (volume.restrict (Ioo (0 : ℝ) 1))) (g := ι) (f := fun z => Fl.speed z ^ 2)
      (Fl.pos_meas hT) (Fl.speed_meas.pow_const 2) hι
    refine (le_of_eq h2.symm).trans ?_
    rw [h1]
    refine (lintegral_mono' (Measure.restrict_mono subset_rfl (Measure.prod_mono Measure.restrict_le_self le_rfl)) le_rfl).trans (Fl.area_le T hT)


end GeneralMultibrot.FoliatedRectangleFlow
