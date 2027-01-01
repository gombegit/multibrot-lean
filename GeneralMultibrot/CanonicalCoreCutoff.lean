/-
Private general-degree Multibrot. Source: Kurik mandelbrot-mlc
1927e00ddc59c199d6968d699b3ab8f20c5e8296, MLC/CoreAB.lean (low_open and image_open),
CoreAC.lean §§1–2, Funnel.lean compact_band, Apache-2.0. Degree-neutral actual
C1 cutoff on a finite physical annular-end domain, no assumed canonical diagram.
-/
module
public import GeneralMultibrot.CanonicalAreaF
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ComplexConjugate
namespace GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalStripAutomorphism
lemma exists_rect {z : ℂ} : ∃ n : ℤ, (z + n).re ∈ Icc (0 : ℝ) 1 ∧ (z + n).im = z.im := by
  refine ⟨-⌊z.re⌋, ?_, by simp⟩
  have := Int.floor_le z.re
  have := Int.lt_floor_add_one z.re
  constructor <;> simp <;> linarith

lemma compact_band {Y : Set ℂ} {F : Filter ℂ} {E : ℂ → ℂ} {m a b : ℝ}
    (A : AF Y F E m) (ha : 0 < a) (hb : b < m) :
    IsCompact (E '' {z | a ≤ z.im ∧ z.im ≤ b}) := by
  have h1 : E '' {z | a ≤ z.im ∧ z.im ≤ b} = E '' (Icc (0 : ℝ) 1 ×ℂ Icc a b) := by
    refine Subset.antisymm ?_ (image_mono fun z hz => hz.2)
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨n, hn1, hn2⟩ := exists_rect (z := z)
    exact ⟨z + n, ⟨hn1, by rw [mem_preimage, hn2]; exact hz⟩, A.per ⟨ha.trans_le hz.1, hz.2.trans_lt hb⟩ n⟩
  rw [h1]
  exact (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn
    (A.diff.continuousOn.mono fun z hz => ⟨ha.trans_le hz.2.1, hz.2.2.trans_lt hb⟩)

section
variable {Y : Set ℂ} {F : Filter ℂ} {P : ℂ → ℂ} {h : ℝ}

/-- the part of the domain outside a closed collar of an end is open -/
lemma low_open (A : AF Y F P h) (hY : IsOpen Y) (hF : ∀ w ∈ Y, Disjoint F (𝓝 w)) {t : ℝ} (ht : t < h) : IsOpen (Y \ P '' {z | 0 < z.im ∧ z.im ≤ t}) := by
  refine isOpen_iff_mem_nhds.2 fun w hw => ?_
  obtain ⟨O, hO, O', hO', hd⟩ := Filter.disjoint_iff.1 (hF w hw.1)
  obtain ⟨ε, hε, h1⟩ := A.low O hO
  have hc := compact_band A hε ht
  have hwc : w ∉ P '' {z | ε ≤ z.im ∧ z.im ≤ t} := by
    rintro ⟨z, hz, rfl⟩; exact hw.2 ⟨z, ⟨hε.trans_le hz.1, hz.2⟩, rfl⟩
  filter_upwards [hY.mem_nhds hw.1, hO', hc.isClosed.isOpen_compl.mem_nhds hwc] with x x1 x2 x3
  refine ⟨x1, ?_⟩
  rintro ⟨z, hz, rfl⟩
  by_cases hzε : z.im < ε
  · exact disjoint_left.1 hd (h1 z ⟨hz.1, hz.2.trans_lt ht⟩ hzε) x2
  · exact x3 ⟨z, ⟨not_lt.1 hzε, hz.2⟩, rfl⟩

/-- the image of an open subset of the strip is open -/
lemma image_open (A : AF Y F P h) {O : Set ℂ} (hO : IsOpen O) (hOS : O ⊆ S h) : IsOpen (P '' O) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [← (A.strict (hOS hz)).map_nhds_eq (A.deriv_ne z (hOS hz))]
  exact image_mem_map (hO.mem_nhds hz)

end

/-! ## 1. The cutoff as a function of the height -/

/-- `0` for `y ≤ (1/2 - 2η) h`, `1` for `y ≥ (1/2 - η) h` -/
noncomputable def cut (h η y : ℝ) : ℝ := Real.smoothTransition ((y / h - (1 / 2 - 2 * η)) / η)

section
variable {h η : ℝ}

lemma cut_cd (h η : ℝ) : ContDiff ℝ 2 (cut h η) := Real.smoothTransition.contDiff.comp (((contDiff_id.div_const h).sub contDiff_const).div_const η)
lemma cut_zero (hh : 0 < h) (hη : 0 < η) {y : ℝ} (hy : y ≤ (1 / 2 - 2 * η) * h) : cut h η y = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ((div_le_iff₀ hh).2 hy)) hη.le)
lemma cut_one (hh : 0 < h) (hη : 0 < η) {y : ℝ} (hy : (1 / 2 - η) * h ≤ y) : cut h η y = 1 := by
  refine Real.smoothTransition.one_of_one_le ((one_le_div hη).2 ?_)
  have := (le_div_iff₀ hh).2 hy
  linarith
lemma cut_mem (h η y : ℝ) : 0 ≤ cut h η y ∧ cut h η y ≤ 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
lemma cut_hd (h η y : ℝ) : HasDerivAt (cut h η) (deriv (cut h η) y) y := ((cut_cd h η).differentiable two_ne_zero y).hasDerivAt
lemma cut_mono (hh : 0 < h) (hη : 0 < η) : Monotone (cut h η) := fun x y hxy => Real.smoothTransition.monotone (by gcongr)
lemma dcut_nonneg (hh : 0 < h) (hη : 0 < η) (y : ℝ) : 0 ≤ deriv (cut h η) y := (cut_mono hh hη).deriv_nonneg
lemma dcut_cont (h η : ℝ) : Continuous (deriv (cut h η)) := (cut_cd h η).continuous_deriv (by norm_num)
lemma dcut_zero (hh : 0 < h) (hη : 0 < η) {y : ℝ} (hy : y ∉ Icc ((1 / 2 - 2 * η) * h) ((1 / 2 - η) * h)) : deriv (cut h η) y = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hy
  rcases hy with hy | hy
  · have : cut h η =ᶠ[𝓝 y] fun _ => 0 := by filter_upwards [Iio_mem_nhds hy] with x hx using cut_zero hh hη (le_of_lt hx)
    rw [this.deriv_eq, deriv_const]
  · have : cut h η =ᶠ[𝓝 y] fun _ => 1 := by filter_upwards [Ioi_mem_nhds hy] with x hx using cut_one hh hη (le_of_lt hx)
    rw [this.deriv_eq, deriv_const]
end

/-! ## 2. The cutoff on the domain -/

variable {ι : Type*} {Y : Set ℂ} {F : ι → Filter ℂ} {P : ι → ℂ → ℂ} {h : ι → ℝ} {η : ℝ}

/-- the half annuli are embedded and disjoint -/
lemma embed (H : Sys Y F P h) {e f : ι} {z w : ℂ} (hz : z ∈ S (h e / 2)) (hw : w ∈ S (h f / 2)) (he : P e z = P f w) : e = f ∧ ∃ n : ℤ, w = z + n := by
  obtain ⟨T, T', L, hT⟩ := (H.af e).exists_lift (H.af f) (half_sub (H.pos e) hz) (half_sub (H.pos f) hw) he
  obtain ⟨h1, n, hn⟩ := H.triv L hz (by rw [hT]; exact hw)
  exact ⟨h1, n, by rw [← hT]; exact hn z (half_sub (H.pos e) hz)⟩

open Classical in
/-- the cutoff on the domain -/
noncomputable def Ph (Y : Set ℂ) (P : ι → ℂ → ℂ) (h : ι → ℝ) (η : ℝ) (x : ℂ) : ℝ :=
  if hx : ∃ q : ι × ℂ, q.2 ∈ S (h q.1 / 2) ∧ P q.1 q.2 = x then cut (h hx.choose.1) η hx.choose.2.im else if x ∈ Y then 1 else 0

lemma Ph_val (H : Sys Y F P h) {e : ι} {z : ℂ} (hz : z ∈ S (h e / 2)) : Ph Y P h η (P e z) = cut (h e) η z.im := by
  have hx : ∃ q : ι × ℂ, q.2 ∈ S (h q.1 / 2) ∧ P q.1 q.2 = P e z := ⟨(e, z), hz, rfl⟩
  rw [Ph, dite_eq_left hx]
  obtain ⟨h1, h2⟩ := hx.choose_spec
  obtain ⟨h3, n, h4⟩ := embed H h1 hz h2
  have h5 : z.im = hx.choose.2.im := by have := congrArg Complex.im h4; simpa using this
  rw [h3, h5]

lemma Ph_core {x : ℂ} (hx : x ∈ core Y P h) : Ph Y P h η x = 1 := by
  have h1 : ¬ ∃ q : ι × ℂ, q.2 ∈ S (h q.1 / 2) ∧ P q.1 q.2 = x := fun ⟨q, h1, h2⟩ => hx.2 (mem_iUnion.2 ⟨q.1, q.2, h1, h2⟩)
  rw [Ph, dite_eq_right h1, ite_eq_left hx.1]

lemma Ph_out (H : Sys Y F P h) {x : ℂ} (hx : x ∉ Y) : Ph Y P h η x = 0 := by
  have h1 : ¬ ∃ q : ι × ℂ, q.2 ∈ S (h q.1 / 2) ∧ P q.1 q.2 = x := fun ⟨q, h1, h2⟩ => hx (h2 ▸ (H.af q.1).maps (half_sub (H.pos q.1) h1))
  rw [Ph, dite_eq_right h1, ite_eq_right hx]

lemma Ph_mem (Y : Set ℂ) (P : ι → ℂ → ℂ) (h : ι → ℝ) (η : ℝ) (x : ℂ) : 0 ≤ Ph Y P h η x ∧ Ph Y P h η x ≤ 1 := by
  unfold Ph
  split_ifs
  · exact cut_mem _ _ _
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- near the core the cutoff is `1` -/
lemma Ph_near [Finite ι] (H : Sys Y F P h) (hY : IsOpen Y) (hF : ∀ e, ∀ w ∈ Y, Disjoint (F e) (𝓝 w)) (hη : 0 < η) {x : ℂ} (hx : x ∈ Y)
    (hx' : ∀ e, ∀ z ∈ S (h e / 2), (1 / 2 - η) * h e ≥ z.im → P e z ≠ x) : Ph Y P h η =ᶠ[𝓝 x] fun _ => 1 := by
  have h1 : ∀ᶠ y in 𝓝 x, ∀ e, y ∈ Y \ P e '' {z | 0 < z.im ∧ z.im ≤ (1 / 2 - η) * h e} := by
    rw [eventually_all]
    intro e
    have he := H.pos e
    have k : (1 / 2 - η) * h e < h e / 2 := by nlinarith
    refine (low_open (H.af e) hY (hF e) (by linarith)).mem_nhds ⟨hx, ?_⟩
    rintro ⟨z, hz, he⟩
    exact hx' e z ⟨hz.1, hz.2.trans_lt k⟩ hz.2 he
  filter_upwards [h1, hY.mem_nhds hx] with y hy hyY
  by_cases hc : y ∈ core Y P h
  · exact Ph_core hc
  · obtain ⟨e, z, hz, rfl⟩ : ∃ e, ∃ z ∈ S (h e / 2), P e z = y := by
      by_contra! hcon
      exact hc ⟨hyY, fun h => by obtain ⟨e, z, hz, he⟩ := mem_iUnion.1 h; exact hcon e z hz he⟩
    rw [Ph_val H hz]
    refine cut_one (H.pos e) hη (le_of_not_ge fun h2 => (hy e).2 ⟨z, ⟨hz.1, h2⟩, rfl⟩)

/-- the cutoff in the coordinate of an annular cover -/
lemma Ph_comp (H : Sys Y F P h) {e : ι} {z : ℂ} (hz : z ∈ S (h e / 2)) : (fun x => Ph Y P h η (P e x)) =ᶠ[𝓝 z] fun x => cut (h e) η x.im := by
  filter_upwards [(isOpen_S _).mem_nhds hz] with x hx using Ph_val H hx

lemma cd_half (H : Sys Y F P h) {e : ι} {z : ℂ} (hz : z ∈ S (h e / 2)) : ContDiffAt ℝ 1 (Ph Y P h η) (P e z) := by
  have hz' := half_sub (H.pos e) hz
  have A := H.af e
  have hs := (A.strict hz').hasStrictFDerivAt_equiv (A.deriv_ne z hz')
  set E := hs.toOpenPartialHomeomorph (P e) with hE
  have hzE : z ∈ E.source := hs.mem_toOpenPartialHomeomorph_source
  have hEz : E.symm (P e z) = z := E.left_inv hzE
  have hsym : ContDiffAt ℂ 1 E.symm (P e z) := by
    refine E.contDiffAt_symm_deriv (A.deriv_ne z hz') (E.map_source hzE) ?_ ?_
    · rw [hEz]; exact (A.strict hz').hasDerivAt
    · rw [hEz]; exact (A.diff.analyticAt ((isOpen_S _).mem_nhds hz')).contDiffAt
  have h1 : ContDiffAt ℝ 1 (fun x => cut (h e) η (E.symm x).im) (P e z) :=
    ((cut_cd (h e) η).of_le (by norm_num)).contDiffAt.comp _ (Complex.imCLM.contDiff.contDiffAt.comp _ (hsym.restrict_scalars ℝ))
  refine h1.congr_of_eventuallyEq ?_
  have h2 : ∀ᶠ x in 𝓝 (P e z), E.symm x ∈ S (h e / 2) := hsym.continuousAt.eventually_mem (by rw [hEz]; exact (isOpen_S _).mem_nhds hz)
  filter_upwards [h2, E.open_target.mem_nhds (E.map_source hzE)] with x h3 h4
  have h5 : P e (E.symm x) = x := E.right_inv h4
  rw [← Ph_val (η := η) H h3, h5]

/-- where the cutoff does not vanish -/
noncomputable def Cp (Y : Set ℂ) (P : ι → ℂ → ℂ) (h : ι → ℝ) (η : ℝ) : Set ℂ := Y \ ⋃ e, P e '' S ((1 / 2 - 2 * η) * h e)

lemma Ph_supp (H : Sys Y F P h) (hη : 0 < η) (hc : IsClosed (Cp Y P h η)) : tsupport (Ph Y P h η) ⊆ Cp Y P h η := by
  refine closure_minimal (fun x hx => ?_) hc
  by_contra h1
  refine hx ?_
  by_cases hxY : x ∈ Y
  · have h2 : x ∈ ⋃ e, P e '' S ((1 / 2 - 2 * η) * h e) := by by_contra h3; exact h1 ⟨hxY, h3⟩
    obtain ⟨e, z, hz, rfl⟩ := mem_iUnion.1 h2
    have he := H.pos e
    rw [Ph_val H ⟨hz.1, hz.2.trans (by nlinarith)⟩]
    exact cut_zero he hη hz.2.le
  · exact Ph_out H hxY

lemma Ph_cd [Finite ι] (H : Sys Y F P h) (hY : IsOpen Y) (hF : ∀ e, ∀ w ∈ Y, Disjoint (F e) (𝓝 w)) (hη : 0 < η) (hc : IsClosed (Cp Y P h η)) : ContDiff ℝ 1 (Ph Y P h η) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ Y
  · by_cases h1 : ∃ e, ∃ z ∈ S (h e / 2), P e z = x
    · obtain ⟨e, z, hz, rfl⟩ := h1
      exact cd_half H hz
    · push Not at h1
      exact contDiffAt_const.congr_of_eventuallyEq (Ph_near H hY hF hη hx fun e z hz _ => h1 e z hz)
  · have h1 : x ∉ tsupport (Ph Y P h η) := fun h => hx (Ph_supp H hη hc h).1
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 h1)

end GeneralMultibrot.CanonicalCoreArea
