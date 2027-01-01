/- 
Private general-degree Multibrot. Kurik mandelbrot-mlc
1927e00ddc59c199d6968d699b3ab8f20c5e8296,
notes-review/AL-proof.md, §§2 LA, 9.2, 10.1, Apache-2.0.
The actual measured, possibly quasiregularly lifted canonical flow
has a VARIABLE length-area inequality, not only the uniform
per-leaf lower-bound version. Nonmeasurable exceptional leaf families
may be enlarged to measurable length-threshold families.
-/
module
public import GeneralMultibrot.FoliatedRectangleFlow

@[expose] public section
open Set Filter Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace GeneralMultibrot.FoliatedRectangleFlow.Flow

variable {Λ Y : Type*} [MeasurableSpace Λ] [MeasurableSpace Y]
variable {μ : Measure Λ} {A : Measure Y} {κ : ℝ≥0∞} (F : Flow μ A κ)

lemma measurable_full_length {ρ : Y→ℝ≥0∞} (hρ : Measurable ρ) :
    Measurable (fun l=>F.len ρ l (Ioo 0 1)) := by
  unfold len
  exact ((hρ.comp F.pos_meas).mul F.speed_meas).lintegral_prod_right'

/-- Integrated squared length of the actual flow: true Tonelli
and energy, allowing an arbitrary measurable restriction on leaves. -/
theorem integrated_squared_length [SFinite μ] {ρ : Y→ℝ≥0∞}
    (hρ : Measurable ρ) {S : Set Λ} :
    ∫⁻ l in S,(F.len ρ l (Ioo 0 1))^2 ∂μ ≤ κ * ∫⁻ y,ρ y^2 ∂A := by
  let g : Λ×ℝ→ℝ≥0∞ := fun z=>ρ (F.pos z)*F.speed z
  have hg : Measurable g := (hρ.comp F.pos_meas).mul F.speed_meas
  calc
    _ ≤ ∫⁻ l,(F.len ρ l (Ioo 0 1))^2 ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ ∫⁻ l,(∫⁻ y in Ioo (0:ℝ) 1,g (l,y)^2) ∂μ := by
      apply lintegral_mono
      intro l
      exact sq_lintegral_unit_le (hg.comp (measurable_const.prodMk measurable_id))
    _ = ∫⁻ z,ρ (F.pos z)^2*F.speed z^2 ∂(μ.prod (volume.restrict (Ioo 0 1))) := by
      simp only [←mul_pow]
      exact (lintegral_prod _ (hg.pow_const 2).aemeasurable).symm
    _ ≤ _ := F.energy_le hρ

/-- Actual variable length-area (LA): even when individual paths
have different lengths, the square of their total metric length
is bounded by their transverse mass times the true metric area. -/
theorem variable_length_area [SFinite μ] {ρ : Y→ℝ≥0∞}
    (hρ : Measurable ρ) {S : Set Λ} :
    (∫⁻ l in S,F.len ρ l (Ioo 0 1) ∂μ)^2 ≤
      μ S * (κ * ∫⁻ y,ρ y^2 ∂A) := by
  have hc := sq_lintegral_mul_le (μ.restrict S)
    (F.measurable_full_length hρ) (show Measurable (fun _ : Λ => (1:ℝ≥0∞)) from measurable_const)
  simp only [mul_one,one_pow,lintegral_const,Measure.restrict_apply MeasurableSet.univ,
    univ_inter,one_mul] at hc
  calc
    _ ≤ (∫⁻ l in S,(F.len ρ l (Ioo 0 1))^2 ∂μ)*μ S := hc
    _ = μ S * (∫⁻ l in S,(F.len ρ l (Ioo 0 1))^2 ∂μ) := mul_comm _ _
    _ ≤ _ := by gcongr;exact F.integrated_squared_length hρ

/-- Measurable envelopes account for genuinely arbitrary subsets
of bad or multiply crossing leaves. The baseline length is one on
the measurable complete-good superset S; E need not be measurable. -/
theorem threshold_mean_lower {ρ : Y→ℝ≥0∞} (hρ : Measurable ρ)
    {S E : Set Λ} (hS : MeasurableSet S) (hES : E⊆S) {θ : ℝ≥0∞}
    (hl : ∀ l∈S,1≤F.len ρ l (Ioo 0 1))
    (he : ∀ l∈E,1+θ≤F.len ρ l (Ioo 0 1)) :
    μ S+θ*μ E≤∫⁻ l in S,F.len ρ l (Ioo 0 1) ∂μ := by
  let L := fun l=>F.len ρ l (Ioo 0 1)
  let T : Set Λ := S ∩ {l | 1+θ≤L l}
  have hT : MeasurableSet T := hS.inter (measurableSet_le measurable_const (F.measurable_full_length hρ))
  have hTS : T⊆S := inter_subset_left
  have hET : E⊆T := fun l hl=>⟨hES hl,he l hl⟩
  calc
    _ ≤ μ S+θ*μ T := by gcongr
    _ = ∫⁻ l,1+T.indicator (fun _=>(θ:ℝ≥0∞)) l ∂(μ.restrict S) := by
      rw [lintegral_add_left measurable_const,lintegral_const,Measure.restrict_apply MeasurableSet.univ,
        univ_inter,one_mul,lintegral_indicator hT,setLIntegral_const,
        Measure.restrict_apply hT,inter_eq_left.mpr hTS]
    _ ≤ ∫⁻ l in S,L l ∂μ := by
      apply setLIntegral_mono' hS
      intro l hls
      by_cases ht : l∈T
      · rw [Set.indicator_of_mem ht]
        exact ht.2
      · simpa only [Set.indicator_of_notMem ht,add_zero] using hl l hls

/-- AL §§9.2 and 10.1: the bona fide measured flow implies the exact
threshold mass inequality. In particular θ=1 counts two visits;
a smaller positive θ counts additional excursion length. -/
theorem threshold_length_area [SFinite μ] {ρ : Y→ℝ≥0∞}
    (hρ : Measurable ρ) {S E : Set Λ} (hS : MeasurableSet S) (hES : E⊆S) {θ : ℝ≥0∞}
    (hl : ∀ l∈S,1≤F.len ρ l (Ioo 0 1))
    (he : ∀ l∈E,1+θ≤F.len ρ l (Ioo 0 1)) :
    (μ S+θ*μ E)^2≤μ S*(κ*∫⁻ y,ρ y^2 ∂A) :=
  (pow_le_pow_left' (F.threshold_mean_lower hρ hS hES hl he) 2).trans
    (F.variable_length_area hρ)

/-- Disjoint metric supports have no cross term in their real area.
This is the actual weighted metric used for excursion leaves, not an
assumed area budget for an unrelated metric. -/
theorem weighted_disjoint_metric_area {ρ σ : Y→ℝ≥0∞}
    (hρ : Measurable ρ) (hσ : Measurable σ) (θ : ℝ≥0∞)
    (hd : ∀ w,ρ w=0∨σ w=0) :
    (∫⁻ w,(ρ w+θ*σ w)^2 ∂A) =
      (∫⁻ w,ρ w^2 ∂A)+θ^2*∫⁻ w,σ w^2 ∂A := by
  have hp (w : Y) : (ρ w+θ*σ w)^2=ρ w^2+θ^2*σ w^2 := by
    rcases hd w with hh|hh
    · simp [hh,mul_pow]
    · simp [hh]
  simp_rw [hp]
  rw [lintegral_add_left (hρ.pow_const 2),lintegral_const_mul _ (hσ.pow_const 2)]

/-- Exact addition of metric lengths on every actual flow leaf. -/
theorem weighted_metric_length (ρ σ : Y→ℝ≥0∞) (hρ : Measurable ρ)
    (hσ : Measurable σ) (θ : ℝ≥0∞) (l : Λ) (J : Set ℝ) :
    F.len (fun w=>ρ w+θ*σ w) l J=F.len ρ l J+θ*F.len σ l J := by
  unfold len
  simp_rw [add_mul,mul_assoc]
  have hmρ : Measurable (fun y=>ρ (F.pos (l,y))*F.speed (l,y)) :=
    ((hρ.comp F.pos_meas).mul F.speed_meas).comp (measurable_const.prodMk measurable_id)
  have hmσ : Measurable (fun y=>σ (F.pos (l,y))*F.speed (l,y)) :=
    ((hσ.comp F.pos_meas).mul F.speed_meas).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_add_left hmρ,lintegral_const_mul _ hmσ]

/-- True AL10.1 excursion inequality, directly for the TWO
disjoint physical metrics and their actual lifted flow lengths. -/
theorem weighted_excursion_area [SFinite μ] {ρ σ : Y→ℝ≥0∞}
    (hρ : Measurable ρ) (hσ : Measurable σ) (θ : ℝ≥0∞)
    (hd : ∀ w,ρ w=0∨σ w=0) {S E : Set Λ} (hS : MeasurableSet S) (hES : E⊆S)
    (hl : ∀ l∈S,1≤F.len ρ l (Ioo 0 1))
    (he : ∀ l∈E,1≤F.len σ l (Ioo 0 1)) :
    (μ S+θ*μ E)^2 ≤ μ S *
      (κ*((∫⁻ w,ρ w^2 ∂A)+θ^2*∫⁻ w,σ w^2 ∂A)) := by
  have hm : Measurable (fun z=>ρ z+θ*σ z) := hρ.add (measurable_const.mul hσ)
  have hL (l : Λ) : F.len (fun w=>ρ w+θ*σ w) l (Ioo 0 1) =
      F.len ρ l (Ioo 0 1)+θ*F.len σ l (Ioo 0 1) :=
    F.weighted_metric_length ρ σ hρ hσ θ l _
  have h := F.threshold_length_area hm hS hES (θ:=θ)
    (fun l hls=>by rw [hL];exact (hl l hls).trans (le_add_right le_rfl))
    (fun l hle=>by rw [hL];exact add_le_add (hl l (hES hle)) (by
        calc
          θ=θ*1 := by simp
          _≤θ*F.len σ l (Ioo 0 1) := by gcongr;exact he l hle))
  rw [weighted_disjoint_metric_area (A:=A) hρ hσ θ hd] at h
  exact h

end GeneralMultibrot.FoliatedRectangleFlow.Flow
