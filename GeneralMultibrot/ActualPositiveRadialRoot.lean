/- Uniform radial anchor for the physical degree-d multiplier chart.
The center-disc variable is r=(1−ε)^(1/(d−1)), not µ itself. -/
module
public import GeneralMultibrot.ActualMultiplierContinuousPatch
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualPositiveRadialRoot
set_option maxHeartbeats 600000

theorem uniform_positive_radial_root {d:ℕ} (hd:2≤d) {s:ℝ} (hs:0<s) :
    ∃ η:ℝ,0<η ∧ η≤1/2 ∧ ∀ ε:ℝ,0<ε→ε<η→
      let r := (1-ε)^((1:ℝ)/((d-1:ℕ):ℝ))
      0<r ∧ r<1 ∧ (r:ℂ)∈ball 1 s ∧ (r:ℂ)^(d-1)=((1-ε):ℝ) := by
  have hD : (0:ℝ)<((d-1:ℕ):ℝ) := by exact_mod_cast (show 0<d-1 by omega)
  let t : ℝ := 1/((d-1:ℕ):ℝ)
  have ht : 0<t := one_div_pos.mpr hD
  let ζ : ℝ→ℝ := fun ε=>(1-ε)^t
  have hζ : Continuous ζ := (Real.continuous_rpow_const ht.le).comp (continuous_const.sub continuous_id)
  have hζ0 : ζ 0=1 := by simp [ζ]
  have hnear : ∀ᶠ ε in 𝓝 (0:ℝ),ζ ε∈ball (1:ℝ) s := by
    have h := hζ.continuousAt.eventually (ball_mem_nhds (ζ 0) hs)
    simpa [hζ0] using h
  obtain ⟨ρ,hρ,hρζ⟩ := Metric.mem_nhds_iff.1 (show {ε:ℝ|ζ ε∈ball 1 s}∈𝓝 (0:ℝ) from hnear)
  let η := min ρ (1/2:ℝ)
  have hη : 0<η := lt_min hρ (by norm_num)
  refine ⟨η,hη,min_le_right _ _,?_⟩
  intro ε hε hεη
  dsimp only
  change 0<ζ ε ∧ ζ ε<1 ∧ (ζ ε:ℂ)∈ball 1 s ∧ (ζ ε:ℂ)^(d-1)=((1-ε):ℝ)
  have hε1 : ε<1 := hεη.trans_le ((min_le_right _ _).trans (by norm_num))
  have hbase : 0<1-ε := by linarith
  have hζpos : 0<ζ ε := Real.rpow_pos_of_pos hbase _
  have hζ1 : ζ ε<1 := Real.rpow_lt_one hbase.le (by linarith) ht
  have hερ : ε∈ball (0:ℝ) ρ := by
    rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_pos hε]
    exact hεη.trans_le (min_le_left _ _)
  have hrS : ζ ε∈ball (1:ℝ) s := hρζ hερ
  have hrSC : (ζ ε:ℂ)∈ball (1:ℂ) s := by
    rw [mem_ball_iff_norm,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real]
    exact mem_ball_iff_norm.1 hrS
  have he : (ζ ε)^(d-1)=1-ε := by
    dsimp [ζ]
    rw [←Real.rpow_natCast,←Real.rpow_mul hbase.le]
    unfold t
    rw [div_mul_cancel₀ (1:ℝ) hD.ne',Real.rpow_one]
  refine ⟨hζpos,hζ1,hrSC,?_⟩
  exact_mod_cast he

theorem actual_uniform_positive_radial_identity {d:ℕ} (hd:2≤d) {s:ℝ} (hs:0<s) :
    ∃ η:ℝ,0<η ∧ η≤1/2 ∧ ∀ P A:ℂ→ℂ,
      EqOn (fun ζ:ℂ=>P (ζ^(d-1))) A (ball 1 s∩ball 0 1)→
      ∀ ε:ℝ,0<ε→ε<η→
      let r := (1-ε)^((1:ℝ)/((d-1:ℕ):ℝ))
      0<r ∧ r<1 ∧ P (1-(ε:ℂ))=A (r:ℂ) := by
  obtain ⟨η,hη,hηh,H⟩ := uniform_positive_radial_root hd hs
  refine ⟨η,hη,hηh,?_⟩
  intro P A hEq ε hε hεη r
  obtain ⟨hr,hr1,hrS,he⟩ := H ε hε hεη
  refine ⟨hr,hr1,?_⟩
  have hrD : (r:ℂ)∈ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_real,Real.norm_of_nonneg hr.le]
    exact hr1
  have h := hEq ⟨hrS,hrD⟩
  change P ((r:ℂ)^(d-1))=A (r:ℂ) at h
  rw [he] at h
  simpa using h

end GeneralMultibrot.ActualPositiveRadialRoot
