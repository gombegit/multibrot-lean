/- Copyright (c) 2026 Kaarel Kurik and contributors, Apache-2.0.
Actual sector radial estimate, [Jas26b, Lem 9.3(a,b)]. The physical
adjacent-sector property is established by UnboundedLiftSectorTopology. -/
module
public import GeneralMultibrot.UnboundedCenterArmCone
public import GeneralMultibrot.UnboundedLiftSectorTopology
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot.UnboundedCenterGeometry GeneralMultibrot.UnboundedCenterGeometry.Data
open GeneralMultibrot.UnboundedActualCenterAreaStep (pt)
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
namespace GeneralMultibrot.UnboundedActualSectorBound
set_option maxHeartbeats 1800000
variable [Deg:CuspDegree]
variable {C:ℝ}

def InSector (D : Data C) (H : CuspData D) (i : ℤ) (u : ℂ) : Prop := ∃ r : ℝ, 1 ≤ r ∧
  ((∃ i', (i' = i ∨ i' = i + 1 * D.h ∨ i' = i + (-1) * D.h) ∧ ∃ s : ℝ, 0 < s ∧ r * u = pt (D.η i') (D.y i') (H.τ i') s) ∨
    ∃ θ : ℝ, D.t i (-1) ≤ θ ∧ θ ≤ D.t i 1 ∧ r * u = exp (θ * Complex.I))

/-- (9.1) for points of a sector -/
theorem sector_bound (hC : 1 ≤ C) : ∃ A : ℝ, 1 ≤ A ∧ ∀ (D : Data C) (H : CuspData D),
    (∀ i s,0<s→D.R i (pt (D.η i) (D.y i) (H.τ i) s)=pt (D.η i) (D.y i) (H.τ i) (s/(Deg.d:ℝ)))→
    ∀ (i : ℤ) (u : ℂ), ‖u‖ < 1 → InSector D H i u →
    ‖u - D.η i‖ ≤ A * (1 / D.k + (1 - ‖u‖)) := by
  obtain ⟨C₈, hC₈, h68⟩ := Data.lemma_6_8 hC
  obtain ⟨K, hK, h69⟩ := Data.uniform_arm_cone hC
  refine ⟨C₈ + K + 1, by linarith, fun D H hRet i u hu h => ?_⟩
  have hk := D.k_pos
  obtain ⟨h1, -, -⟩ := h68 D H
  have hgap1 : D.t i 1 - D.t i 0 ≤ C₈ / D.k := by simpa using (h1 i 0).2
  have hgap2 : D.t i 0 - D.t i (-1) ≤ C₈ / D.k := by simpa using (h1 i (-1)).2
  have hη0 : D.η i = exp (D.t i 0 * Complex.I) := by simpa using D.t_eq i 0
  have hm1 := D.t_mono i (show (-1 : ℤ) < 0 by norm_num)
  have hm2 := D.t_mono i (show (0 : ℤ) < 1 by norm_num)
  have hC8k : 0 ≤ C₈ / D.k := by positivity
  have hd : 0 ≤ 1 - ‖u‖ := by linarith
  have hfin : ∀ x, x ≤ (1 - ‖u‖) + K * (1 - ‖u‖) + C₈ / D.k → x ≤ (C₈ + K + 1) * (1 / D.k + (1 - ‖u‖)) := fun x hx => by
    refine hx.trans ?_
    have h2 : 0 ≤ (K + 1) * (1 / (D.k : ℝ)) := by positivity
    have h3 : 0 ≤ C₈ * (1 - ‖u‖) := by positivity
    rw [show C₈ / D.k = C₈ * (1 / (D.k : ℝ)) by ring]; nlinarith
  apply hfin
  obtain ⟨r, hr, h⟩ := h
  have hru : ‖u - r * u‖ = ‖(r : ℂ) * u‖ - ‖u‖ := by
    rw [show u - r * u = -(((r - 1 : ℝ) : ℂ) * u) by push_cast; ring, norm_neg, norm_mul, norm_mul, norm_real, norm_real,
      Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]; ring
  rcases h with ⟨i', hi', s, hs, h⟩ | ⟨θ, hθ1, hθ2, h⟩
  · have h2 := h69 D H hRet i' s hs
    have h3 := pt_lt D H i' hs
    have h4 : ‖D.η i' - D.η i‖ ≤ C₈ / D.k := by
      rcases hi' with rfl | rfl | rfl
      · simpa using hC8k
      · rw [show D.η (i + 1 * D.h) = exp (D.t i 1 * Complex.I) from D.t_eq i 1, hη0]
        refine (Data.chord_le_arc _ _).trans ?_
        rw [abs_sub_comm, abs_of_pos (by linarith)]; exact hgap1
      · rw [show D.η (i + (-1) * D.h) = exp (D.t i (-1) * Complex.I) from D.t_eq i (-1), hη0]
        refine (Data.chord_le_arc _ _).trans ?_
        rw [abs_of_pos (by linarith)]; exact hgap2
    have h5 : ‖u‖ ≤ ‖pt (D.η i') (D.y i') (H.τ i') s‖ := by
      rw [← h, norm_mul, norm_real, Real.norm_of_nonneg (by linarith)]; exact le_mul_of_one_le_left (norm_nonneg _) hr
    rw [h] at hru
    have e : u - D.η i = (u - pt (D.η i') (D.y i') (H.τ i') s) + (pt (D.η i') (D.y i') (H.τ i') s - D.η i') + (D.η i' - D.η i) := by ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (by linarith) (h2.trans ?_))) h4)
    gcongr
  · rw [h, norm_exp_ofReal_mul_I] at hru
    have e : u - D.η i = (u - exp (θ * Complex.I)) + (exp (θ * Complex.I) - D.η i) := by ring
    rw [e]
    have h2 : ‖exp (θ * Complex.I) - D.η i‖ ≤ C₈ / D.k := by
      rw [hη0]; refine (Data.chord_le_arc _ _).trans ?_
      rw [abs_le]; constructor <;> linarith
    have h3 : 0 ≤ K * (1 - ‖u‖) := by positivity
    linarith [norm_add_le (u - exp (θ * Complex.I)) (exp (θ * Complex.I) - D.η i)]


end GeneralMultibrot.UnboundedActualSectorBound
