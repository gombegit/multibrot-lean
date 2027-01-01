module
public import GeneralMultibrot.LevinFluxOneSided

@[expose] public section

/-! A uniform strictly positive defect yields a strictly positive logarithmic
expansion sum via the one-sided flux estimate; all finite pole computations
use the actual rational differential, without new measure premises beyond
the displayed mass gap. -/

open Set Filter Topology Metric Complex MeasureTheory Function
open scoped Real ENNReal

namespace GeneralMultibrot.LevinFlux.FluxData
variable {ι : Type} [Fintype ι] (D : FluxData ι)

/-- The one-sided mass comparison on the complement of the small pole balls
forces a nonnegative weighted logarithmic expansion sum, for any allowed
local Lipschitz constants. -/
theorem log_sum_lower_of_mass_gap {F : ℂ → ℂ} (σ : ι → ι)
    (hstep : ∀ i,F (D.b i)=D.b (σ i)) {M : ι → ℝ}
    (hM : ∀ i,0<M i)
    (hlocal : ∀ i,∃ r>0,∀ z∈ball (D.b i) r,‖F z-F (D.b i)‖≤M i*‖z-D.b i‖)
    {δ : ℝ} (hcmp : ∀ᶠ t : ℝ in 𝓝[>] 0,
       δ + (∫ z in (D.removed (fun _ => t))ᶜ, ‖D.Q z‖) ≤
       ∫ z in (F ⁻¹' D.removed (fun _ => t))ᶜ, ‖D.Q z‖) :
    δ ≤ 2*π*∑ i,‖D.β i‖ * Real.log (M i) := by
  obtain ⟨ρ,hρ,hsep⟩ := D.exists_sep
  choose r hr hbound using hlocal
  let A : ℝ → Set ℂ := fun t => D.removed (fun _ => t)
  let B : ℝ → Set ℂ := fun t => D.removed (fun i => t/M i)
  have l0 : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have lB : ∀ i,Tendsto (fun t => t/M i) (𝓝[>] 0) (𝓝 0) := fun i => by
    simpa using l0.div_const (M i)
  have CA : AECover volume (𝓝[>] (0:ℝ)) fun t => (A t)ᶜ :=
    aecover_balls D.b fun _ => l0
  have CB : AECover volume (𝓝[>] (0:ℝ)) fun t => (B t)ᶜ :=
    aecover_balls D.b lB
  have he := D.integrable_err hρ hsep
  have iA := CA.integral_tendsto_of_countably_generated he
  have iB := CB.integral_tendsto_of_countably_generated he
  have hgood : ∀ᶠ t in 𝓝[>] 0, 0<t ∧ t≤ρ ∧
      (∀ i,t/M i≤ρ) ∧ ∀ i,t/M i≤r i := by
    exact (show ∀ᶠ t : ℝ in 𝓝[>] 0,0<t from self_mem_nhdsWithin).and ((l0.eventually_le_const hρ).and
      ((eventually_all.2 fun i => (lB i).eventually_le_const hρ).and
      (eventually_all.2 fun i => (lB i).eventually_le_const (hr i))))
  have hinner : ∀ t>0,(∀ i,t/M i≤r i) → B t ⊆ F ⁻¹' A t := by
    intro t ht hsmall z hz
    obtain ⟨i,hi⟩ := mem_iUnion.1 hz
    have hi' : ‖z-D.b i‖<t/M i := mem_ball_iff_norm.1 hi
    have hloc := hbound i z (mem_ball_iff_norm.2 (hi'.trans_le (hsmall i)))
    apply mem_iUnion.2
    refine ⟨σ i,mem_ball_iff_norm.2 ?_⟩
    rw [← hstep]
    calc
      ‖F z-F (D.b i)‖ ≤ M i*‖z-D.b i‖ := hloc
      _ < t := by
        have h := (lt_div_iff₀ (hM i)).1 hi'
        simpa [mul_comm] using h
  have hlog : ∀ i t,0<t → Real.log (ρ/(t/M i))-Real.log (ρ/t) = Real.log (M i) := by
    intro i t ht
    rw [← Real.log_div (div_pos hρ (div_pos ht (hM i))).ne' (div_pos hρ ht).ne']
    congr 1; field_simp [(hM i).ne',ht.ne',hρ.ne']
  have hbound_mass : ∀ᶠ t : ℝ in 𝓝[>] 0,
      δ ≤ ((∫ z in (B t)ᶜ,D.err ρ z)-(∫ z in (A t)ᶜ,D.err ρ z))+
        2*π*∑ i,‖D.β i‖*Real.log (M i) := by
    filter_upwards [hgood,hcmp] with t ⟨ht,hA,hB,hsmall⟩ hmass
    have MA := D.mass hρ hsep (A:=A t) (s:=fun _ => t) (fun _ => ht) (fun _ => hA)
      (fun i => inter_balls D.b (fun _ => t) i (fun _ => hA) fun j hj => hsep i j hj.symm)
    have MB := D.mass hρ hsep (A:=B t) (s:=fun i => t/M i) (fun i => div_pos ht (hM i)) hB
      (fun i => inter_balls D.b (fun i => t/M i) i hB fun j hj => hsep i j hj.symm)
    have hpre := compl_subset_compl.2 (hinner t ht hsmall)
    have hmono := setIntegral_mono_set MB.1 (.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall hpre : _)
    have h := hmass.trans hmono
    change δ + (∫ z in (A t)ᶜ, ‖D.Q z‖) ≤ ∫ z in (B t)ᶜ, ‖D.Q z‖ at h
    rw [MA.2,MB.2] at h
    have eq : (∑ i,‖D.β i‖*(2*π*Real.log (ρ/(t/M i))))-
        (∑ i,‖D.β i‖*(2*π*Real.log (ρ/t))) =
          2*π*∑ i,‖D.β i‖*Real.log (M i) := by
      rw [← Finset.sum_sub_distrib,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hlog i t ht]
      ring
    linarith
  have hlim : Tendsto (fun t => ((∫ z in (B t)ᶜ,D.err ρ z)-(∫ z in (A t)ᶜ,D.err ρ z))+
        2*π*∑ i,‖D.β i‖*Real.log (M i)) (𝓝[>] 0)
      (𝓝 (2*π*∑ i,‖D.β i‖*Real.log (M i))) := by
    simpa using (iB.sub iA).add_const (2*π*∑ i,‖D.β i‖*Real.log (M i))
  have hresult := ge_of_tendsto hlim hbound_mass
  exact hresult

/-- Passing the local Lipschitz constants down to the true derivatives
gives the exact one-sided logarithmic obstruction. -/
theorem log_derivative_sum_lower_of_mass_gap {F : ℂ → ℂ} (σ : ι → ι)
    (hstep : ∀ i,F (D.b i)=D.b (σ i)) {df : ι → ℂ}
    (hdf : ∀ i,HasDerivAt F (df i) (D.b i)) (hne : ∀ i,df i≠0)
    {δ : ℝ} (hcmp : ∀ᶠ t : ℝ in 𝓝[>] 0,
       δ + (∫ z in (D.removed (fun _ => t))ᶜ, ‖D.Q z‖) ≤
        ∫ z in (F ⁻¹' D.removed (fun _ => t))ᶜ, ‖D.Q z‖) :
    δ ≤ 2*π*∑ i,‖D.β i‖ * Real.log ‖df i‖ := by
  have l : Tendsto (fun ε : ℝ => ∑ i,‖D.β i‖*Real.log (‖df i‖+ε)) (𝓝[>] 0)
      (𝓝 (∑ i,‖D.β i‖*Real.log ‖df i‖)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have h : Tendsto (fun ε : ℝ => ‖df i‖+ε) (𝓝[>] 0) (𝓝 ‖df i‖) := by
      simpa using (show Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_add ‖df i‖
    exact (h.log (norm_ne_zero_iff.mpr (hne i))).const_mul _
  apply ge_of_tendsto (l.const_mul (2*π))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  exact D.log_sum_lower_of_mass_gap σ hstep (fun i => add_pos_of_nonneg_of_pos (norm_nonneg _) hε')
    (fun i => local_lipschitz_of_hasDerivAt (hdf i) (by linarith)) hcmp

end GeneralMultibrot.LevinFlux.FluxData
