/-
Exact finite-pole flux for independent simple and double coefficients.
The radial integrals and one-sided flux argument are reused from the verified
LevinFlux and LevinStrictFlux modules; the mixed coefficient version permits
genuine simple-only parabolic poles (β=0, γ≠0).
Adapted from Kaarel Kurik mandelbrot-mlc, MLC/QuadDiff.lean (Apache-2.0).
-/
module

public import GeneralMultibrot.LevinStrictFlux

@[expose] public section

open Set MeasureTheory Complex Filter Topology Function Metric
open scoped ENNReal Real

namespace GeneralMultibrot.LevinMixedFlux
open GeneralMultibrot.LevinFlux

/-- Partial fractions with independent double and simple coefficients. -/
noncomputable def mixedPf {ι : Type} [Fintype ι] (b γ β : ι→ℂ) (w : ℂ) : ℂ :=
  ∑ i,(β i/(w-b i)^2+γ i/(w-b i))

/-- The vanishing residue and first moment give the exact integrable decay O(|w|⁻³). -/
theorem mixedPf_isBigO {ι : Type} [Fintype ι] {b γ β : ι→ℂ}
    (h1 : ∑ i,γ i=0) (h2 : ∑ i,(β i+γ i*b i)=0) :
    mixedPf b γ β =O[Bornology.cobounded ℂ] fun w=>‖w‖^(-3:ℝ) := by
  have key : ∀ i,(fun w : ℂ=>(β i/(w-b i)^2+γ i/(w-b i))-
      γ i*(1/w)-(β i+γ i*b i)*(1/w^2)) =O[Bornology.cobounded ℂ]
        fun w=>‖w‖^(-3:ℝ) := by
    intro i
    have hW : ∀ᶠ w : ℂ in Bornology.cobounded ℂ,2*‖b i‖+1≤‖w‖ :=
      tendsto_norm_cobounded_atTop.eventually_ge_atTop _
    refine Asymptotics.IsBigO.of_bound
      (‖β i‖*(8*‖b i‖+4*‖b i‖^2)+2*‖γ i‖*‖b i‖^2) ?_
    filter_upwards [hW] with w hw
    have hb := norm_nonneg (b i)
    have hw0 : 0<‖w‖ := by linarith
    have hw1 : 1≤‖w‖ := by linarith
    have hd : ‖w‖/2≤‖w-b i‖ := by have := norm_sub_norm_le w (b i); linarith
    have hd0 : 0<‖w-b i‖ := by linarith
    have n1 : w≠0 := norm_pos_iff.1 hw0
    have n2 : w-b i≠0 := norm_pos_iff.1 hd0
    have he : β i/(w-b i)^2+γ i/(w-b i)-γ i*(1/w)-(β i+γ i*b i)*(1/w^2) =
      β i*(2*b i/(w*(w-b i)^2)-b i^2/(w^2*(w-b i)^2))+
        γ i*(b i^2/(w^2*(w-b i))) := by
      field_simp
      ring
    rw [he,Real.norm_of_nonneg (by positivity),show (-3:ℝ)= -((3:ℕ):ℝ) by norm_num,
      Real.rpow_neg hw0.le,Real.rpow_natCast]
    have i1 : ‖2*b i/(w*(w-b i)^2)‖≤8*‖b i‖*(‖w‖^3)⁻¹ := by
      rw [norm_div,norm_mul,norm_mul,norm_pow,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
      have : (‖w‖/2)^2≤‖w-b i‖^2 := by gcongr
      simp only [Complex.norm_ofNat]
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0≤8*‖b i‖*‖w‖)]
    have i2 : ‖b i^2/(w^2*(w-b i)^2)‖≤4*‖b i‖^2*(‖w‖^3)⁻¹ := by
      rw [norm_div,norm_mul,norm_pow,norm_pow,norm_pow,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
      have : (‖w‖/2)^2≤‖w-b i‖^2 := by gcongr
      have h3 : ‖w‖^3≤‖w‖^4 := pow_le_pow_right₀ hw1 (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0≤‖b i‖^2),
        mul_le_mul_of_nonneg_left this (by positivity : 0≤4*‖b i‖^2*‖w‖)]
    have i3 : ‖b i^2/(w^2*(w-b i))‖≤2*‖b i‖^2*(‖w‖^3)⁻¹ := by
      rw [norm_div,norm_mul,norm_pow,norm_pow,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hd (by positivity : 0≤2*‖b i‖^2*‖w‖^2)]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ ‖β i‖*(‖2*b i/(w*(w-b i)^2)‖+‖b i^2/(w^2*(w-b i)^2)‖)+
          ‖γ i‖*‖b i^2/(w^2*(w-b i))‖ := by
        rw [norm_mul,norm_mul]
        gcongr
        exact norm_sub_le _ _
      _ ≤ ‖β i‖*(8*‖b i‖*(‖w‖^3)⁻¹+4*‖b i‖^2*(‖w‖^3)⁻¹)+
          ‖γ i‖*(2*‖b i‖^2*(‖w‖^3)⁻¹) := by gcongr
      _ = _ := by ring
  have := Asymptotics.IsBigO.sum (s:=Finset.univ) (fun i _=>key i)
  refine this.congr_left fun w=>?_
  simp only [Finset.sum_apply,Finset.sum_sub_distrib,← Finset.sum_mul,h1,h2]
  simp [mixedPf]

structure MixedFluxData (ι : Type) [Fintype ι] where
  b : ι → ℂ
  γ : ι → ℂ
  β : ι → ℂ
  b_inj : Injective b
  res : ∑ i, γ i = 0
  moment : ∑ i, (β i + γ i * b i) = 0

namespace MixedFluxData
variable {ι : Type} [Fintype ι] (D : MixedFluxData ι)

noncomputable def Q : ℂ → ℂ := mixedPf D.b D.γ D.β

lemma measurable_Q : Measurable D.Q := by unfold Q mixedPf; fun_prop

lemma isBigO_Q : D.Q =O[Bornology.cobounded ℂ] fun z => ‖z‖ ^ (-3 : ℝ) :=
  mixedPf_isBigO D.res D.moment

lemma ae_good : ∀ᵐ z : ℂ, z ∉ range D.b :=
  (finite_range D.b).countable.ae_notMem volume

/-- `|Q|` minus its singular part. -/
noncomputable def err (ρ : ℝ) (x : ℂ) : ℝ :=
  ‖D.Q x‖ - ∑ i, ‖D.β i‖ * (Metric.ball (D.b i) ρ).indicator (fun x => 1 / ‖x - D.b i‖ ^ 2) x

lemma integrable_err {ρ : ℝ} (hρ : 0 < ρ) (h1 : ∀ i j, i ≠ j → 2 * ρ ≤ dist (D.b i) (D.b j)) :
    Integrable (D.err ρ) := by
  classical
  set T : ι → ℂ → ℂ := fun j x => D.β j / (x - D.b j) ^ 2 + D.γ j / (x - D.b j)
  set M : ℝ := ∑ j, (‖D.β j‖ / ρ ^ 2 + ‖D.γ j‖ / ρ)
  have hM : 0 ≤ M := by positivity
  have hT : ∀ j x, ρ ≤ ‖x - D.b j‖ → ‖T j x‖ ≤ ‖D.β j‖ / ρ ^ 2 + ‖D.γ j‖ / ρ := by
    intro j x hx
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_div, norm_pow]
    gcongr
  obtain ⟨C, hC⟩ := D.isBigO_Q.bound
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x : ℂ, R ≤ ‖x‖ → ‖D.Q x‖ ≤ C * ‖‖x‖ ^ (-3 : ℝ)‖ := by
    obtain ⟨R, -, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1 hC
    exact ⟨R + 1, fun x hx => hR (by simp; linarith)⟩
  set K' : ℝ := |C| * 8 + M * (1 + max R 1) ^ 3
  set K : ι → ℝ := fun i => ‖D.γ i‖ + M * ρ
  have hK : ∀ i, 0 ≤ K i := fun i => by positivity
  set G : ℂ → ℝ := fun x => ∑ i, K i * (Metric.ball (D.b i) ρ).indicator (fun x => 1 / ‖x - D.b i‖) x
    + K' * (1 + ‖x‖) ^ (-3 : ℝ)
  have hG : Integrable G := by
    refine (integrable_finsetSum _ fun i _ => (integrable_inv_norm _ _).const_mul _).add ?_
    exact (integrable_one_add_norm (by simp; norm_num)).const_mul _
  have hmeas : Measurable (D.err ρ) := by
    refine D.measurable_Q.norm.sub (Finset.measurable_sum _ fun i _ => ?_)
    exact (Measurable.indicator (by fun_prop) measurableSet_ball).const_mul _
  refine hG.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [D.ae_good] with x hx
  have hind : ∀ i, 0 ≤ (Metric.ball (D.b i) ρ).indicator (fun x => 1 / ‖x - D.b i‖) x :=
    fun i => indicator_nonneg (fun _ _ => by positivity) _
  have hx1 : (0 : ℝ) < 1 + ‖x‖ := by positivity
  by_cases h : ∃ i, x ∈ Metric.ball (D.b i) ρ
  · obtain ⟨i, hi⟩ := h
    have hxi : ‖x - D.b i‖ < ρ := mem_ball_iff_norm.1 hi
    have hx0 : 0 < ‖x - D.b i‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hx ⟨i, h.symm⟩)
    have hfar : ∀ j, j ≠ i → ρ ≤ ‖x - D.b j‖ := by
      intro j hj
      have a1 := h1 j i hj
      have a2 := dist_triangle (D.b j) x (D.b i)
      rw [dist_comm (D.b j) x, dist_eq_norm x, dist_eq_norm x] at a2
      linarith
    have hs : ∑ j, ‖D.β j‖ * (Metric.ball (D.b j) ρ).indicator (fun x => 1 / ‖x - D.b j‖ ^ 2) x
        = ‖D.β i / (x - D.b i) ^ 2‖ := by
      rw [Finset.sum_eq_single i, indicator_of_mem hi, norm_div, norm_pow, mul_one_div]
      · intro j _ hj
        rw [indicator_of_notMem, mul_zero]
        rw [mem_ball_iff_norm]; exact not_lt.2 (hfar j hj)
      · simp
    have hQ : D.Q x - D.β i / (x - D.b i) ^ 2 = D.γ i / (x - D.b i) +
        ∑ j ∈ Finset.univ.erase i, T j x := by
      have : D.Q x = T i x + ∑ j ∈ Finset.univ.erase i, T j x :=
        (Finset.add_sum_erase _ (fun j => T j x) (Finset.mem_univ i)).symm
      rw [this]; simp only [T]; ring
    have hrest : ‖∑ j ∈ Finset.univ.erase i, T j x‖ ≤ M := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj =>
        hT j x (hfar j (Finset.ne_of_mem_erase hj))).trans ?_)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun j _ _ => by positivity
    calc ‖D.err ρ x‖ = |‖D.Q x‖ - ‖D.β i / (x - D.b i) ^ 2‖| := by rw [err, hs, Real.norm_eq_abs]
      _ ≤ ‖D.Q x - D.β i / (x - D.b i) ^ 2‖ := abs_norm_sub_norm_le _ _
      _ ≤ ‖D.γ i‖ / ‖x - D.b i‖ + M := by
        rw [hQ]; exact (norm_add_le _ _).trans (by rw [norm_div]; gcongr)
      _ ≤ K i * (1 / ‖x - D.b i‖) := by
        have : M ≤ M * ρ / ‖x - D.b i‖ := by
          rw [le_div_iff₀ hx0]; gcongr
        simp only [K]; rw [mul_one_div, add_div]; gcongr
      _ = K i * (Metric.ball (D.b i) ρ).indicator (fun x => 1 / ‖x - D.b i‖) x := by
        rw [indicator_of_mem hi]
      _ ≤ ∑ i, K i * (Metric.ball (D.b i) ρ).indicator (fun x => 1 / ‖x - D.b i‖) x :=
        Finset.single_le_sum (f := fun i => K i * (Metric.ball (D.b i) ρ).indicator
          (fun x => 1 / ‖x - D.b i‖) x) (fun j _ => mul_nonneg (hK j) (hind j)) (Finset.mem_univ i)
      _ ≤ G x := le_add_of_nonneg_right (by positivity)
  · push Not at h
    have hs : ∑ j, ‖D.β j‖ * (Metric.ball (D.b j) ρ).indicator (fun x => 1 / ‖x - D.b j‖ ^ 2) x = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [indicator_of_notMem (h j), mul_zero]
    have hfar : ∀ j, ρ ≤ ‖x - D.b j‖ := fun j => not_lt.1 fun h' => h j (mem_ball_iff_norm.2 h')
    have : ‖D.err ρ x‖ ≤ K' * (1 + ‖x‖) ^ (-3 : ℝ) := by
      rw [err, hs, sub_zero, norm_norm, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hx1.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      by_cases hxR : max R 1 ≤ ‖x‖
      · have a1 := hR x ((le_max_left _ _).trans hxR)
        have a0 : 1 ≤ ‖x‖ := (le_max_right _ _).trans hxR
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg x),
          Real.rpow_natCast, Real.norm_of_nonneg (by positivity)] at a1
        have a2 : ‖D.Q x‖ * ‖x‖ ^ 3 ≤ |C| := by
          have : C * (‖x‖ ^ 3)⁻¹ * ‖x‖ ^ 3 = C := by field_simp
          exact ((mul_le_mul_of_nonneg_right a1 (by positivity)).trans this.le).trans (le_abs_self C)
        have a3 : (1 + ‖x‖) ^ 3 ≤ 8 * ‖x‖ ^ 3 := by
          calc (1 + ‖x‖) ^ 3 ≤ (2 * ‖x‖) ^ 3 := by gcongr; linarith
            _ = _ := by ring
        calc ‖D.Q x‖ * (1 + ‖x‖) ^ 3 ≤ ‖D.Q x‖ * (8 * ‖x‖ ^ 3) := by gcongr
          _ ≤ |C| * 8 := by linarith
          _ ≤ K' := le_add_of_nonneg_right (by positivity)
      · push Not at hxR
        have a1 : ‖D.Q x‖ ≤ M := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hT j x (hfar j))
        calc ‖D.Q x‖ * (1 + ‖x‖) ^ 3 ≤ M * (1 + max R 1) ^ 3 := by gcongr
          _ ≤ K' := le_add_of_nonneg_left (by positivity)
    refine this.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => mul_nonneg (hK i) (hind i)))

/-- Mass of `|Q|` off a set that is a small round ball near every pole. -/
lemma mass {ρ : ℝ} (hρ : 0 < ρ) (h1 : ∀ i j, i ≠ j → 2 * ρ ≤ dist (D.b i) (D.b j))
    {A : Set ℂ} {s : ι → ℝ} (hs : ∀ i, 0 < s i) (hs' : ∀ i, s i ≤ ρ)
    (h : ∀ i, Metric.ball (D.b i) ρ ∩ A = Metric.ball (D.b i) (s i)) :
    IntegrableOn (fun x => ‖D.Q x‖) Aᶜ ∧ ∫ x in Aᶜ, ‖D.Q x‖ =
      (∫ x in Aᶜ, D.err ρ x) + ∑ i, ‖D.β i‖ * (2 * π * Real.log (ρ / s i)) := by
  have hint : IntegrableOn (D.err ρ) Aᶜ := (D.integrable_err hρ h1).integrableOn
  have hset : ∀ i, Aᶜ ∩ Metric.ball (D.b i) ρ = Metric.ball (D.b i) ρ \ Metric.ball (D.b i) (s i) := by
    intro i; rw [← h i]; ext x; simp; tauto
  have hv : ∀ i, IntegrableOn (fun x => ‖D.β i‖ * (Metric.ball (D.b i) ρ).indicator
      (fun x => 1 / ‖x - D.b i‖ ^ 2) x) Aᶜ := by
    intro i
    refine Integrable.const_mul ?_ _
    rw [integrable_indicator_iff measurableSet_ball, IntegrableOn,
      Measure.restrict_restrict measurableSet_ball, inter_comm, hset]
    exact (annulus _ (hs i) (hs' i)).1
  have e : (fun x => ‖D.Q x‖) = fun x => D.err ρ x + ∑ i, ‖D.β i‖ *
      (Metric.ball (D.b i) ρ).indicator (fun x => 1 / ‖x - D.b i‖ ^ 2) x := by
    funext x; simp [err]
  rw [e]
  refine ⟨hint.add (integrable_finsetSum Finset.univ fun i _ => hv i), ?_⟩
  rw [integral_add hint (integrable_finsetSum Finset.univ fun i _ => hv i), integral_finsetSum Finset.univ fun i _ => hv i]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [integral_const_mul, setIntegral_indicator measurableSet_ball, hset, (annulus _ (hs i) (hs' i)).2]

end MixedFluxData
namespace MixedFluxData
variable {ι : Type} [Fintype ι] (D : MixedFluxData ι)

noncomputable def removed (r : ι → ℝ) : Set ℂ := ⋃ i, ball (D.b i) (r i)

theorem removed_measurable (r : ι → ℝ) : MeasurableSet (D.removed r) :=
  MeasurableSet.iUnion fun _ => measurableSet_ball

theorem exists_sep : ∃ ρ : ℝ, 0<ρ ∧ ∀ i j, i≠j → 2*ρ ≤ dist (D.b i) (D.b j) := by
  have h2 : ∀ d : ℝ, 0 < d → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 2 * ρ ≤ d := fun d hd => by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hd)] with ρ h
    linarith [h.2]
  have e : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 2 * ρ ≤ dist (D.b i) (D.b j) :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun hij =>
      h2 _ (dist_pos.2 (D.b_inj.ne hij))
  obtain ⟨ρ,h,hr⟩ := (e.and self_mem_nhdsWithin).exists
  exact ⟨ρ,hr,h⟩


end MixedFluxData

namespace MixedFluxData
variable {ι : Type} [Fintype ι] (D : MixedFluxData ι)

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


end MixedFluxData
end GeneralMultibrot.LevinMixedFlux
