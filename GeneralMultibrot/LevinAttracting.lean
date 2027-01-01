module

public import GeneralMultibrot.LevinPushforward
public import GeneralMultibrot.LevinFluxOneSided
public import GeneralMultibrot.LevinMeasure

@[expose] public section

/-! The actual degree-d attracting-cycle Levin algebra connects to the
finite-pole one-sided flux contradiction. The only measure interface in
the intermediate theorem is the change-of-variables mass comparison,
which is being formalized independently. -/

open Set Filter Topology Metric Complex MeasureTheory Function
open scoped Real ENNReal BigOperators

namespace GeneralMultibrot.Levin
open GeneralMultibrot.LevinFlux

variable {d p : ℕ} {c z : ℂ}

theorem orbitPoint_fin_injective (hz : ExactPeriodicPoint d c z p) :
    Injective (fun i : Fin p => orbitPoint d c z i) := by
  intro i j h
  apply Fin.ext
  have hinj := Function.iterate_injOn_Iio_minimalPeriod (f:=criticalIter d c) (x:=z)
  rw [hz.2] at hinj
  exact hinj i.isLt j.isLt h

/-- Convert the actual cyclic differential into the verified normalized
finite-pole data. This is not a new hypothesis. -/
noncomputable def InvariantCycleData.fluxData (A : InvariantCycleData d p c z)
    (hz : ExactPeriodicPoint d c z p) : FluxData (Fin p) where
  b := fun i => orbitPoint d c z i
  a := fun i => poleCoeff d c z A.initialCoeff i
  β := fun _ => 1
  b_inj := orbitPoint_fin_injective hz
  res := by simpa only [one_mul,Fin.sum_univ_eq_sum_range] using A.residueSum
  moment := by
    simp only [one_mul]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => 1 + poleCoeff d c z A.initialCoeff i * orbitPoint d c z i)]
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    rw [show (∑ i∈Finset.range p,poleCoeff d c z A.initialCoeff i * orbitPoint d c z i) =
        ∑ i∈Finset.range p,orbitPoint d c z i * poleCoeff d c z A.initialCoeff i from
      Finset.sum_congr rfl fun i _ => mul_comm _ _, A.momentSum,add_neg_cancel]

theorem InvariantCycleData.flux_Q_eq (A : InvariantCycleData d p c z)
    (hz : ExactPeriodicPoint d c z p) :
    (A.fluxData hz).Q = cycleQ d p c z A.initialCoeff := by
  funext w
  simp only [FluxData.Q,pf,InvariantCycleData.fluxData,cycleQ,one_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => 1/(w-orbitPoint d c z i)^2 + poleCoeff d c z A.initialCoeff i/(w-orbitPoint d c z i))]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- The actual successor permutation on the marked points of the orbit. -/
def cycleNext (hz : ExactPeriodicPoint d c z p) (i : Fin p) : Fin p :=
  if h : i.val+1<p then ⟨i.val+1,h⟩ else ⟨0,hz.1⟩

theorem cycleNext_step (hz : ExactPeriodicPoint d c z p) (i : Fin p) :
    criticalIter d c (orbitPoint d c z i) = orbitPoint d c z (cycleNext hz i) := by
  unfold criticalIter
  rw [← orbitPoint_succ]
  unfold cycleNext
  split_ifs with h
  · rfl
  · have he : i.val+1=p := by omega
    simp only [he,orbitPoint_zero]
    exact hz.periodic.2

theorem invariant_cycle_impossible_of_mass_comparison (hd : 2 ≤ d)
    (hz : ExactPeriodicPoint d c z p) (hm : ‖cycleMultiplier d c z p‖<1)
    (hm0 : cycleMultiplier d c z p ≠ 0) (A : InvariantCycleData d p c z)
    (hcmp : let D := A.fluxData hz
      ; ∀ᶠ t : ℝ in 𝓝[>] 0,
        (∫ w in (D.removed (fun _ => t))ᶜ,‖D.Q w‖) ≤
          ∫ w in ((criticalIter d c) ⁻¹' D.removed (fun _ => t))ᶜ,‖D.Q w‖) :
    False := by
  let D := A.fluxData hz
  let df : Fin p → ℂ := fun i => factor d (orbitPoint d c z i)
  have hd0 : ∀ i : Fin p, df i ≠ 0 := by
    intro i
    apply factor_ne_zero hd
    intro he
    exact hm0 ((cycleMultiplier_eq_zero_iff hd c z p).2 ⟨i,i.isLt,he⟩)
  have hu := D.log_derivative_sum_nonneg (cycleNext hz) (cycleNext_step hz)
    (fun i => hasDerivAt_criticalIter d c (orbitPoint d c z i)) hd0 hcmp
  have hlog : ∑ i : Fin p, Real.log ‖df i‖ = Real.log ‖cycleMultiplier d c z p‖ := by
    change ∑ i : Fin p, Real.log ‖factor d (orbitPoint d c z i)‖ = _
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => Real.log ‖factor d (orbitPoint d c z i)‖)]
    rw [← Real.log_prod (fun i hi => norm_ne_zero_iff.mpr (hd0 ⟨i,Finset.mem_range.1 hi⟩))]
    rw [cycleMultiplier,Complex.norm_prod]
    rfl
  have hsum : 0 ≤ ∑ i : Fin p, Real.log ‖df i‖ := by
    simpa only [D,InvariantCycleData.fluxData,norm_one,one_mul,df,factor] using hu
  rw [hlog] at hsum
  exact not_le_of_gt (Real.log_neg (norm_pos_iff.mpr hm0) hm) hsum


/-- The mass-comparison premise is now supplied by the actual d inverse
branches and their Jacobians. No surgery or invariant-line-field theorem
is needed to rule out an off-center critical point inside a hyperbolic
component. -/
theorem invariant_cycle_mass_comparison (hd : 2≤d)
    (hz : ExactPeriodicPoint d c z p) (A : InvariantCycleData d p c z) :
    let D := A.fluxData hz
    ; ∀ᶠ t : ℝ in 𝓝[>] 0,
        (∫ w in (D.removed (fun _ => t))ᶜ,‖D.Q w‖) ≤
          ∫ w in ((criticalIter d c) ⁻¹' D.removed (fun _ => t))ᶜ,‖D.Q w‖ := by
  let D := A.fluxData hz
  let F := criticalIter d c
  let df : Fin p → ℂ := fun i => factor d (D.b i)
  let M : Fin p → ℝ := fun i => ‖df i‖+1
  have hM : ∀ i,0<M i := fun _ => by dsimp [M]; positivity
  have hlocal : ∀ i,∃ r>0,∀ w∈ball (D.b i) r,‖F w-F (D.b i)‖≤M i*‖w-D.b i‖ :=
    fun i => local_lipschitz_of_hasDerivAt (hasDerivAt_criticalIter d c (D.b i))
      (by dsimp [M,df,factor]; linarith)
  choose r hr hbound using hlocal
  obtain ⟨ρ,hρ,hsep⟩ := D.exists_sep
  have l0 : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have l1 : ∀ i,Tendsto (fun t : ℝ => t/M i) (𝓝[>] 0) (𝓝 0) := fun i => by
    simpa using l0.div_const (M i)
  have hgood : ∀ᶠ t : ℝ in 𝓝[>] 0,0<t ∧ t≤ρ ∧
      (∀ i,t/M i≤ρ) ∧ ∀ i,t/M i≤r i :=
    (show ∀ᶠ t : ℝ in 𝓝[>] 0,0<t from self_mem_nhdsWithin).and
      ((l0.eventually_le_const hρ).and
      ((eventually_all.2 fun i => (l1 i).eventually_le_const hρ).and
      (eventually_all.2 fun i => (l1 i).eventually_le_const (hr i))))
  have hinv : ∀ᵐ w : ℂ ∂volume,push d c D.Q w=D.Q w := by
    change ∀ᵐ w : ℂ ∂volume,push d c (A.fluxData hz).Q w=(A.fluxData hz).Q w
    rw [A.flux_Q_eq hz]
    exact invariantCycleData_push_ae A
  filter_upwards [hgood] with t ⟨ht,htρ,hB,hsmall⟩
  let S := (D.removed (fun _ => t))ᶜ
  let B := D.removed (fun i => t/M i)
  have MA := D.mass hρ hsep (A:=D.removed (fun _ => t)) (s:=fun _ => t) (fun _ => ht) (fun _ => htρ)
    (fun i => inter_balls D.b (fun _ => t) i (fun _ => htρ) fun j hj => hsep i j hj.symm)
  have MB := D.mass hρ hsep (A:=B) (s:=fun i => t/M i) (fun i => div_pos ht (hM i)) hB
    (fun i => inter_balls D.b (fun i => t/M i) i hB fun j hj => hsep i j hj.symm)
  have hinner : B ⊆ F ⁻¹' D.removed (fun _ => t) := by
    intro w hw
    obtain ⟨i,hi⟩ := mem_iUnion.1 hw
    have hi' : ‖w-D.b i‖<t/M i := mem_ball_iff_norm.1 hi
    have hloc := hbound i w (mem_ball_iff_norm.2 (hi'.trans_le (hsmall i)))
    apply mem_iUnion.2
    refine ⟨cycleNext hz i,mem_ball_iff_norm.2 ?_⟩
    have hstep : F (D.b i)=D.b (cycleNext hz i) := cycleNext_step hz i
    rw [← hstep]
    calc
      ‖F w-F (D.b i)‖ ≤ M i*‖w-D.b i‖ := hloc
      _ < t := by simpa [mul_comm] using (lt_div_iff₀ (hM i)).1 hi'
  have hpre : F ⁻¹' S ⊆ Bᶜ := compl_subset_compl.2 hinner
  change (∫ w in S,‖D.Q w‖) ≤ ∫ w in (F ⁻¹' S),‖D.Q w‖
  exact integral_norm_le_of_push_invariant hd hinv (D.removed_measurable _).compl subset_rfl MA.1 (MB.1.mono_set hpre)

/-- For every degree d≥2, the genuine attracting multiplier has no critical
point with nonzero multiplier. This result is unconditional for the actual
unicritical polynomial family. -/
theorem attractingMultiplier_deriv_ne_zero_off_center (hd : 2≤d)
    {c : ℂ} (hc : c∈attractingPeriodLocus d p)
    (hμ : attractingMultiplier d p c ≠ 0) :
    deriv (attractingMultiplier d p) c ≠ 0 := by
  obtain ⟨z,hz,hm⟩ := hc
  have h0 : cycleMultiplier d c z p ≠ 0 := by
    rw [← attractingMultiplier_eq_of_exact_attracting hd hz hm]
    exact hμ
  intro hder
  obtain ⟨A⟩ := exists_invariantCycleData_of_multiplier_deriv_zero hd hz hm h0 hder
  exact invariant_cycle_impossible_of_mass_comparison hd hz hm h0 A
    (invariant_cycle_mass_comparison hd hz A)

end GeneralMultibrot.Levin
