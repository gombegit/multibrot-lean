module

public import GeneralMultibrot.GreenPotential

@[expose] public section

open Set Filter Topology Metric Complex Function

namespace GeneralMultibrot

/-- The actual filled set, defined by boundedness of the orbit of z. -/
def filledJuliaSet (d : ℕ) (c : ℂ) : Set ℂ :=
  {z | Bornology.IsBounded (Set.range fun n : ℕ => (criticalIter d c)^[n] z)}

theorem greenPotential_zero_of_mem_filled {d : ℕ} (hd : 2 ≤ d) {c z : ℂ}
    (hz : z ∈ filledJuliaSet d c) : greenPotential d c z = 0 := by
  change Bornology.IsBounded (Set.range fun n : ℕ => (criticalIter d c)^[n] z) at hz
  have hdR : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 hz
  refine tendsto_nhds_unique (greenPotential_tendsto d hd c z) ?_
  refine squeeze_zero (fun j => div_nonneg (logPlus_nonneg _) (by positivity))
    (g := fun j : ℕ => Real.log (max 1 B) / (d : ℝ) ^ j) (fun j => ?_) ?_
  · unfold greenApprox logPlus
    gcongr
    exact hB _ ⟨j, rfl⟩
  · exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hdR)

theorem greenPotential_pos_of_not_mem_filled {d : ℕ} (hd : 2 ≤ d) {c z : ℂ}
    (hz : z ∉ filledJuliaSet d c) : 0 < greenPotential d c z := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 1 + ‖c‖ < ‖(criticalIter d c)^[n] z‖ := by
    by_contra h
    apply hz
    change Bornology.IsBounded (Set.range fun n : ℕ => (criticalIter d c)^[n] z)
    apply isBounded_iff_forall_norm_le.2
    refine ⟨1 + ‖c‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact not_lt.mp (fun hlt => h ⟨n, hlt⟩)
  have hl : Real.log (1 + ‖c‖) < logPlus ((criticalIter d c)^[n] z) :=
    Real.log_lt_log (by positivity) (hn.trans_le (le_max_right _ _))
  have he := greenPotential_error d hd c ((criticalIter d c)^[n] z)
  have hp : 0 < greenPotential d c ((criticalIter d c)^[n] z) := by
    linarith [le_abs_self (logPlus ((criticalIter d c)^[n] z) -
      greenPotential d c ((criticalIter d c)^[n] z))]
  rw [greenPotential_iterate d hd c z n] at hp
  exact pos_of_mul_pos_right hp (pow_nonneg (by positivity : 0 ≤ (d : ℝ)) _)

theorem mem_filledJuliaSet_iff_green {d : ℕ} (hd : 2 ≤ d) {c z : ℂ} :
    z ∈ filledJuliaSet d c ↔ greenPotential d c z = 0 := by
  constructor
  · exact greenPotential_zero_of_mem_filled hd
  · intro h
    by_contra hz
    exact (greenPotential_pos_of_not_mem_filled hd hz).ne' h

theorem isClosed_filledJuliaSet {d : ℕ} (hd : 2 ≤ d) (c : ℂ) :
    IsClosed (filledJuliaSet d c) := by
  have hEq : filledJuliaSet d c = {z | greenPotential d c z = 0} := by
    ext z; exact mem_filledJuliaSet_iff_green hd
  rw [hEq]
  have hp : Continuous (fun z : ℂ => (c,z)) := continuous_const.prodMk continuous_id
  have h := (continuous_greenPotential d hd).comp hp
  exact isClosed_eq h continuous_const

theorem filledJuliaSet_subset_closedBall {d : ℕ} (hd : 2 ≤ d) (c : ℂ) :
    filledJuliaSet d c ⊆ closedBall 0 (1 + ‖c‖) := by
  intro z hz
  rw [mem_closedBall_zero_iff]
  have h0 := (mem_filledJuliaSet_iff_green hd).1 hz
  have h := greenPotential_error d hd c z
  rw [h0, sub_zero, abs_of_nonneg (logPlus_nonneg _)] at h
  exact (le_max_right _ _).trans ((Real.log_le_log_iff
    (lt_of_lt_of_le one_pos (le_max_left _ _)) (by positivity : 0 < 1 + ‖c‖)).1 h)

theorem isCompact_filledJuliaSet {d : ℕ} (hd : 2 ≤ d) (c : ℂ) : IsCompact (filledJuliaSet d c) :=
  (isCompact_closedBall 0 (1 + ‖c‖)).of_isClosed_subset (isClosed_filledJuliaSet hd c)
    (filledJuliaSet_subset_closedBall hd c)

/-- Full invariance under the actual degree-d map (preimage equality). -/
theorem preimage_filledJuliaSet {d : ℕ} (hd : 2 ≤ d) (c : ℂ) :
    criticalIter d c ⁻¹' filledJuliaSet d c = filledJuliaSet d c := by
  ext z
  rw [mem_preimage, mem_filledJuliaSet_iff_green hd, mem_filledJuliaSet_iff_green hd,
    greenPotential_step d hd]
  have h : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  simp [mul_eq_zero, h]

theorem mem_multibrotSet_iff_zero_mem_filled (d : ℕ) (c : ℂ) :
    c ∈ multibrotSet d ↔ 0 ∈ filledJuliaSet d c := by
  exact mem_multibrotSet_iff_bounded d c

end GeneralMultibrot
