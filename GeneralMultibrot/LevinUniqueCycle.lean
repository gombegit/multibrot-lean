/-
Unconditional uniqueness of the actual nonrepelling cycle in every unicritical
degree d≥2, including superattracting centers and multiplier one.
-/
module

public import GeneralMultibrot.LevinAllNonzero

@[expose] public section

open Set Filter Topology Metric Function Complex MeasureTheory
open scoped BigOperators

namespace GeneralMultibrot

/-- Exact chain product over a concatenated orbit. -/
theorem cycleMultiplier_add (d : ℕ) (c z : ℂ) (m n : ℕ) :
    cycleMultiplier d c z (m+n)=
      cycleMultiplier d c (orbitPoint d c z n) m * cycleMultiplier d c z n := by
  have hcomp := (hasDerivAt_orbitPoint d c (orbitPoint d c z n) m).comp z
    (hasDerivAt_orbitPoint d c z n)
  have he : (fun w=>orbitPoint d c w (m+n))=
      ((fun w=>orbitPoint d c w m) ∘ fun w=>orbitPoint d c w n) := by
    funext w
    exact orbitPoint_add d c w m n
  change HasDerivAt ((fun w=>orbitPoint d c w m) ∘ fun w=>orbitPoint d c w n) _ z at hcomp
  rw [← he] at hcomp
  exact (hasDerivAt_orbitPoint d c z (m+n)).unique hcomp

/-- The multiplier at a repeated period of an actual periodic point is the appropriate power. -/
theorem cycleMultiplier_multiple {d p : ℕ} {c z : ℂ}
    (hp : PeriodicPointOfPeriod d c z p) (k : ℕ) :
    cycleMultiplier d c z (p*k)=(cycleMultiplier d c z p)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hfix : orbitPoint d c z (p*k)=z := by
      simpa only [orbitPoint,Function.iterate_mul] using
        Function.iterate_fixed (show (criticalIter d c)^[p] z=z from hp.2) k
    rw [Nat.mul_succ, Nat.add_comm (p*k) p,cycleMultiplier_add,hfix,ih,pow_succ,mul_comm]

/-- Any actual attracting exact cycle gives a uniform bound on the moduli of all
attracting periodic multipliers, even when the other period is a nonminimal iterate. -/
theorem attracting_other_multiplier_le {d p q : ℕ} (hd : 2≤d) {c z y : ℂ}
    (hz : ExactPeriodicPoint d c z p) (hy : PeriodicPointOfPeriod d c y q)
    (hmz : ‖cycleMultiplier d c z p‖<1) (hmy : ‖cycleMultiplier d c y q‖<1) :
    ‖cycleMultiplier d c y q‖≤‖cycleMultiplier d c z p‖ := by
  obtain ⟨i,hi⟩ := attracting_cycles_same_orbit hd hz.periodic hy hmz hmy
  have hper : z∈periodicPts (criticalIter d c) :=
    mk_mem_periodicPts hz.1 hz.periodic.2
  have hmp := minimalPeriod_apply_iterate hper i
  change minimalPeriod (criticalIter d c) (orbitPoint d c z i)=minimalPeriod (criticalIter d c) z at hmp
  rw [hi,hz.2] at hmp
  have hdvd := (show IsPeriodicPt (criticalIter d c) q y from hy.2).minimalPeriod_dvd
  rw [hmp] at hdvd
  obtain ⟨k,hk⟩ := hdvd
  have hkpos : 0<k := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at hk
    exact hy.1.ne' hk
  have hperiodY : PeriodicPointOfPeriod d c y p := (show ExactPeriodicPoint d c y p from ⟨hz.1,hmp⟩).periodic
  rw [hk, cycleMultiplier_multiple hperiodY,norm_pow,← hi,cycleMultiplier_periodic_shift hz.periodic]
  exact pow_le_pow_of_le_one (norm_nonneg _) hmz.le (by omega : 1≤k) |>.trans (by simp)

open Polynomial in
/-- Every genuine neutral orbit can be approximated by parameters with an attracting multiplier of modulus arbitrarily close to one.
This includes multiplier 1 and arbitrary multiplicities of the periodic-point polynomial, without
an analytic branch hypothesis and without any dynamical density theorem. -/
theorem neutral_mem_closure_large_attracting_multiplier {d : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (hneutral : HasNeutralCycle d c) {s : ℝ} (hs : s<1) :
    c ∈ closure {t : ℂ | ∃ n z,PeriodicPointOfPeriod d t z n ∧ s<‖cycleMultiplier d t z n‖ ∧ ‖cycleMultiplier d t z n‖<1} := by
  obtain ⟨n, z, hz, hunit⟩ := hneutral
  let μ₀ := cycleMultiplier d c z n
  let P := multiplierResultant d n
  let E := fun (μ a : ℂ) => (P.map (evalRingHom μ)).eval a
  have hE0 : E μ₀ c = 0 :=
    (eval_multiplierResultant_eq_zero_iff hd hz.1 c μ₀).mpr ⟨z, hz, rfl⟩
  obtain ⟨R, hR⟩ := periodic_multiplier_large_parameter hd hz.1 ‖μ₀‖
  let b : ℂ := (max R 0 + 1 : ℝ)
  have hb : R < ‖b‖ := by
    dsimp [b]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [le_max_left R 0]
  have hEb : E μ₀ b ≠ 0 := by
    intro he
    obtain ⟨w, hw, hmw⟩ := (eval_multiplierResultant_eq_zero_iff hd hz.1 b μ₀).mp he
    have hp := hR b w hb hw
    rw [hmw] at hp
    exact (lt_irrefl _ hp)
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  by_contra hnone
  let K := (1 + ‖b - c‖ / ε) ^ P.natDegree
  have haway (μ : ℂ) (hμ : μ ∈ ball (0 : ℂ) 1) (hsμ : s<‖μ‖) :
      ‖E μ b‖ ≤ K * ‖E μ c‖ := by
    apply norm_polynomial_eval_le_of_away_roots
    · exact natDegree_map_le
    · exact hε
    · intro a ha
      by_contra! hclose
      have hpne : P.map (evalRingHom μ) ≠ 0 :=
        multiplierResultant_specialization_ne_zero hd hz.1 μ
      have hP : E μ a = 0 := (mem_roots hpne).mp ha
      obtain ⟨w, hw, hmw⟩ := (eval_multiplierResultant_eq_zero_iff hd hz.1 a μ).mp hP
      have haU : a ∈ U := hball (by
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hclose)
      apply hnone
      exact ⟨a, haU, n, w, hw, by rwa [hmw], by rw [hmw]; exact mem_ball_zero_iff.1 hμ⟩
  let H := fun μ => ‖E μ b‖ - K * ‖E μ c‖
  have hH : Continuous H := by
    exact (continuous_eval_specialized_polynomial P b).norm.sub
      (continuous_const.mul (continuous_eval_specialized_polynomial P c).norm)
  have hHpos : 0 < H μ₀ := by
    dsimp [H]
    rw [hE0, norm_zero, mul_zero, sub_zero]
    exact norm_pos_iff.mpr hEb
  have hUn : {μ : ℂ | 0 < H μ} ∈ 𝓝 μ₀ :=
    (isOpen_lt continuous_const hH).mem_nhds hHpos
  have hμ₀ : μ₀ ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ (by norm_num : (1 : ℝ) ≠ 0), mem_closedBall_zero_iff]
    exact hunit.le
  have hsU : {μ : ℂ | s<‖μ‖}∈𝓝 μ₀ :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds (by change s<‖μ₀‖; rwa [show ‖μ₀‖=1 from hunit])
  obtain ⟨μ, ⟨hμH,hsμ⟩, hμball⟩ := (mem_closure_iff_nhds.mp hμ₀) _ (inter_mem hUn hsU)
  have hnpos := haway μ hμball hsμ
  change 0 < ‖E μ b‖ - K * ‖E μ c‖ at hμH
  linarith


/-- No actual parameter having an attracting orbit can carry a neutral cycle. -/
theorem attracting_excludes_neutral {d : ℕ} (hd : 2≤d) {c : ℂ}
    (ha : HasAttractingCycle d c) (hn : HasNeutralCycle d c) : False := by
  obtain ⟨n,z,hz,hm⟩ := ha
  let p := minimalPeriod (criticalIter d c) z
  have hp := periodicPoint_minimalPeriod hz
  have hdvd := (show IsPeriodicPt (criticalIter d c) n z from hz.2).minimalPeriod_dvd
  obtain ⟨k,hk⟩ := hdvd
  have hmp : ‖cycleMultiplier d c z p‖<1 := by
    by_contra! hge
    rw [hk,cycleMultiplier_multiple hp.periodic,norm_pow] at hm
    exact (not_lt_of_ge (one_le_pow₀ hge)) hm
  have hm1 : cycleMultiplier d c z p≠1 := by
    intro he
    rw [he,norm_one] at hmp
    exact (lt_irrefl 1) hmp
  obtain ⟨ψ,hψ0,hψ,hfix⟩ := exists_exactPeriodic_branch hp hm1
  let s := (‖cycleMultiplier d c z p‖+1)/2
  have hs : s<1 := by dsimp only [s]; linarith
  have hms : ‖cycleMultiplier d c z p‖<s := by dsimp only [s]; linarith
  have hpair : ContinuousAt (fun t : ℂ=>(t,ψ t)) c := continuous_id.continuousAt.prodMk hψ
  have hcont : ContinuousAt (fun t=>cycleMultiplier d t (ψ t) p) c :=
    (continuous_cycleMultiplier_joint d p).continuousAt.comp hpair
  have hsmall : ∀ᶠ t in 𝓝 c, ‖cycleMultiplier d t (ψ t) p‖<s :=
    hcont.preimage_mem_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds
      (by simpa only [Set.mem_ofPred_eq,hψ0] using hms))
  have hcl := neutral_mem_closure_large_attracting_multiplier hd hn hs
  obtain ⟨t,⟨ht,hmt⟩,⟨q,y,hy,hmy,hmy1⟩⟩ :=
    (mem_closure_iff_nhds.mp hcl) _ (inter_mem hfix hsmall)
  have hc := attracting_other_multiplier_le hd ht hy (hmt.trans hs) hmy1
  exact (not_lt_of_ge (hc.trans hmt.le)) hmy

namespace LevinMixed
open Levin

/-- Full actual uniqueness of the nonrepelling cycle, with no multiplier exclusions. -/
theorem nonrepelling_cycles_same_orbit {d p q : ℕ} (hd : 2≤d)
    {c z y : ℂ} (hz : ExactPeriodicPoint d c z p) (hy : ExactPeriodicPoint d c y q)
    (hmz : ‖cycleMultiplier d c z p‖≤1) (hmy : ‖cycleMultiplier d c y q‖≤1) :
    ∃ i : ℕ,orbitPoint d c z i=y := by
  by_cases hmz0 : cycleMultiplier d c z p=0
  · have hza : ‖cycleMultiplier d c z p‖<1 := by rw [hmz0,norm_zero]; norm_num
    have hya : ‖cycleMultiplier d c y q‖<1 := by
      by_contra! hn
      exact attracting_excludes_neutral hd ⟨p,z,hz.periodic,hza⟩
        ⟨q,y,hy.periodic,le_antisymm hmy hn⟩
    exact attracting_cycles_same_orbit hd hz.periodic hy.periodic hza hya
  · by_cases hmy0 : cycleMultiplier d c y q=0
    · have hya : ‖cycleMultiplier d c y q‖<1 := by rw [hmy0,norm_zero]; norm_num
      have hza : ‖cycleMultiplier d c z p‖<1 := by
        by_contra! hn
        exact attracting_excludes_neutral hd ⟨q,y,hy.periodic,hya⟩
          ⟨p,z,hz.periodic,le_antisymm hmz hn⟩
      exact attracting_cycles_same_orbit hd hz.periodic hy.periodic hza hya
    · exact nonrepelling_nonzero_cycles_same_orbit hd hz hy hmz0 hmy0 hmz hmy

theorem nonrepelling_minimal_period_unique {d p q : ℕ} (hd : 2≤d)
    {c z y : ℂ} (hz : ExactPeriodicPoint d c z p) (hy : ExactPeriodicPoint d c y q)
    (hmz : ‖cycleMultiplier d c z p‖≤1) (hmy : ‖cycleMultiplier d c y q‖≤1) : p=q := by
  obtain ⟨i,hi⟩ := nonrepelling_cycles_same_orbit hd hz hy hmz hmy
  have hper : z∈periodicPts (criticalIter d c) := mk_mem_periodicPts hz.1 hz.periodic.2
  have h := minimalPeriod_apply_iterate hper i
  change minimalPeriod (criticalIter d c) (orbitPoint d c z i)=minimalPeriod (criticalIter d c) z at h
  rw [hi,hy.2,hz.2] at h
  exact h.symm

end LevinMixed
end GeneralMultibrot
