/-
Critical-point attraction for the actual arbitrary-degree unicritical family.
The inverse-branch strategy is adapted from Kaarel Kurik, mandelbrot-mlc,
MLC/NoTwins.lean commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0).
We use general-degree covering lifts and the Cauchy derivative bound rather than Koebe's theorem.
-/
module

public import GeneralMultibrot.Parameters
public import GeneralMultibrot.PolynomialCovering
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

open Set Filter Topology Metric Function
open GeneralMultibrot.PolynomialCovering

namespace GeneralMultibrot

/-- A holomorphic inverse of the actual N-th iterate on any disk avoiding its critical
values, with an arbitrary prescribed value at the center. -/
theorem exists_inverse_iterate_on_ball {d : ℕ} (hd : 2 ≤ d) (c z b : ℂ) (N : ℕ)
    {r : ℝ} (hr : 0 < r) (hb : orbitPoint d c z N = b)
    (havoid : ∀ w ∈ ball b r, w ∉ criticalValueSet d c N) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball b r) ∧
      (∀ w ∈ ball b r, orbitPoint d c (G w) N = w) ∧ G b = z := by
  let g : ℝ × ℂ → ℂ := fun x => b + (x.1 : ℂ) * (x.2 - b)
  have hg : Continuous g := by unfold g; fun_prop
  have hgin (x : ℝ × ℂ) (hx : x ∈ Icc 0 1 ×ˢ ball b r) : g x ∈ ball b r := by
    have hx2 : ‖x.2 - b‖ < r := mem_ball_iff_norm.mp hx.2
    apply mem_ball_iff_norm.mpr
    dsimp [g]
    rw [show b + (x.1 : ℂ) * (x.2 - b) - b = (x.1 : ℂ) * (x.2 - b) by ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx.1.2).trans_lt hx2
  obtain ⟨q, hq, hqval, hqstart⟩ :=
    lift_moving_parameter_iterate (by omega : 0 < d) N (A := ball b r)
      (c := fun _ : ℝ × ℂ => c) (g := g) continuousOn_const hg.continuousOn
      (fun x hx => havoid _ (hgin x hx)) (r₀ := fun _ : ℂ => z)
      continuousOn_const (fun w _ => by simpa [g, orbitPoint] using hb)
  let G : ℂ → ℂ := fun w => q (1, w)
  have hGc : ContinuousOn G (ball b r) :=
    hq.comp (by fun_prop) (fun w hw => ⟨by simp, hw⟩)
  have hGval : ∀ w ∈ ball b r, orbitPoint d c (G w) N = w := by
    intro w hw
    simpa [G, g, orbitPoint] using hqval (1, w) ⟨by simp, hw⟩
  have hbb : b ∈ ball b r := mem_ball_self hr
  have hqbc : ContinuousOn (fun t : ℝ => q (t, b)) (Icc 0 1) :=
    hq.comp (by fun_prop) (fun t ht => ⟨ht,hbb⟩)
  have hqcenter : ∀ t ∈ (Icc 0 1 : Set ℝ), (criticalIter d c)^[N] (q (t, b)) = b := by
    intro t ht
    simpa [g] using hqval (t,b) ⟨ht,hbb⟩
  have hmark := moving_iterate_roots_eqOn (by omega : 0 < d) N isPreconnected_Icc
    (c := fun _ : ℝ => c) (g := fun _ => b) (r := fun t => q (t,b)) (r' := fun _ => z)
    continuousOn_const hqbc continuousOn_const hqcenter
    (fun _ _ => hb) (fun _ _ => havoid b hbb)
    (show (0 : ℝ) ∈ Icc 0 1 by simp) (hqstart b hbb)
  have hGb : G b = z := hmark (show (1 : ℝ) ∈ Icc 0 1 by simp)
  refine ⟨G, ?_, hGval, hGb⟩
  intro w hw
  have hmult : cycleMultiplier d c (G w) N ≠ 0 := by
    intro hzero
    obtain ⟨i, hi, he⟩ := (cycleMultiplier_eq_zero_iff hd c (G w) N).mp hzero
    have hv : w = criticalOrbit d c (N - i) := by
      calc
        w = orbitPoint d c (G w) N := (hGval w hw).symm
        _ = orbitPoint d c (G w) (N - i + i) := by rw [Nat.sub_add_cancel hi.le]
        _ = orbitPoint d c (orbitPoint d c (G w) i) (N - i) := orbitPoint_add _ _ _ _ _
        _ = criticalOrbit d c (N - i) := by rw [he, orbitPoint_at_critical]
    exact (not_mem_criticalValueSet_iff.mp (havoid w hw)) (N-i) (by omega) (by omega) hv
  have hder : HasDerivAt G (cycleMultiplier d c (G w) N)⁻¹ w :=
    HasDerivAt.of_local_left_inverse (hGc.continuousAt (isOpen_ball.mem_nhds hw))
      (hasDerivAt_orbitPoint d c (G w) N) hmult (by
        filter_upwards [isOpen_ball.mem_nhds hw] with u hu
        exact hGval u hu)
  exact hder.differentiableAt.differentiableWithinAt

/-- Every preimage of a bounded disk lies in one uniform bounded disk, independently
of the iteration depth. -/
theorem norm_inverse_preimage_le {d : ℕ} (hd : 2 ≤ d) {c z b : ℂ} {N : ℕ}
    {r : ℝ} (hr : 0 < r) (hw : orbitPoint d c z N ∈ ball b r) :
    ‖z‖ ≤ 2 + ‖c‖ + ‖b‖ + r := by
  by_contra! h
  have hescape := escape hd (show (1 : ℝ) ≤ 1 by rfl)
    (show ‖c‖ ≤ ‖z‖ by linarith [norm_nonneg b])
    (show (1 : ℝ) + 1 ≤ ‖z‖ by linarith [norm_nonneg c, norm_nonneg b]) N
  have hz : ‖z‖ ≤ ‖orbitPoint d c z N‖ := by simpa [orbitPoint] using hescape
  have hwb : ‖orbitPoint d c z N - b‖ < r := mem_ball_iff_norm.mp hw
  have ht := norm_sub_norm_le (orbitPoint d c z N) b
  linarith [norm_nonneg c]

/-- An attracting periodic orbit contracts a sufficiently small disk and attracts
every point in that disk under its first return. -/
theorem attracting_return_disk {d p : ℕ} {c b : ℂ}
    (hp : PeriodicPointOfPeriod d c b p) (hmult : ‖cycleMultiplier d c b p‖ < 1) :
    ∃ (r κ : ℝ), 0 < r ∧ 0 ≤ κ ∧ κ < 1 ∧
      ∀ z ∈ ball b r, ∀ k : ℕ,
        ‖((criticalIter d c)^[p])^[k] z - b‖ ≤ κ ^ k * ‖z - b‖ := by
  let F := (criticalIter d c)^[p]
  have hFb : F b = b := hp.2
  have hFd : HasDerivAt F (cycleMultiplier d c b p) b := hasDerivAt_orbitPoint d c b p
  obtain ⟨κ, hκ1, hκ2⟩ := exists_between hmult
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans hκ1.le
  have h1 : ∀ᶠ z in 𝓝 b, ‖F z - b‖ ≤ κ * ‖z - b‖ := by
    have hsmall := hFd.isLittleO.def (sub_pos.2 hκ1)
    filter_upwards [hsmall] with z hz
    have e : F z - b = (F z - F b - (z-b) • cycleMultiplier d c b p) +
        (z-b) • cycleMultiplier d c b p := by rw [hFb]; ring
    rw [e]
    exact (norm_add_le _ _).trans ((add_le_add hz (norm_smul_le _ _)).trans (le_of_eq (by ring)))
  obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨r, κ, hr, hκ0, hκ2, ?_⟩
  intro z hz k
  change ‖F^[k] z - b‖ ≤ κ ^ k * ‖z - b‖
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h2 : F^[k] z ∈ ball b r := by
        rw [mem_ball_iff_norm] at hz ⊢
        exact ih.trans_lt ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hκ0 hκ2.le)).trans_lt hz)
      calc
        _ ≤ κ * ‖F^[k] z - b‖ := hrs _ h2
        _ ≤ κ * (κ ^ k * ‖z - b‖) := by gcongr
        _ = _ := by ring

/-- Fatou's critical-point attraction theorem for the actual degree-d family.
If no critical-orbit value reaches the contraction disk, inverse branches of
all return iterates on that fixed disk would have uniformly bounded derivatives
(by escape and Cauchy), while their derivatives at the center diverge. -/
theorem attracting_cycle_attracts_critical {d p : ℕ} (hd : 2 ≤ d) {c b : ℂ}
    (hp : PeriodicPointOfPeriod d c b p) (hmult : ‖cycleMultiplier d c b p‖ < 1) :
    ∃ j : ℕ, Tendsto (fun k : ℕ => criticalOrbit d c (p*k+j)) atTop (𝓝 b) := by
  let F := (criticalIter d c)^[p]
  let μ := cycleMultiplier d c b p
  have hFb : F b = b := hp.2
  have hFn (k : ℕ) : F^[k] b = b := Function.iterate_fixed hFb k
  have hFd : HasDerivAt F μ b := hasDerivAt_orbitPoint d c b p
  obtain ⟨r, κ, hr, hκ0, hκ1, hcontract⟩ := attracting_return_disk hp hmult
  have hconv (z : ℂ) (hz : z ∈ ball b r) : Tendsto (fun k => F^[k] z) atTop (𝓝 b) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (hcontract z hz) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ1).mul_const ‖z - b‖
  by_cases hhit : ∃ j : ℕ, criticalOrbit d c j ∈ ball b r
  · obtain ⟨j,hj⟩ := hhit
    refine ⟨j,(hconv _ hj).congr (fun k => ?_)⟩
    simp only [F, criticalOrbit, Function.iterate_add_apply, Function.iterate_mul]
  · exfalso
    have havoid (N : ℕ) (w : ℂ) (hw : w ∈ ball b r) : w ∉ criticalValueSet d c N := by
      intro hh
      obtain ⟨j,hj,he⟩ := hh
      exact hhit ⟨j,he ▸ hw⟩
    let T := 2 + ‖c‖ + ‖b‖ + r
    have hd_bound (k : ℕ) : 1 ≤ ‖μ‖ ^ k * (T/(r/2)) := by
      have hfix : orbitPoint d c b (p*k) = b := by
        simpa only [orbitPoint, Function.iterate_mul, F] using hFn k
      obtain ⟨G, hGhol, hGval, hGb⟩ := exists_inverse_iterate_on_ball hd c b b (p*k) hr hfix
        (havoid (p*k))
      have hderG : HasDerivAt G (deriv G b) b :=
        (hGhol.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasDerivAt
      have hderF : HasDerivAt (criticalIter d c)^[p*k] (μ ^ k) (G b) := by
        rw [hGb, Function.iterate_mul]
        exact HasDerivAt.iterate b hFd hFb k
      have hcomp : HasDerivAt (fun z => (criticalIter d c)^[p*k] (G z))
          (μ ^ k * deriv G b) b := HasDerivAt.comp (h₂ := (criticalIter d c)^[p*k]) (h := G) b hderF hderG
      have he : μ ^ k * deriv G b = 1 :=
        hcomp.unique ((hasDerivAt_id' b).congr_of_eventuallyEq (by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
          exact hGval z hz))
      have hr2 : 0 < r / 2 := by linarith
      have hrlt : r / 2 < r := by linarith
      have hCauchy : DiffContOnCl ℂ G (ball b (r / 2)) :=
        hGhol.diffContOnCl_ball (closedBall_subset_ball hrlt)
      have hmajor : ‖deriv G b‖ ≤ T/(r/2) :=
        Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr2 hCauchy (fun u hu => by
          have hu' : u ∈ ball b r := sphere_subset_ball hrlt hu
          apply norm_inverse_preimage_le (N := p*k) hd hr
          rw [hGval u hu']
          exact hu')
      have hnorm : ‖μ‖ ^ k * ‖deriv G b‖ = 1 := by rw [← norm_pow, ← norm_mul, he, norm_one]
      rw [← hnorm]
      exact mul_le_mul_of_nonneg_left hmajor (pow_nonneg (norm_nonneg _) _)
    have hlim : Tendsto (fun k : ℕ => ‖μ‖ ^ k * (T/(r/2))) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg μ) hmult).mul_const
        (T/(r/2))
    obtain ⟨k,hk⟩ := (hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1)).exists
    exact (not_lt_of_ge (hd_bound k)) hk

/-- Existence of an attracting periodic orbit implies boundedness of the actual critical orbit. -/
theorem attracting_mem_multibrotSet {d : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (hatt : HasAttractingCycle d c) : c ∈ multibrotSet d := by
  obtain ⟨p,b,hp,hmult⟩ := hatt
  obtain ⟨j,hj⟩ := attracting_cycle_attracts_critical hd hp hmult
  by_contra hM
  have hesc := tendsto_criticalOrbit_of_unbounded (fun hb => hM ((mem_multibrotSet_iff_bounded d c).2 hb))
  have hlarge := hesc.eventually (eventually_cobounded_le_norm (‖b‖+1))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hlarge
  have hsmall : ∀ᶠ k : ℕ in atTop, ‖criticalOrbit d c (p*k+j)‖ < ‖b‖+1 := by
    filter_upwards [hj.eventually (ball_mem_nhds b (by norm_num : (0 : ℝ)<1))] with k hk
    have hh := mem_ball_iff_norm.mp hk
    have ht := norm_sub_norm_le (criticalOrbit d c (p*k+j)) b
    linarith
  obtain ⟨K,hK⟩ := eventually_atTop.mp hsmall
  have hmul : max N K ≤ p * max N K := Nat.le_mul_of_pos_left _ hp.1
  have hNl : N ≤ p * max N K + j := by omega
  exact (not_lt_of_ge (hN _ hNl)) (hK _ (le_max_right _ _))

/-- An attracting parameter belongs to the actual interior of the Multibrot set. -/
theorem attracting_mem_interior_multibrotSet {d : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (hatt : HasAttractingCycle d c) : c ∈ interior (multibrotSet d) :=
  interior_maximal (fun _ hc => attracting_mem_multibrotSet hd hc) (isOpen_hasAttractingCycle d) hatt

/-- Neutral parameters belong to the actual Multibrot set (all periods and multiplier 1 included). -/
theorem neutral_mem_multibrotSet {d : ℕ} (hd : 2 ≤ d) {c : ℂ} (hneu : HasNeutralCycle d c) :
    c ∈ multibrotSet d := by
  have hc := closure_mono (fun _ hc => attracting_mem_multibrotSet hd hc)
    (neutral_mem_closure_attracting hd hneu)
  rw [(isClosed_multibrotSet d).closure_eq] at hc
  exact hc

/-- Every finite periodic point of an exterior parameter is repelling. -/
theorem exterior_allFiniteCyclesRepelling {d : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (hc : c ∉ multibrotSet d) : AllFiniteCyclesRepelling d c := by
  rcases cycle_census d c with h | h | h
  · exact (hc (attracting_mem_multibrotSet hd h)).elim
  · exact (hc (neutral_mem_multibrotSet hd h)).elim
  · exact h


/-- Two attracting cycles of a unicritical polynomial necessarily intersect, by convergence
of the same critical-orbit subsequence to their appropriate phases. -/
theorem attracting_cycles_share_point {d p q : ℕ} (hd : 2 ≤ d) {c b a : ℂ}
    (hp : PeriodicPointOfPeriod d c b p) (hq : PeriodicPointOfPeriod d c a q)
    (hb : ‖cycleMultiplier d c b p‖ < 1) (ha : ‖cycleMultiplier d c a q‖ < 1) :
    ∃ i j : ℕ, orbitPoint d c b i = orbitPoint d c a j := by
  obtain ⟨j, hj⟩ := attracting_cycle_attracts_critical hd hp hb
  obtain ⟨j', hj'⟩ := attracting_cycle_attracts_critical hd hq ha
  have hcofinal (m : ℕ) (hm : 0 < m) : Tendsto (fun k : ℕ => m*k) atTop atTop :=
    tendsto_atTop.2 (fun N => eventually_atTop.2 ⟨N, fun k hk => hk.trans (Nat.le_mul_of_pos_left k hm)⟩)
  have hlim1 : Tendsto (fun k : ℕ => criticalOrbit d c (p*q*k+j+j'))
      atTop (𝓝 (orbitPoint d c b j')) := by
    refine ((differentiable_iterate d c j').continuous.continuousAt.tendsto.comp
      (hj.comp (hcofinal q hq.1))).congr (fun k => ?_)
    change (criticalIter d c)^[j'] ((criticalIter d c)^[p*(q*k)+j] 0) =
      (criticalIter d c)^[p*q*k+j+j'] 0
    have h : j' + (p*(q*k)+j) = p*q*k+j+j' := by rw [← Nat.mul_assoc]; omega
    rw [← Function.iterate_add_apply, h]
  have hlim2 : Tendsto (fun k : ℕ => criticalOrbit d c (p*q*k+j+j'))
      atTop (𝓝 (orbitPoint d c a j)) := by
    refine ((differentiable_iterate d c j).continuous.continuousAt.tendsto.comp
      (hj'.comp (hcofinal p hp.1))).congr (fun k => ?_)
    change (criticalIter d c)^[j] ((criticalIter d c)^[q*(p*k)+j'] 0) =
      (criticalIter d c)^[p*q*k+j+j'] 0
    have h : j + (q*(p*k)+j') = p*q*k+j+j' := by
      rw [← Nat.mul_assoc, Nat.mul_comm q p]
      omega
    rw [← Function.iterate_add_apply, h]
  exact ⟨j',j,tendsto_nhds_unique hlim1 hlim2⟩

/-- Any two attracting periodic points lie on the same actual orbit. -/
theorem attracting_cycles_same_orbit {d p q : ℕ} (hd : 2 ≤ d) {c b a : ℂ}
    (hp : PeriodicPointOfPeriod d c b p) (hq : PeriodicPointOfPeriod d c a q)
    (hb : ‖cycleMultiplier d c b p‖ < 1) (ha : ‖cycleMultiplier d c a q‖ < 1) :
    ∃ i : ℕ, orbitPoint d c b i = a := by
  obtain ⟨i,j,hij⟩ := attracting_cycles_share_point hd hp hq hb ha
  let k := q*(j+1)-j
  have hj : j ≤ q*(j+1) :=
    (Nat.le_succ j).trans (Nat.le_mul_of_pos_left _ hq.1)
  have hk : k+j = q*(j+1) := Nat.sub_add_cancel hj
  have hqa : (criticalIter d c)^[q] a = a := hq.2
  refine ⟨k+i, ?_⟩
  calc
    orbitPoint d c b (k+i) = orbitPoint d c (orbitPoint d c b i) k := orbitPoint_add _ _ _ _ _
    _ = orbitPoint d c (orbitPoint d c a j) k := by rw [hij]
    _ = orbitPoint d c a (k+j) := (orbitPoint_add _ _ _ _ _).symm
    _ = orbitPoint d c a (q*(j+1)) := by rw [hk]
    _ = a := by simpa only [orbitPoint, Function.iterate_mul] using Function.iterate_fixed hqa (j+1)

/-- The exact period of the unique attracting cycle is therefore a well-defined invariant. -/
theorem exact_attracting_period_unique {d p q : ℕ} (hd : 2 ≤ d) {c b a : ℂ}
    (hp : ExactPeriodicPoint d c b p) (hq : ExactPeriodicPoint d c a q)
    (hb : ‖cycleMultiplier d c b p‖ < 1) (ha : ‖cycleMultiplier d c a q‖ < 1) : p = q := by
  obtain ⟨i,hi⟩ := attracting_cycles_same_orbit hd hp.periodic hq.periodic hb ha
  have hper : b ∈ periodicPts (criticalIter d c) := mk_mem_periodicPts hp.1 hp.periodic.2
  have h := minimalPeriod_apply_iterate hper i
  change minimalPeriod (criticalIter d c) (orbitPoint d c b i) = minimalPeriod (criticalIter d c) b at h
  rw [hi, hq.2, hp.2] at h
  exact h.symm

/-- A center's attracting cycle is the only attracting orbit; its exact period is the center period. -/
theorem center_attracting_period_eq {d p q : ℕ} (hd : 2 ≤ d) {c b : ℂ}
    (hcent : IsCenter d c p) (hper : ExactPeriodicPoint d c b q)
    (hatt : ‖cycleMultiplier d c b q‖ < 1) : p = q :=
  exact_attracting_period_unique hd hcent hper (by rw [hcent.multiplier_zero hd, norm_zero]; norm_num) hatt

end GeneralMultibrot
