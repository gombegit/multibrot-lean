/-
Actual hyperbolic components: period constancy, proper multiplier relation, and centers.
No assertion of density of hyperbolicity or local connectivity of the Multibrot set.
-/
module

public import GeneralMultibrot.ParameterFatou
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section

open Set Filter Topology Metric Function
open Polynomial

namespace GeneralMultibrot

/-- Multipliers of repeated periods are powers of the first-return multiplier. -/
theorem cycleMultiplier_period_mul {d p : ℕ} {c z : ℂ}
    (hp : PeriodicPointOfPeriod d c z p) (k : ℕ) :
    cycleMultiplier d c z (p*k) = cycleMultiplier d c z p ^ k := by
  have hfix : (criticalIter d c)^[p] z = z := hp.2
  have h₁ : HasDerivAt (criticalIter d c)^[p*k] (cycleMultiplier d c z (p*k)) z :=
    hasDerivAt_orbitPoint d c z (p*k)
  have h₂ : HasDerivAt (criticalIter d c)^[p*k] (cycleMultiplier d c z p ^ k) z := by
    rw [Function.iterate_mul]
    exact HasDerivAt.iterate z (hasDerivAt_orbitPoint d c z p) hfix k
  exact h₁.unique h₂

/-- A positive-period attracting orbit is attracting for its genuine minimal period. -/
theorem exists_exact_attracting_period {d p : ℕ} {c z : ℂ}
    (hp : PeriodicPointOfPeriod d c z p) (hm : ‖cycleMultiplier d c z p‖ < 1) :
    ∃ q : ℕ, ExactPeriodicPoint d c z q ∧ ‖cycleMultiplier d c z q‖ < 1 := by
  let q := minimalPeriod (criticalIter d c) z
  have hq : ExactPeriodicPoint d c z q := periodicPoint_minimalPeriod hp
  have hdvd : q ∣ p := (show IsPeriodicPt (criticalIter d c) p z from hp.2).minimalPeriod_dvd
  obtain ⟨k,hk⟩ := hdvd
  have hk0 : k ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hk
    exact hp.1.ne' hk
  rw [hk, cycleMultiplier_period_mul hq.periodic, norm_pow] at hm
  exact ⟨q,hq,(pow_lt_one_iff_of_nonneg (norm_nonneg _) hk0).1 hm⟩

/-- The open parameter locus where an actual attracting cycle of exact period p exists. -/
def attractingPeriodLocus (d p : ℕ) : Set ℂ :=
  {c | ∃ z : ℂ, ExactPeriodicPoint d c z p ∧ ‖cycleMultiplier d c z p‖ < 1}

/-- The full actual hyperbolic parameter locus, without any density assumption. -/
def hyperbolicLocus (d : ℕ) : Set ℂ := {c | HasAttractingCycle d c}

theorem hyperbolicLocus_eq_iUnion (d : ℕ) :
    hyperbolicLocus d = ⋃ p, attractingPeriodLocus d p := by
  ext c
  constructor
  · rintro ⟨p,z,hp,hm⟩
    obtain ⟨q,hq,hqm⟩ := exists_exact_attracting_period hp hm
    exact mem_iUnion.2 ⟨q,z,hq,hqm⟩
  · intro h
    obtain ⟨p,z,hp,hm⟩ := mem_iUnion.1 h
    exact ⟨p,z,hp.periodic,hm⟩

theorem isOpen_hyperbolicLocus (d : ℕ) : IsOpen (hyperbolicLocus d) :=
  isOpen_hasAttractingCycle d

theorem isOpen_attractingPeriodLocus (d p : ℕ) : IsOpen (attractingPeriodLocus d p) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro c ⟨z,hp,hm⟩
  have hm1 : cycleMultiplier d c z p ≠ 1 := by
    intro he
    rw [he,norm_one] at hm
    exact (lt_irrefl _ hm)
  obtain ⟨ψ,hψ,hcont,hper⟩ := exists_exactPeriodic_branch hp hm1
  have hpair : ContinuousAt (fun t : ℂ => (t,ψ t)) c := continuous_id.continuousAt.prodMk hcont
  have hmul : ContinuousAt (fun t => cycleMultiplier d t (ψ t) p) c :=
    (continuous_cycleMultiplier_joint d p).continuousAt.comp hpair
  have hmem : {u : ℂ | ‖u‖ < 1} ∈ 𝓝 (cycleMultiplier d c (ψ c) p) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa [Set.mem_ofPred_eq,hψ] using hm)
  filter_upwards [hper, hmul.preimage_mem_nhds hmem] with t ht hu
  exact ⟨ψ t,ht,hu⟩

theorem attractingPeriodLocus_disjoint {d p q : ℕ} (hd : 2 ≤ d) (hn : p ≠ q) :
    Disjoint (attractingPeriodLocus d p) (attractingPeriodLocus d q) := by
  rw [Set.disjoint_left]
  rintro c ⟨b,hp,hb⟩ ⟨a,hq,ha⟩
  exact hn (exact_attracting_period_unique hd hp hq hb ha)

/-- Every connected part of the actual hyperbolic locus has one common exact attracting period. -/
theorem attractingPeriod_constant_on_preconnected {d p : ℕ} (hd : 2 ≤ d) {s : Set ℂ}
    (hs : IsPreconnected s) (hsub : s ⊆ hyperbolicLocus d) {c : ℂ}
    (hc : c ∈ s) (hp : c ∈ attractingPeriodLocus d p) :
    s ⊆ attractingPeriodLocus d p := by
  let V : Set ℂ := ⋃ q : ℕ, ⋃ _ : q ≠ p, attractingPeriodLocus d q
  have hV : IsOpen V := isOpen_iUnion (fun q => isOpen_iUnion (fun _ => isOpen_attractingPeriodLocus d q))
  have hdis : Disjoint (attractingPeriodLocus d p) V := by
    rw [Set.disjoint_left]
    intro t ht htV
    obtain ⟨q,hq⟩ := mem_iUnion.1 htV
    obtain ⟨hn,htq⟩ := mem_iUnion.1 hq
    exact Set.disjoint_left.1 (attractingPeriodLocus_disjoint hd hn.symm) ht htq
  have hcover : s ⊆ attractingPeriodLocus d p ∪ V := by
    intro t ht
    have htV := hsub ht
    rw [hyperbolicLocus_eq_iUnion] at htV
    obtain ⟨q,hq⟩ := mem_iUnion.1 htV
    by_cases hqp : q = p
    · exact Or.inl (hqp ▸ hq)
    · exact Or.inr (mem_iUnion.2 ⟨q,mem_iUnion.2 ⟨hqp,hq⟩⟩)
  exact hs.subset_left_of_subset_union (isOpen_attractingPeriodLocus d p) hV hdis hcover ⟨c,hc,hp⟩

/-- Each component of the actual hyperbolic locus is open. -/
theorem isOpen_hyperbolicComponent (d : ℕ) (c : ℂ) :
    IsOpen (connectedComponentIn (hyperbolicLocus d) c) :=
  (isOpen_hyperbolicLocus d).connectedComponentIn

theorem closure_hyperbolicComponent_inter_locus {d : ℕ} {c t : ℂ}
    (hc : c ∈ hyperbolicLocus d)
    (ht : t ∈ closure (connectedComponentIn (hyperbolicLocus d) c))
    (htH : t ∈ hyperbolicLocus d) : t ∈ connectedComponentIn (hyperbolicLocus d) c := by
  rw [connectedComponentIn_eq_image hc] at ht ⊢
  have hs : (⟨t,htH⟩ : hyperbolicLocus d) ∈ closure (connectedComponent (⟨c,hc⟩ : hyperbolicLocus d)) :=
    closure_subtype.2 ht
  rw [isClosed_connectedComponent.closure_eq] at hs
  exact ⟨⟨t,htH⟩,hs,rfl⟩

/-- A fixed positive-period multiplier relation is an open multivalued map of the parameters.
No analytic-branch selection is needed; the proof works even at multiple periodic roots. -/
theorem isOpen_multiplierValues {d p : ℕ} (hd : 2 ≤ d) (hp : 0 < p) {U : Set ℂ}
    (hU : IsOpen U) :
    IsOpen {μ : ℂ | ∃ c ∈ U, ∃ z : ℂ,
      PeriodicPointOfPeriod d c z p ∧ cycleMultiplier d c z p = μ} := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro μ₀ ⟨c,hc,z,hz,hm⟩
  let P := multiplierResultant d p
  let E := fun (μ a : ℂ) => (P.map (evalRingHom μ)).eval a
  have hE0 : E μ₀ c = 0 := (eval_multiplierResultant_eq_zero_iff hd hp c μ₀).2 ⟨z,hz,hm⟩
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hc)
  obtain ⟨R,hR⟩ := periodic_multiplier_large_parameter hd hp ‖μ₀‖
  let b : ℂ := (max R 0 + 1 : ℝ)
  have hb : R < ‖b‖ := by
    dsimp [b]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [le_max_left R 0]
  have hEb : E μ₀ b ≠ 0 := by
    intro he
    obtain ⟨w,hw,hwm⟩ := (eval_multiplierResultant_eq_zero_iff hd hp b μ₀).1 he
    have h := hR b w hb hw
    rw [hwm] at h
    exact (lt_irrefl _ h)
  let K := (1 + ‖b-c‖/ε)^P.natDegree
  let H := fun μ => ‖E μ b‖ - K * ‖E μ c‖
  have hH : Continuous H :=
    (continuous_eval_specialized_polynomial P b).norm.sub
      (continuous_const.mul (continuous_eval_specialized_polynomial P c).norm)
  have hH0 : 0 < H μ₀ := by
    dsimp [H]
    rw [hE0,norm_zero,mul_zero,sub_zero]
    exact norm_pos_iff.mpr hEb
  have hN : {μ : ℂ | 0 < H μ} ∈ 𝓝 μ₀ := (isOpen_lt continuous_const hH).mem_nhds hH0
  filter_upwards [hN] with μ hμ
  by_contra hno
  have haway : ∀ a ∈ (P.map (evalRingHom μ)).roots, ε ≤ ‖c-a‖ := by
    intro a ha
    by_contra! hclose
    have hpne : P.map (evalRingHom μ) ≠ 0 := multiplierResultant_specialization_ne_zero hd hp μ
    have hP : E μ a = 0 := (mem_roots hpne).1 ha
    obtain ⟨w,hw,hwm⟩ := (eval_multiplierResultant_eq_zero_iff hd hp a μ).1 hP
    have haU : a∈U := hball (by simpa [Metric.mem_ball, dist_eq_norm,norm_sub_rev] using hclose)
    exact hno ⟨a,haU,w,hw,hwm⟩
  have hbound : ‖E μ b‖ ≤ K * ‖E μ c‖ :=
    norm_polynomial_eval_le_of_away_roots (P.map (evalRingHom μ)) P.natDegree
      natDegree_map_le c b hε haway
  change 0 < ‖E μ b‖ - K * ‖E μ c‖ at hμ
  linarith

/-- The closure of an actual hyperbolic component stays in the compact Multibrot set. -/
theorem hyperbolicComponent_closure_subset_multibrot {d : ℕ} (hd : 2 ≤ d) (c : ℂ) :
    closure (connectedComponentIn (hyperbolicLocus d) c) ⊆ multibrotSet d := by
  have hs : connectedComponentIn (hyperbolicLocus d) c ⊆ multibrotSet d :=
    fun _ ht => attracting_mem_multibrotSet hd (connectedComponentIn_subset _ _ ht)
  exact (isClosed_multibrotSet d).closure_subset_iff.2 hs

theorem isCompact_hyperbolicComponent_closure {d : ℕ} (hd : 2 ≤ d) (c : ℂ) :
    IsCompact (closure (connectedComponentIn (hyperbolicLocus d) c)) :=
  (isCompact_multibrotSet_of_two_le hd).of_isClosed_subset isClosed_closure
    (hyperbolicComponent_closure_subset_multibrot hd c)

/-- Every periodic point over the closure of an actual hyperbolic component lies in radius 2. -/
theorem norm_periodicPoint_over_hyperbolicComponent_closure {d p : ℕ} (hd : 2 ≤ d)
    {c t z : ℂ} (ht : t ∈ closure (connectedComponentIn (hyperbolicLocus d) c))
    (hz : PeriodicPointOfPeriod d t z p) : ‖z‖ ≤ 2 := by
  have htM := hyperbolicComponent_closure_subset_multibrot hd c ht
  have ht2 := (mem_multibrotSet_iff hd).1 htM 1
  rw [criticalOrbit_one_of_pos (by omega : 0 < d)] at ht2
  simpa [max_eq_left ht2] using norm_periodicPoint_le_max hd hz

/-- On each actual hyperbolic component every multiplier in the open unit disk is realized
by the attracting cycle of the component's fixed exact period. -/
theorem hyperbolicComponent_multiplier_surjective {d p : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (hc : c ∈ attractingPeriodLocus d p) (μ : ℂ) (hμ : ‖μ‖ < 1) :
    ∃ t ∈ connectedComponentIn (hyperbolicLocus d) c, ∃ z : ℂ,
      ExactPeriodicPoint d t z p ∧ cycleMultiplier d t z p = μ := by
  let H := connectedComponentIn (hyperbolicLocus d) c
  obtain ⟨z₀,hz₀,hm₀⟩ := hc
  have hcH : c ∈ hyperbolicLocus d := ⟨p,z₀,hz₀.periodic,hm₀⟩
  have hcH' : c ∈ H := mem_connectedComponentIn hcH
  have hperiod : H ⊆ attractingPeriodLocus d p :=
    attractingPeriod_constant_on_preconnected hd isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) hcH' ⟨z₀,hz₀,hm₀⟩
  let K : Set (ℂ × ℂ) := ((closure H) ×ˢ closedBall (0 : ℂ) 2) ∩
    {w | orbitPoint d w.1 w.2 p = w.2}
  have hK : IsCompact K :=
    ((isCompact_hyperbolicComponent_closure hd c).prod (isCompact_closedBall _ _)).inter_right
      (isClosed_eq (continuous_orbitPoint_joint d p) continuous_snd)
  let J : Set ℂ := (fun w : ℂ × ℂ => cycleMultiplier d w.1 w.2 p) '' K
  have hJ : IsClosed J := (hK.image (continuous_cycleMultiplier_joint d p)).isClosed
  let S : Set ℂ := {ν | ∃ t ∈ H, ∃ z : ℂ,
      PeriodicPointOfPeriod d t z p ∧ cycleMultiplier d t z p = ν} ∩ ball 0 1
  have hS : IsOpen S := (isOpen_multiplierValues hd hz₀.1 (isOpen_hyperbolicComponent d c)).inter isOpen_ball
  have hSJ : S = J ∩ ball 0 1 := by
    ext ν
    constructor
    · rintro ⟨⟨t,ht,z,hz,hm⟩,hν⟩
      have hcl : t ∈ closure H := subset_closure ht
      have hzn := norm_periodicPoint_over_hyperbolicComponent_closure (c := c) hd hcl hz
      exact ⟨⟨(t,z),⟨⟨hcl,mem_closedBall_zero_iff.2 hzn⟩,hz.2⟩,hm⟩,hν⟩
    · rintro ⟨⟨⟨t,z⟩,⟨⟨ht,hzn⟩,hfix⟩,hm⟩,hν⟩
      change cycleMultiplier d t z p = ν at hm
      have hz : PeriodicPointOfPeriod d t z p := ⟨hz₀.1,hfix⟩
      have htH : t ∈ hyperbolicLocus d := ⟨p,z,hz,by rw [hm]; exact mem_ball_zero_iff.1 hν⟩
      have ht' : t ∈ H := closure_hyperbolicComponent_inter_locus hcH ht htH
      exact ⟨⟨t,ht',z,hz,hm⟩,hν⟩
  have hcover : ball (0 : ℂ) 1 ⊆ S ∪ Jᶜ := by
    intro ν hν
    by_cases hνJ : ν∈J
    · exact Or.inl (hSJ ▸ ⟨hνJ,hν⟩)
    · exact Or.inr hνJ
  have hdis : Disjoint S Jᶜ := by
    rw [hSJ]
    exact disjoint_compl_right.mono_left inter_subset_left
  have hnon : (ball (0 : ℂ) 1 ∩ S).Nonempty :=
    ⟨cycleMultiplier d c z₀ p,mem_ball_zero_iff.2 hm₀,⟨c,hcH',z₀,hz₀.periodic,rfl⟩,
      mem_ball_zero_iff.2 hm₀⟩
  have hfull : ball (0 : ℂ) 1 ⊆ S :=
    ((convex_ball (0 : ℂ) 1).isPreconnected).subset_left_of_subset_union
      hS hJ.isOpen_compl hdis hcover hnon
  obtain ⟨⟨t,ht,z,hz,hm⟩,_⟩ := hfull (mem_ball_zero_iff.2 hμ)
  obtain ⟨q,hq,hqm⟩ := exists_exact_attracting_period hz (by rw [hm]; exact hμ)
  obtain ⟨a,ha,ham⟩ := hperiod ht
  have hqp : q=p := exact_attracting_period_unique hd hq ha hqm ham
  exact ⟨t,ht,z,hqp ▸ hq,hm⟩

/-- Every actual hyperbolic component contains a superattracting parameter of its exact period. -/
theorem hyperbolicComponent_contains_center {d : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (hc : c ∈ hyperbolicLocus d) :
    ∃ p : ℕ, ∃ t ∈ connectedComponentIn (hyperbolicLocus d) c, IsCenter d t p := by
  rw [hyperbolicLocus_eq_iUnion] at hc
  obtain ⟨p,hp⟩ := mem_iUnion.1 hc
  obtain ⟨t,ht,z,hz,hm⟩ := hyperbolicComponent_multiplier_surjective hd hp 0 (by norm_num)
  exact ⟨p,t,ht,center_of_zeroMultiplier hd hz hm⟩


/-- Cyclic permutation of an actual period product does not change its multiplier. -/
theorem cycleMultiplier_periodic_shift_one {d p : ℕ} {c z : ℂ}
    (hp : PeriodicPointOfPeriod d c z p) :
    cycleMultiplier d c (criticalIter d c z) p = cycleMultiplier d c z p := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.1.ne'
  have hshift (i : ℕ) : orbitPoint d c (criticalIter d c z) i = orbitPoint d c z (i+1) := by
    have h := orbitPoint_add d c z i 1
    have h1 : orbitPoint d c z 1 = criticalIter d c z := rfl
    simpa only [h1] using h.symm
  simp only [cycleMultiplier,hshift]
  conv_lhs => rw [Finset.prod_range_succ]
  conv_rhs => rw [Finset.prod_range_succ']
  rw [hp.2,orbitPoint_zero]

theorem cycleMultiplier_periodic_shift {d p : ℕ} {c z : ℂ}
    (hp : PeriodicPointOfPeriod d c z p) (i : ℕ) :
    cycleMultiplier d c (orbitPoint d c z i) p = cycleMultiplier d c z p := by
  induction i with
  | zero => rw [orbitPoint_zero]
  | succ i ih =>
      have h : orbitPoint d c z (i+1) = criticalIter d c (orbitPoint d c z i) := orbitPoint_succ d c z i
      rw [h,cycleMultiplier_periodic_shift_one (hp.iterate i),ih]

/-- The multiplier of the unique attracting orbit is independent of which cycle point is used. -/
theorem exact_attracting_multiplier_unique {d p : ℕ} (hd : 2 ≤ d) {c z w : ℂ}
    (hz : ExactPeriodicPoint d c z p) (hw : ExactPeriodicPoint d c w p)
    (hmz : ‖cycleMultiplier d c z p‖ < 1) (hmw : ‖cycleMultiplier d c w p‖ < 1) :
    cycleMultiplier d c z p = cycleMultiplier d c w p := by
  obtain ⟨i,hi⟩ := attracting_cycles_same_orbit hd hz.periodic hw.periodic hmz hmw
  rw [← hi,cycleMultiplier_periodic_shift hz.periodic]

/-- The actual attracting multiplier function on its period locus (zero off that locus). -/
noncomputable def attractingMultiplier (d p : ℕ) (c : ℂ) : ℂ := by
  classical
  exact if h : c ∈ attractingPeriodLocus d p
    then cycleMultiplier d c (Classical.choose h) p else 0

theorem attractingMultiplier_eq_of_exact_attracting {d p : ℕ} (hd : 2 ≤ d) {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) (hm : ‖cycleMultiplier d c z p‖ < 1) :
    attractingMultiplier d p c = cycleMultiplier d c z p := by
  have hc : c ∈ attractingPeriodLocus d p := ⟨z,hz,hm⟩
  rw [attractingMultiplier,dite_eq_left hc]
  exact exact_attracting_multiplier_unique hd (Classical.choose_spec hc).1 hz
    (Classical.choose_spec hc).2 hm

theorem attractingMultiplier_eq_of_attracting {d p : ℕ} (hd : 2 ≤ d) {c z : ℂ}
    (hc : c ∈ attractingPeriodLocus d p) (hz : PeriodicPointOfPeriod d c z p)
    (hm : ‖cycleMultiplier d c z p‖ < 1) :
    attractingMultiplier d p c = cycleMultiplier d c z p := by
  obtain ⟨q,hq,hqm⟩ := exists_exact_attracting_period hz hm
  obtain ⟨w,hw,hwm⟩ := hc
  have hqp : q = p := exact_attracting_period_unique hd hq hw hqm hwm
  exact attractingMultiplier_eq_of_exact_attracting hd (hqp ▸ hq) hm

/-- The actual single-valued attracting multiplier is holomorphic on each exact-period locus. -/
theorem analyticAt_attractingMultiplier {d p : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (hc : c ∈ attractingPeriodLocus d p) : AnalyticAt ℂ (attractingMultiplier d p) c := by
  obtain ⟨z,hz,hm⟩ := hc
  have hm1 : cycleMultiplier d c z p ≠ 1 := by
    intro he
    rw [he,norm_one] at hm
    exact (lt_irrefl _ hm)
  obtain ⟨ψ,hψ,hψa,hfix⟩ := exists_analytic_periodic_branch hz.periodic.2 hm1
  have hma := analyticAt_branch_multiplier (d:=d) (n:=p) hψa
  have hmem : {u : ℂ | ‖u‖ < 1} ∈ 𝓝 (cycleMultiplier d c (ψ c) p) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa [Set.mem_ofPred_eq,hψ] using hm)
  have hsmall := hma.continuousAt.preimage_mem_nhds hmem
  apply hma.congr
  filter_upwards [(isOpen_attractingPeriodLocus d p).mem_nhds (show c ∈ attractingPeriodLocus d p from ⟨z,hz,hm⟩),
    hfix,hsmall] with t ht htfix htm
  exact (attractingMultiplier_eq_of_attracting hd ht ⟨hz.1,htfix⟩ htm).symm

/-- The actual holomorphic multiplier map is locally nonconstant on its attracting locus. -/
theorem attractingMultiplier_not_eventually_constant {d p : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (hc : c ∈ attractingPeriodLocus d p) :
    ¬ ∀ᶠ t in 𝓝 c, attractingMultiplier d p t = attractingMultiplier d p c := by
  intro h
  obtain ⟨z,hz,hm⟩ := hc
  let S := {t : ℂ | ∃ w : ℂ, PeriodicPointOfPeriod d t w p ∧
      cycleMultiplier d t w p = attractingMultiplier d p c}
  have hfin : S.Finite := finite_parameters_of_period_multiplier hd hz.1 _
  have hn : S ∈ 𝓝 c := by
    filter_upwards [(isOpen_attractingPeriodLocus d p).mem_nhds (show c ∈ attractingPeriodLocus d p from ⟨z,hz,hm⟩),
      h] with t ht he
    obtain ⟨w,hw,hwm⟩ := ht
    exact ⟨w,hw.periodic,(attractingMultiplier_eq_of_exact_attracting hd hw hwm).symm.trans he⟩
  exact (infinite_of_mem_nhds c hn) hfin

/-- Properness on an actual hyperbolic component: inverse images of compact subsets of the
open multiplier disk are compact in the parameter plane. -/
theorem isCompact_hyperbolicComponent_multiplier_preimage {d p : ℕ} (hd : 2 ≤ d)
    {c : ℂ} (hc : c ∈ attractingPeriodLocus d p) {L : Set ℂ}
    (hL : IsCompact L) (hLdisk : L ⊆ ball (0 : ℂ) 1) :
    IsCompact (connectedComponentIn (hyperbolicLocus d) c ∩ (attractingMultiplier d p) ⁻¹' L) := by
  let H := connectedComponentIn (hyperbolicLocus d) c
  obtain ⟨z₀,hz₀,hm₀⟩ := hc
  have hcH : c ∈ hyperbolicLocus d := ⟨p,z₀,hz₀.periodic,hm₀⟩
  have hperiod : H ⊆ attractingPeriodLocus d p :=
    attractingPeriod_constant_on_preconnected hd isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) (mem_connectedComponentIn hcH) ⟨z₀,hz₀,hm₀⟩
  let K : Set (ℂ × ℂ) := (((closure H) ×ˢ closedBall (0 : ℂ) 2) ∩
    {w | orbitPoint d w.1 w.2 p = w.2}) ∩
      (fun w : ℂ × ℂ => cycleMultiplier d w.1 w.2 p) ⁻¹' L
  have hK : IsCompact K :=
    (((isCompact_hyperbolicComponent_closure hd c).prod (isCompact_closedBall _ _)).inter_right
      (isClosed_eq (continuous_orbitPoint_joint d p) continuous_snd)).inter_right
      (hL.isClosed.preimage (continuous_cycleMultiplier_joint d p))
  have hproj : Prod.fst '' K = H ∩ (attractingMultiplier d p) ⁻¹' L := by
    ext t
    constructor
    · rintro ⟨⟨u,z⟩,⟨⟨⟨hu,hzn⟩,hfix⟩,hmL⟩,rfl⟩
      have hz : PeriodicPointOfPeriod d u z p := ⟨hz₀.1,hfix⟩
      have hzm : ‖cycleMultiplier d u z p‖ < 1 := mem_ball_zero_iff.1 (hLdisk hmL)
      have huH : u ∈ hyperbolicLocus d := ⟨p,z,hz,hzm⟩
      have hu' : u ∈ H := closure_hyperbolicComponent_inter_locus hcH hu huH
      refine ⟨hu',?_⟩
      change attractingMultiplier d p u ∈ L
      rw [attractingMultiplier_eq_of_attracting hd (hperiod hu') hz hzm]
      exact hmL
    · rintro ⟨ht,htL⟩
      obtain ⟨z,hz,hzm⟩ := hperiod ht
      have hcl : t∈closure H := subset_closure ht
      have hnorm := norm_periodicPoint_over_hyperbolicComponent_closure (c:=c) hd hcl hz.periodic
      have hmL : cycleMultiplier d t z p ∈ L := by
        change attractingMultiplier d p t ∈ L at htL
        rwa [attractingMultiplier_eq_of_exact_attracting hd hz hzm] at htL
      exact ⟨(t,z),⟨⟨⟨hcl,mem_closedBall_zero_iff.2 hnorm⟩,hz.periodic.2⟩,hmL⟩,rfl⟩
  rw [← hproj]
  exact hK.image continuous_fst

theorem attractingMultiplier_component_surjective {d p : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (hc : c∈attractingPeriodLocus d p) :
    (attractingMultiplier d p) '' connectedComponentIn (hyperbolicLocus d) c = ball 0 1 := by
  ext μ
  constructor
  · rintro ⟨t,ht,rfl⟩
    have hperiod : connectedComponentIn (hyperbolicLocus d) c ⊆ attractingPeriodLocus d p := by
      obtain ⟨z,hz,hm⟩ := hc
      exact attractingPeriod_constant_on_preconnected hd isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _) (mem_connectedComponentIn ⟨p,z,hz.periodic,hm⟩) ⟨z,hz,hm⟩
    obtain ⟨z,hz,hm⟩ := hperiod ht
    rw [attractingMultiplier_eq_of_exact_attracting hd hz hm]
    exact mem_ball_zero_iff.2 hm
  · intro hμ
    obtain ⟨t,ht,z,hz,hm⟩ := hyperbolicComponent_multiplier_surjective hd hc μ (mem_ball_zero_iff.1 hμ)
    exact ⟨t,ht,(attractingMultiplier_eq_of_exact_attracting hd hz (by rw [hm]; exact mem_ball_zero_iff.1 hμ)).trans hm⟩

end GeneralMultibrot
