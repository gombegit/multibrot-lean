/-
Elementary complex-dynamical parameter lemmas for arbitrary degree.
Cycle conventions adapted from Kaarel Kurik's `mandelbrot-mlc`,
MLC/Mandelbrot.lean and MLC/FiniteOrbit.lean, commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0; see reference LICENSE).
The derivative and perturbation statements below use the actual degree-d family.
-/
module

public import GeneralMultibrot.Base
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.ImplicitFunction.Bivariate
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

open Set Filter Topology Metric Function
open scoped BigOperators ContDiff

namespace GeneralMultibrot

/-- The n-th iterate starting from z, with actual degree and parameter. -/
def orbitPoint (d : ℕ) (c z : ℂ) (n : ℕ) : ℂ := (criticalIter d c)^[n] z

@[simp] theorem orbitPoint_zero (d : ℕ) (c z : ℂ) : orbitPoint d c z 0 = z := by
  simp [orbitPoint]

theorem orbitPoint_succ (d : ℕ) (c z : ℂ) (n : ℕ) :
    orbitPoint d c z (n + 1) = (orbitPoint d c z n) ^ d + c := by
  simp only [orbitPoint, Function.iterate_succ_apply', criticalIter]

@[simp] theorem orbitPoint_at_critical (d : ℕ) (c : ℂ) (n : ℕ) :
    orbitPoint d c 0 n = criticalOrbit d c n := rfl

theorem orbitPoint_add (d : ℕ) (c z : ℂ) (m n : ℕ) :
    orbitPoint d c z (m + n) = orbitPoint d c (orbitPoint d c z n) m := by
  simp only [orbitPoint, Function.iterate_add_apply]

/-- The exact derivative of one step. -/
theorem hasDerivAt_criticalIter (d : ℕ) (c z : ℂ) :
    HasDerivAt (criticalIter d c) ((d : ℂ) * z ^ (d - 1)) z := by
  unfold criticalIter
  exact (hasDerivAt_pow d z).add_const c

theorem differentiable_criticalIter (d : ℕ) (c : ℂ) : Differentiable ℂ (criticalIter d c) :=
  fun z => (hasDerivAt_criticalIter d c z).differentiableAt

/-- The chain product along the first n points of an orbit. -/
def cycleMultiplier (d : ℕ) (c z : ℂ) (n : ℕ) : ℂ :=
  ∏ i ∈ Finset.range n, (d : ℂ) * (orbitPoint d c z i) ^ (d - 1)

@[simp] theorem cycleMultiplier_zero (d : ℕ) (c z : ℂ) : cycleMultiplier d c z 0 = 1 := by
  simp [cycleMultiplier]

theorem cycleMultiplier_succ (d : ℕ) (c z : ℂ) (n : ℕ) :
    cycleMultiplier d c z (n + 1) =
      ((d : ℂ) * (orbitPoint d c z n) ^ (d - 1)) * cycleMultiplier d c z n := by
  rw [cycleMultiplier, Finset.prod_range_succ, cycleMultiplier]
  exact mul_comm _ _

/-- The chain product is the actual complex derivative, without assumptions on the orbit. -/
theorem hasDerivAt_orbitPoint (d : ℕ) (c z : ℂ) (n : ℕ) :
    HasDerivAt (fun w : ℂ => orbitPoint d c w n) (cycleMultiplier d c z n) z := by
  induction n with
  | zero => simpa using (hasDerivAt_id' (x := z))
  | succ n ih =>
      rw [cycleMultiplier_succ]
      have hf : (fun w : ℂ => orbitPoint d c w (n + 1)) =
          criticalIter d c ∘ (fun w => orbitPoint d c w n) := by
        funext w
        rw [orbitPoint_succ]
        rfl
      rw [hf]
      exact (hasDerivAt_criticalIter d c (orbitPoint d c z n)).comp z ih

theorem deriv_iterate_eq_cycleMultiplier (d : ℕ) (c z : ℂ) (n : ℕ) :
    deriv (criticalIter d c)^[n] z = cycleMultiplier d c z n :=
  (hasDerivAt_orbitPoint d c z n).deriv

theorem differentiable_iterate (d : ℕ) (c : ℂ) (n : ℕ) :
    Differentiable ℂ (criticalIter d c)^[n] :=
  (differentiable_criticalIter d c).iterate n

/-- The derivative with respect to c at fixed initial point z. -/
def parameterSlope (d : ℕ) (c z : ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => ((d : ℂ) * (orbitPoint d c z n) ^ (d - 1)) * parameterSlope d c z n + 1

@[simp] theorem parameterSlope_zero (d : ℕ) (c z : ℂ) : parameterSlope d c z 0 = 0 := rfl

theorem parameterSlope_succ (d : ℕ) (c z : ℂ) (n : ℕ) :
    parameterSlope d c z (n + 1) =
      ((d : ℂ) * (orbitPoint d c z n) ^ (d - 1)) * parameterSlope d c z n + 1 := rfl

theorem hasDerivAt_parameterOrbit (d : ℕ) (c z : ℂ) (n : ℕ) :
    HasDerivAt (fun t : ℂ => orbitPoint d t z n) (parameterSlope d c z n) c := by
  induction n with
  | zero => simpa using (hasDerivAt_const (x := c) z)
  | succ n ih =>
      rw [parameterSlope_succ]
      have hf : (fun t : ℂ => orbitPoint d t z (n + 1)) =
          ((fun t : ℂ => orbitPoint d t z n) ^ d + id) := by
        funext t
        simp only [orbitPoint_succ, Pi.add_apply, Pi.pow_apply, id_eq]
      rw [hf]
      exact (ih.pow d).add (hasDerivAt_id c)

theorem deriv_criticalOrbit (d : ℕ) (c : ℂ) (n : ℕ) :
    deriv (fun t : ℂ => criticalOrbit d t n) c = parameterSlope d c 0 n :=
  (hasDerivAt_parameterOrbit d c 0 n).deriv

theorem differentiable_criticalOrbit (d n : ℕ) :
    Differentiable ℂ (fun c : ℂ => criticalOrbit d c n) :=
  fun c => (hasDerivAt_parameterOrbit d c 0 n).differentiableAt

/-- Holomorphy in both the parameter and the initial point, jointly. -/
theorem analyticAt_orbitPoint_joint (d n : ℕ) (p : ℂ × ℂ) :
    AnalyticAt ℂ (fun x : ℂ × ℂ => orbitPoint d x.1 x.2 n) p := by
  induction n with
  | zero => simpa only [orbitPoint_zero] using
      (analyticAt_snd : AnalyticAt ℂ (fun x : ℂ × ℂ => x.2) p)
  | succ n ih =>
      have hf : (fun x : ℂ × ℂ => orbitPoint d x.1 x.2 (n + 1)) =
          ((fun x : ℂ × ℂ => orbitPoint d x.1 x.2 n) ^ d + Prod.fst) := by
        funext x
        simp only [orbitPoint_succ, Pi.add_apply, Pi.pow_apply]
      rw [hf]
      exact (ih.pow d).add analyticAt_fst

theorem continuous_orbitPoint_joint (d n : ℕ) :
    Continuous (fun x : ℂ × ℂ => orbitPoint d x.1 x.2 n) :=
  continuous_iff_continuousAt.2 fun p => (analyticAt_orbitPoint_joint d n p).continuousAt

/-- Holomorphy in parameter alone (critical orbit). -/
theorem analyticAt_criticalOrbit (d n : ℕ) (c : ℂ) :
    AnalyticAt ℂ (fun t : ℂ => criticalOrbit d t n) c := by
  induction n with
  | zero => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) c)
  | succ n ih =>
      have hf : (fun t : ℂ => criticalOrbit d t (n + 1)) =
          ((fun t : ℂ => criticalOrbit d t n) ^ d + id) := by
        funext t
        simp only [criticalOrbit_succ, Pi.add_apply, Pi.pow_apply, id_eq]
      rw [hf]
      exact (ih.pow d).add analyticAt_id

/-- Joint continuity of the multiplier chain product. -/
theorem continuous_cycleMultiplier_joint (d n : ℕ) :
    Continuous (fun x : ℂ × ℂ => cycleMultiplier d x.1 x.2 n) := by
  unfold cycleMultiplier
  apply continuous_finsetProd
  intro i hi
  have h := (continuous_const : Continuous fun _ : ℂ × ℂ => (d : ℂ)).mul
    ((continuous_orbitPoint_joint d i).pow (d - 1))
  have hf : (fun x : ℂ × ℂ => (d : ℂ) * orbitPoint d x.1 x.2 i ^ (d - 1)) =
      ((fun _ : ℂ × ℂ => (d : ℂ)) * (fun x : ℂ × ℂ => orbitPoint d x.1 x.2 i) ^ (d - 1)) := by
    funext x
    simp only [Pi.mul_apply, Pi.pow_apply]
  rw [hf]
  exact h

/-- Joint continuity of the parameter derivative recursion. -/
theorem continuous_parameterSlope_joint (d n : ℕ) :
    Continuous (fun x : ℂ × ℂ => parameterSlope d x.1 x.2 n) := by
  induction n with
  | zero => simpa using (continuous_const : Continuous fun _ : ℂ × ℂ => (0 : ℂ))
  | succ n ih =>
      have hf : (fun x : ℂ × ℂ => parameterSlope d x.1 x.2 (n + 1)) =
          ((fun _ : ℂ × ℂ => (d : ℂ)) * (fun x : ℂ × ℂ => orbitPoint d x.1 x.2 n) ^ (d - 1) *
            (fun x : ℂ × ℂ => parameterSlope d x.1 x.2 n) + (fun _ : ℂ × ℂ => 1)) := by
        funext x
        simp only [parameterSlope_succ, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
      rw [hf]
      exact (((continuous_const : Continuous fun _ : ℂ × ℂ => (d : ℂ)).mul
        ((continuous_orbitPoint_joint d n).pow (d - 1))).mul ih).add continuous_const

/-- A positive period, not necessarily minimal. -/
def PeriodicPointOfPeriod (d : ℕ) (c z : ℂ) (n : ℕ) : Prop :=
  0 < n ∧ orbitPoint d c z n = z

/-- An actual point of exact (minimal) positive period. -/
def ExactPeriodicPoint (d : ℕ) (c z : ℂ) (n : ℕ) : Prop :=
  0 < n ∧ Function.minimalPeriod (criticalIter d c) z = n

theorem ExactPeriodicPoint.periodic {d : ℕ} {c z : ℂ} {n : ℕ}
    (h : ExactPeriodicPoint d c z n) : PeriodicPointOfPeriod d c z n := by
  refine ⟨h.1, ?_⟩
  have hx := Function.iterate_minimalPeriod (f := criticalIter d c) (x := z)
  rw [h.2] at hx
  exact hx

theorem periodicPoint_minimalPeriod {d : ℕ} {c z : ℂ} {n : ℕ}
    (h : PeriodicPointOfPeriod d c z n) :
    ExactPeriodicPoint d c z (Function.minimalPeriod (criticalIter d c) z) := by
  exact ⟨(show IsPeriodicPt (criticalIter d c) n z from h.2).minimalPeriod_pos h.1, rfl⟩

/-- A superattracting center of exact period n, defined by the critical point itself. -/
def IsCenter (d : ℕ) (c : ℂ) (n : ℕ) : Prop := ExactPeriodicPoint d c 0 n

/-- Existence of a genuine attracting periodic orbit; positive period can be nonminimal. -/
def HasAttractingCycle (d : ℕ) (c : ℂ) : Prop :=
  ∃ n : ℕ, ∃ z : ℂ, PeriodicPointOfPeriod d c z n ∧ ‖cycleMultiplier d c z n‖ < 1

/-- A neutral periodic orbit (unit multiplier modulus). -/
def HasNeutralCycle (d : ℕ) (c : ℂ) : Prop :=
  ∃ n : ℕ, ∃ z : ℂ, PeriodicPointOfPeriod d c z n ∧ ‖cycleMultiplier d c z n‖ = 1

/-- The hypothesis used in the all-repelling case of the dynamical census. -/
def AllFiniteCyclesRepelling (d : ℕ) (c : ℂ) : Prop :=
  ∀ n : ℕ, ∀ z : ℂ, PeriodicPointOfPeriod d c z n → 1 < ‖cycleMultiplier d c z n‖

theorem cycle_census (d : ℕ) (c : ℂ) :
    HasAttractingCycle d c ∨ HasNeutralCycle d c ∨ AllFiniteCyclesRepelling d c := by
  classical
  by_cases ha : HasAttractingCycle d c
  · exact Or.inl ha
  by_cases hn : HasNeutralCycle d c
  · exact Or.inr (Or.inl hn)
  refine Or.inr (Or.inr ?_)
  intro n z hp
  have hle : 1 ≤ ‖cycleMultiplier d c z n‖ := le_of_not_gt fun h => ha ⟨n, z, hp, h⟩
  exact lt_of_le_of_ne hle (fun he => hn ⟨n, z, hp, he.symm⟩)

/-- A multiplier in degree at least two vanishes exactly when that orbit segment hits 0. -/
theorem cycleMultiplier_eq_zero_iff {d : ℕ} (hd : 2 ≤ d) (c z : ℂ) (n : ℕ) :
    cycleMultiplier d c z n = 0 ↔ ∃ i < n, orbitPoint d c z i = 0 := by
  rw [cycleMultiplier, Finset.prod_eq_zero_iff]
  have hcast : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : d - 1 ≠ 0 := by omega
  constructor
  · rintro ⟨i, hi, hz⟩
    exact ⟨i, Finset.mem_range.1 hi,
      (pow_eq_zero_iff hpow).1 ((mul_eq_zero.mp hz).resolve_left hcast)⟩
  · rintro ⟨i, hi, hz⟩
    exact ⟨i, Finset.mem_range.2 hi, by rw [hz, zero_pow hpow, mul_zero]⟩

theorem IsCenter.multiplier_zero {d : ℕ} (hd : 2 ≤ d) {c : ℂ} {n : ℕ}
    (h : IsCenter d c n) : cycleMultiplier d c 0 n = 0 :=
  (cycleMultiplier_eq_zero_iff hd c 0 n).2 ⟨0, h.1, orbitPoint_zero d c 0⟩

theorem IsCenter.hasAttractingCycle {d : ℕ} (hd : 2 ≤ d) {c : ℂ} {n : ℕ}
    (h : IsCenter d c n) : HasAttractingCycle d c := by
  refine ⟨n, 0, ExactPeriodicPoint.periodic h, ?_⟩
  rw [h.multiplier_zero hd, norm_zero]
  norm_num

/-- If an exact periodic cycle has multiplier zero, its parameter is a center of that period. -/
theorem center_of_zeroMultiplier {d : ℕ} (hd : 2 ≤ d) {c z : ℂ} {n : ℕ}
    (h : ExactPeriodicPoint d c z n) (hm : cycleMultiplier d c z n = 0) : IsCenter d c n := by
  obtain ⟨i, hi, hz⟩ := (cycleMultiplier_eq_zero_iff hd c z n).1 hm
  refine ⟨h.1, ?_⟩
  have hp : z ∈ periodicPts (criticalIter d c) :=
    mk_mem_periodicPts h.1 (show IsPeriodicPt (criticalIter d c) n z from h.periodic.2)
  have := minimalPeriod_apply_iterate hp i
  rw [show (criticalIter d c)^[i] z = 0 from hz, h.2] at this
  exact this

/-- A periodic orbit is bounded, as it consists of finitely many distinct values. -/
theorem periodicPoint_bounded_orbit {d : ℕ} {c z : ℂ} {n : ℕ}
    (h : PeriodicPointOfPeriod d c z n) : Bornology.IsBounded (Set.range fun k => orbitPoint d c z k) := by
  have hp : IsPeriodicPt (criticalIter d c) n z := h.2
  refine (Finset.finite_toSet (Finset.range n)).image (fun k => orbitPoint d c z k) |>.isBounded.subset ?_
  rintro w ⟨k, rfl⟩
  exact ⟨k % n, Finset.mem_range.2 (Nat.mod_lt k h.1), hp.iterate_mod_apply k⟩

theorem IsCenter.mem_multibrotSet {d : ℕ} {c : ℂ} {n : ℕ} (h : IsCenter d c n) :
    c ∈ multibrotSet d := by
  rw [mem_multibrotSet_iff_bounded]
  exact periodicPoint_bounded_orbit (ExactPeriodicPoint.periodic h)

/-! ## Actual analytic persistence of periodic points -/

private theorem continuous_scalarCLM :
    Continuous (fun a : ℂ => ContinuousLinearMap.toSpanSingleton ℂ a) :=
  (ContinuousLinearMap.toSpanSingletonCLE : ℂ ≃L[ℂ] (ℂ →L[ℂ] ℂ)).continuous

private theorem scalarCLM_invertible {a : ℂ} (ha : a ≠ 0) :
    (ContinuousLinearMap.toSpanSingleton ℂ a).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.toSpanSingleton ℂ a⁻¹)
  · apply ContinuousLinearMap.ext
    intro v
    change (v * a⁻¹) * a = v
    rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
  · apply ContinuousLinearMap.ext
    intro v
    change (v * a) * a⁻¹ = v
    rw [mul_assoc, mul_inv_cancel₀ ha, mul_one]

/-- A periodic point whose multiplier is not 1 has a locally defined continuing branch.
This is the actual implicit-function theorem for the joint orbit family, not a dynamical axiom. -/
theorem exists_periodic_branch {d n : ℕ} {c z : ℂ}
    (hfix : orbitPoint d c z n = z) (hm : cycleMultiplier d c z n ≠ 1) :
    ∃ ψ : ℂ → ℂ, ψ c = z ∧ ContinuousAt ψ c ∧
      (∀ᶠ t in 𝓝 c, orbitPoint d t (ψ t) n = ψ t) := by
  let F : ℂ → ℂ → ℂ := fun x y => orbitPoint d x y n - y
  let A : ℂ → ℂ → ℂ →L[ℂ] ℂ := fun x y =>
    ContinuousLinearMap.toSpanSingleton ℂ (parameterSlope d x y n)
  let B : ℂ → ℂ → ℂ →L[ℂ] ℂ := fun x y =>
    ContinuousLinearMap.toSpanSingleton ℂ (cycleMultiplier d x y n - 1)
  have hA : ∀ᶠ v in 𝓝 (c, z), HasFDerivAt (F · v.2) (A v.1 v.2) v.1 :=
    Eventually.of_forall fun v => ((hasDerivAt_parameterOrbit d v.1 v.2 n).sub_const v.2).hasFDerivAt
  have hB : ∀ᶠ v in 𝓝 (c, z), HasFDerivAt (F v.1 ·) (B v.1 v.2) v.2 :=
    Eventually.of_forall fun v => ((hasDerivAt_orbitPoint d v.1 v.2 n).sub (hasDerivAt_id' (x := v.2))).hasFDerivAt
  have hcA : ContinuousAt (Function.uncurry A) (c, z) :=
    (continuous_scalarCLM.comp (continuous_parameterSlope_joint d n)).continuousAt
  have hcm : Continuous (fun v : ℂ × ℂ => cycleMultiplier d v.1 v.2 n - 1) := by
    have hf : (fun v : ℂ × ℂ => cycleMultiplier d v.1 v.2 n - 1) =
        ((fun v : ℂ × ℂ => cycleMultiplier d v.1 v.2 n) - (fun _ : ℂ × ℂ => 1)) := by
      funext v
      simp only [Pi.sub_apply]
    rw [hf]
    exact (continuous_cycleMultiplier_joint d n).sub continuous_const
  have hcB : ContinuousAt (Function.uncurry B) (c, z) :=
    (continuous_scalarCLM.comp hcm).continuousAt
  have hinv : (B c z).IsInvertible := scalarCLM_invertible (sub_ne_zero.mpr hm)
  let ψ := implicitFunctionOfBivariate hA hB hcA hcB hinv
  have hψ : ψ c = z :=
    (eventually_apply_eq_iff_implicitFunctionOfBivariate hA hB hcA hcB hinv).self_of_nhds.mp rfl
  have hcont : ContinuousAt ψ c := by
    change Tendsto ψ (𝓝 c) (𝓝 (ψ c))
    rw [hψ]
    exact tendsto_implicitFunctionOfBivariate hA hB hcA hcB hinv
  refine ⟨ψ, hψ, hcont, ?_⟩
  filter_upwards [eventually_apply_implicitFunctionOfBivariate hA hB hcA hcB hinv] with t ht
  change orbitPoint d t (ψ t) n - ψ t = orbitPoint d c z n - z at ht
  rw [hfix, sub_self] at ht
  exact sub_eq_zero.mp ht

/-- The locally continued branch of a simple periodic solution keeps exact period. -/
theorem exists_exactPeriodic_branch {d n : ℕ} {c z : ℂ}
    (h : ExactPeriodicPoint d c z n) (hm : cycleMultiplier d c z n ≠ 1) :
    ∃ ψ : ℂ → ℂ, ψ c = z ∧ ContinuousAt ψ c ∧
      (∀ᶠ t in 𝓝 c, ExactPeriodicPoint d t (ψ t) n) := by
  obtain ⟨ψ, hψ, hcψ, hper⟩ := exists_periodic_branch h.periodic.2 hm
  have hpair : ContinuousAt (fun t : ℂ => (t, ψ t)) c := continuous_id.continuousAt.prodMk hcψ
  have hdifferent : ∀ᶠ t in 𝓝 c, ∀ i ∈ Finset.range n, i ≠ 0 → orbitPoint d t (ψ t) i ≠ ψ t := by
    refine (Filter.eventually_all_finset (Finset.range n)).2 ?_
    intro i hi
    by_cases hi0 : i = 0
    · exact Eventually.of_forall fun _ hne => False.elim (hne hi0)
    have hneq : orbitPoint d c z i ≠ z := by
      intro he
      have hmin := (show IsPeriodicPt (criticalIter d c) i z from he).minimalPeriod_le (Nat.pos_of_ne_zero hi0)
      rw [h.2] at hmin
      exact (not_le_of_gt (Finset.mem_range.1 hi)) hmin
    have hcont : ContinuousAt (fun t => orbitPoint d t (ψ t) i) c :=
      (continuous_orbitPoint_joint d i).continuousAt.comp hpair
    have he := (hcont.ne_iff_eventually_ne hcψ).1 (by simpa only [hψ] using hneq)
    exact he.mono fun _ hne _ => hne
  refine ⟨ψ, hψ, hcψ, ?_⟩
  filter_upwards [hper, hdifferent] with t ht hdiff
  have hp : IsPeriodicPt (criticalIter d t) n (ψ t) := ht
  have hminpos := hp.minimalPeriod_pos h.1
  have hminle := hp.minimalPeriod_le h.1
  refine ⟨h.1, le_antisymm hminle ?_⟩
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  exact hdiff _ (Finset.mem_range.2 hlt') (Nat.ne_of_gt hminpos) (iterate_minimalPeriod (f := criticalIter d t) (x := ψ t))

/-- Attracting periodic orbits persist in a parameter neighborhood. -/
theorem attracting_cycle_persists {d n : ℕ} {c z : ℂ}
    (h : PeriodicPointOfPeriod d c z n) (ha : ‖cycleMultiplier d c z n‖ < 1) :
    ∀ᶠ t in 𝓝 c, ∃ w : ℂ, PeriodicPointOfPeriod d t w n ∧ ‖cycleMultiplier d t w n‖ < 1 := by
  have hm : cycleMultiplier d c z n ≠ 1 := by
    intro he
    rw [he, norm_one] at ha
    exact (lt_irrefl 1) ha
  obtain ⟨ψ, hψ, hcψ, hper⟩ := exists_periodic_branch h.2 hm
  have hpair : ContinuousAt (fun t : ℂ => (t, ψ t)) c := continuous_id.continuousAt.prodMk hcψ
  have hcont : ContinuousAt (fun t : ℂ => cycleMultiplier d t (ψ t) n) c :=
    (continuous_cycleMultiplier_joint d n).continuousAt.comp hpair
  have hmem : {u : ℂ | ‖u‖ < 1} ∈ 𝓝 (cycleMultiplier d c (ψ c) n) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa only [Set.mem_ofPred_eq, hψ] using ha)
  have hsmall := hcont.preimage_mem_nhds hmem
  filter_upwards [hper, hsmall] with t ht hsmallt
  exact ⟨ψ t, ⟨h.1, ht⟩, hsmallt⟩

/-- The set of parameters possessing an attracting cycle is open, in arbitrary degree. -/
theorem isOpen_hasAttractingCycle (d : ℕ) : IsOpen {c : ℂ | HasAttractingCycle d c} := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro c ⟨n, z, hp, ha⟩
  filter_upwards [attracting_cycle_persists hp ha] with t ht
  obtain ⟨w, hw, hmult⟩ := ht
  exact ⟨n, w, hw, hmult⟩

/-- The multiplier is jointly holomorphic in the parameter and initial point. -/
theorem analyticAt_cycleMultiplier_joint (d n : ℕ) (p : ℂ × ℂ) :
    AnalyticAt ℂ (fun x : ℂ × ℂ => cycleMultiplier d x.1 x.2 n) p := by
  induction n with
  | zero => simpa only [cycleMultiplier_zero] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ × ℂ => (1 : ℂ)) p)
  | succ n ih =>
      have hf : (fun x : ℂ × ℂ => cycleMultiplier d x.1 x.2 (n + 1)) =
          ((fun _ : ℂ × ℂ => (d : ℂ)) * (fun x : ℂ × ℂ => orbitPoint d x.1 x.2 n) ^ (d - 1) *
            (fun x : ℂ × ℂ => cycleMultiplier d x.1 x.2 n)) := by
        funext x
        simp only [cycleMultiplier_succ, Pi.mul_apply, Pi.pow_apply]
      rw [hf]
      exact ((analyticAt_const : AnalyticAt ℂ (fun _ : ℂ × ℂ => (d : ℂ)) p).mul
        ((analyticAt_orbitPoint_joint d n p).pow (d - 1))).mul ih

/-- At any simple periodic-point root the continuing branch is genuinely holomorphic. -/
theorem exists_analytic_periodic_branch {d n : ℕ} {c z : ℂ}
    (hfix : orbitPoint d c z n = z) (hm : cycleMultiplier d c z n ≠ 1) :
    ∃ ψ : ℂ → ℂ, ψ c = z ∧ AnalyticAt ℂ ψ c ∧
      (∀ᶠ t in 𝓝 c, orbitPoint d t (ψ t) n = ψ t) := by
  let G : ℂ × ℂ → ℂ := fun p => orbitPoint d p.1 p.2 n - p.2
  have hG : AnalyticAt ℂ G (c, z) := by
    have hf : G = (fun p : ℂ × ℂ => orbitPoint d p.1 p.2 n) - Prod.snd := by
      funext p
      simp only [G, Pi.sub_apply]
    rw [hf]
    exact (analyticAt_orbitPoint_joint d n (c, z)).sub analyticAt_snd
  have hcd : ContDiffAt ℂ ω G (c, z) := hG.contDiffAt
  have hcomp : HasFDerivAt (G ∘ fun w : ℂ => (c, w))
      (fderiv ℂ G (c, z) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) z :=
    hG.differentiableAt.hasFDerivAt.comp z (hasFDerivAt_prodMk_right c z)
  have hscalar : HasFDerivAt (G ∘ fun w : ℂ => (c, w))
      (ContinuousLinearMap.toSpanSingleton ℂ (cycleMultiplier d c z n - 1)) z :=
    ((hasDerivAt_orbitPoint d c z n).sub (hasDerivAt_id' (x := z))).hasFDerivAt
  have hE := hcomp.unique hscalar
  have hinv : (fderiv ℂ G (c, z) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible :=
    hE.symm ▸ scalarCLM_invertible (sub_ne_zero.mpr hm)
  let ψ := hcd.implicitFunction (by simp : (ω : ℕ∞ω) ≠ 0) hinv
  refine ⟨ψ, hcd.implicitFunction_apply_self _ _,
    (hcd.contDiffAt_implicitFunction (by simp) hinv).analyticAt, ?_⟩
  filter_upwards [hcd.eventually_apply_implicitFunction (by simp) hinv] with t ht
  change orbitPoint d t (ψ t) n - ψ t = orbitPoint d c z n - z at ht
  rw [hfix, sub_self] at ht
  exact sub_eq_zero.mp ht

/-- The multiplier evaluated along a holomorphic periodic-point branch is holomorphic. -/
theorem analyticAt_branch_multiplier {d n : ℕ} {ψ : ℂ → ℂ} {c : ℂ}
    (hψ : AnalyticAt ℂ ψ c) : AnalyticAt ℂ (fun t => cycleMultiplier d t (ψ t) n) c := by
  have hpair : AnalyticAt ℂ (fun t : ℂ => (t, ψ t)) c := analyticAt_id.prod hψ
  exact AnalyticAt.comp (f := fun t : ℂ => (t, ψ t))
    (analyticAt_cycleMultiplier_joint d n (c, ψ c)) hpair

/-- A nonconstant analytic multiplier branch crossing the unit circle gives nearby attracting
parameters. The local nonconstancy assumption is explicit; it is not a global MLC hypothesis. -/
theorem neutral_branch_mem_closure_attracting {d n : ℕ} {ψ : ℂ → ℂ} {c : ℂ}
    (hn : 0 < n) (hψ : AnalyticAt ℂ ψ c)
    (hfix : ∀ᶠ t in 𝓝 c, orbitPoint d t (ψ t) n = ψ t)
    (hneutral : ‖cycleMultiplier d c (ψ c) n‖ = 1)
    (hnc : ¬ ∀ᶠ t in 𝓝 c, cycleMultiplier d t (ψ t) n = cycleMultiplier d c (ψ c) n) :
    c ∈ closure {t : ℂ | HasAttractingCycle d t} := by
  let g : ℂ → ℂ := fun t => cycleMultiplier d t (ψ t) n
  have hmap : 𝓝 (g c) ≤ map g (𝓝 c) :=
    ((analyticAt_branch_multiplier hψ).eventually_constant_or_nhds_le_map_nhds).resolve_left hnc
  rw [mem_closure_iff_nhds]
  intro U hU
  let V : Set ℂ := U ∩ {t | orbitPoint d t (ψ t) n = ψ t}
  have hV : V ∈ 𝓝 c := inter_mem hU hfix
  have him : g '' V ∈ 𝓝 (g c) := hmap (image_mem_map hV)
  have hcunit : g c ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ (by norm_num : (1 : ℝ) ≠ 0), mem_closedBall_zero_iff]
    exact hneutral.le
  obtain ⟨w, ⟨t, ht, rfl⟩, hw⟩ := (mem_closure_iff_nhds.1 hcunit) (g '' V) him
  exact ⟨t, ht.1, n, ψ t, ⟨hn, ht.2⟩, mem_ball_zero_iff.1 hw⟩

/-! ## Large-parameter growth and finite-period algebra -/

theorem PeriodicPointOfPeriod.iterate {d n : ℕ} {c z : ℂ}
    (h : PeriodicPointOfPeriod d c z n) (i : ℕ) :
    PeriodicPointOfPeriod d c (orbitPoint d c z i) n :=
  ⟨h.1, (show IsPeriodicPt (criticalIter d c) n z from h.2).apply_iterate i⟩

/-- Any finite periodic point stays inside the elementary escape disk for its parameter. -/
theorem norm_periodicPoint_le_max {d n : ℕ} (hd : 2 ≤ d) {c z : ℂ}
    (h : PeriodicPointOfPeriod d c z n) : ‖z‖ ≤ max 2 ‖c‖ := by
  by_contra hn
  have hl : max 2 ‖c‖ < ‖z‖ := lt_of_not_ge hn
  have hz2 : 2 < ‖z‖ := (le_max_left _ _).trans_lt hl
  have hc : ‖c‖ ≤ ‖z‖ := (le_max_right _ _).trans hl.le
  have hr : 1 < ‖z‖ - 1 := by linarith
  have he := escape hd hr.le hc (by linarith) n
  change (‖z‖ - 1)^n * ‖z‖ ≤ ‖orbitPoint d c z n‖ at he
  rw [h.2] at he
  have hpw : 1 < (‖z‖ - 1)^n := one_lt_pow₀ hr (Nat.ne_of_gt h.1)
  have hzpos : 0 < ‖z‖ := by linarith
  nlinarith [mul_pos (sub_pos.2 hpw) hzpos]

/-- For sufficiently large parameter modulus every periodic point has arbitrarily large modulus. -/
theorem norm_periodicPoint_gt_of_large_parameter {d n : ℕ} (hd : 2 ≤ d) {c z : ℂ}
    (h : PeriodicPointOfPeriod d c z n) {L : ℝ} (_hL : 0 ≤ L)
    (hc : max 8 (2 * L ^ d) < ‖c‖) : L < ‖z‖ := by
  by_contra hnot
  have hz : ‖z‖ ≤ L := le_of_not_gt hnot
  have hc8 : 8 < ‖c‖ := (le_max_left _ _).trans_lt hc
  have hcL : 2 * L ^ d < ‖c‖ := (le_max_right _ _).trans_lt hc
  let w := criticalIter d c z
  have hnorm1 : ‖c‖ - ‖z‖ ^ d ≤ ‖w‖ := by
    have ht := norm_sub_le w (z ^ d)
    rw [show w - z ^ d = c by simp [w, criticalIter], norm_pow] at ht
    linarith
  have hzpow : ‖z‖ ^ d ≤ L ^ d := pow_le_pow_left₀ (norm_nonneg _) hz d
  have hw : ‖c‖ / 2 < ‖w‖ := by linarith
  have hw1 : 1 ≤ ‖w‖ := by linarith
  have hw4 : 4 < ‖w‖ := by linarith
  have hw2 : ‖w‖ ^ 2 ≤ ‖w‖ ^ d := pow_le_pow_right₀ hw1 hd
  let v := criticalIter d c w
  have hnorm2 : ‖w‖ ^ d - ‖c‖ ≤ ‖v‖ := by
    have ht := norm_sub_le v c
    rw [show v - c = w ^ d by simp [v, criticalIter], norm_pow] at ht
    linarith
  have hv : ‖c‖ < ‖v‖ := by
    nlinarith [mul_pos (sub_pos.2 hw4) (by linarith : 0 < ‖w‖)]
  have hvper : PeriodicPointOfPeriod d c v n := by
    have he : orbitPoint d c z 2 = v := by
      simp [orbitPoint, Function.iterate_succ_apply', v, w]
    rw [← he]
    exact h.iterate 2
  have hb := norm_periodicPoint_le_max hd hvper
  rw [max_eq_right (by linarith : (2 : ℝ) ≤ ‖c‖)] at hb
  exact (not_lt_of_ge hb) hv

/-- Quantitative multiplier lower bound on any positive-period orbit at a large parameter. -/
theorem norm_periodicMultiplier_ge_of_large_parameter {d n : ℕ} (hd : 2 ≤ d)
    {c z : ℂ} (h : PeriodicPointOfPeriod d c z n) {L : ℝ} (hL : 0 ≤ L)
    (hc : max 8 (2 * L ^ d) < ‖c‖) :
    ((d : ℝ) * L ^ (d - 1)) ^ n ≤ ‖cycleMultiplier d c z n‖ := by
  rw [cycleMultiplier, Complex.norm_prod]
  calc
    ((d : ℝ) * L ^ (d - 1)) ^ n = ∏ i ∈ Finset.range n, (d : ℝ) * L ^ (d - 1) := by simp
    _ ≤ ∏ i ∈ Finset.range n, ‖(d : ℂ) * orbitPoint d c z i ^ (d - 1)‖ := by
      apply Finset.prod_le_prod₀
      · intro i hi
        positivity
      · intro i hi
        have hz := (norm_periodicPoint_gt_of_large_parameter hd (h.iterate i) hL hc).le
        rw [norm_mul, Complex.norm_natCast, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hz _) (Nat.cast_nonneg _)

/-- The multipliers of all fixed-period cycles diverge uniformly as |c| tends to infinity.
This is the elementary growth input for ruling out constant algebraic multiplier branches. -/
theorem periodic_multiplier_large_parameter {d n : ℕ} (hd : 2 ≤ d) (hn : 0 < n) (A : ℝ) :
    ∃ R : ℝ, ∀ c z : ℂ, R < ‖c‖ → PeriodicPointOfPeriod d c z n →
      A < ‖cycleMultiplier d c z n‖ := by
  let L := max 1 (A + 1)
  have hL1 : 1 ≤ L := le_max_left _ _
  have hLA : A < L := (lt_add_one A).trans_le (le_max_right _ _)
  refine ⟨max 8 (2 * L ^ d), ?_⟩
  intro c z hc h
  have hl := norm_periodicMultiplier_ge_of_large_parameter hd h (by linarith : 0 ≤ L) hc
  have hLp : L ≤ L ^ (d - 1) := by
    simpa using (pow_le_pow_right₀ hL1 (show 1 ≤ d - 1 by omega))
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hb : L ≤ (d : ℝ) * L ^ (d - 1) := hLp.trans <| by
    simpa using mul_le_mul_of_nonneg_right hd1 (pow_nonneg (by linarith : 0 ≤ L) _)
  have hb1 : 1 ≤ (d : ℝ) * L ^ (d - 1) := hL1.trans hb
  have hbn : (d : ℝ) * L ^ (d - 1) ≤ ((d : ℝ) * L ^ (d - 1)) ^ n := by
    simpa using (pow_le_pow_right₀ hb1 (show 1 ≤ n by omega))
  exact hLA.trans_le (hb.trans (hbn.trans hl))

@[simp] theorem cycleMultiplier_one (d : ℕ) (c z : ℂ) :
    cycleMultiplier d c z 1 = (d : ℂ) * z ^ (d - 1) := by
  simp [cycleMultiplier]

/-- Every neutral fixed point of our actual degree-d family can be approached by attracting
fixed points, including multiplier 1 (where the simple-root IFT does not apply). -/
theorem neutral_fixedPoint_mem_closure_attracting {d : ℕ} (hd : 2 ≤ d) {c z : ℂ}
    (hfix : criticalIter d c z = z) (hneutral : ‖cycleMultiplier d c z 1‖ = 1) :
    c ∈ closure {t : ℂ | HasAttractingCycle d t} := by
  let path : ℝ → ℂ := fun t => (t : ℂ) * z - ((t : ℂ) * z) ^ d
  have hpath : Continuous path := by
    unfold path
    fun_prop
  have hp1 : path 1 = c := by
    have hc : c = z - z ^ d := (eq_sub_iff_add_eq).2 (by simpa [criticalIter, add_comm] using hfix)
    simpa [path] using hc.symm
  have h1 : (1 : ℝ) ∈ closure (Ico 0 1) := by
    rw [closure_Ico (by norm_num : (0 : ℝ) ≠ 1)]
    norm_num
  have hcpath := mem_closure_image (f := path) (x := 1) hpath.continuousAt h1
  rw [hp1] at hcpath
  apply closure_mono _ hcpath
  rintro t ⟨r, hr, rfl⟩
  let a : ℂ := (r : ℂ) * z
  have hfixa : orbitPoint d (path r) a 1 = a := by
    rw [show (1 : ℕ) = 0 + 1 by decide, orbitPoint_succ, orbitPoint_zero]
    change a ^ d + (a - a ^ d) = a
    ring
  refine ⟨1, a, ⟨by omega, hfixa⟩, ?_⟩
  have he : (d : ℂ) * a ^ (d - 1) = ((r : ℂ) ^ (d - 1)) * ((d : ℂ) * z ^ (d - 1)) := by
    dsimp [a]
    rw [mul_pow]
    ring
  rw [cycleMultiplier_one] at hneutral ⊢
  rw [he, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1, hneutral, mul_one]
  exact pow_lt_one₀ hr.1 hr.2 (by omega)

/-! ## The critical orbit as a parameter polynomial; finiteness of the centers -/

open Polynomial in
/-- The parameter polynomial giving the n-th critical iterate. -/
noncomputable def criticalOrbitPolynomial (d : ℕ) : ℕ → Polynomial ℂ
  | 0 => 0
  | n + 1 => (criticalOrbitPolynomial d n) ^ d + X

@[simp] theorem eval_criticalOrbitPolynomial (d n : ℕ) (c : ℂ) :
    (criticalOrbitPolynomial d n).eval c = criticalOrbit d c n := by
  induction n with
  | zero => simp [criticalOrbitPolynomial]
  | succ n ih => simp [criticalOrbitPolynomial, criticalOrbit_succ, ih]

open Polynomial in
/-- For d≥2 and positive n, the critical-orbit parameter polynomial is monic of degree d^(n−1). -/
theorem monic_degree_criticalOrbitPolynomial {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    (criticalOrbitPolynomial d (n + 1)).Monic ∧
      (criticalOrbitPolynomial d (n + 1)).natDegree = d ^ n := by
  induction n with
  | zero =>
      have h : criticalOrbitPolynomial d 1 = X := by
        simp [criticalOrbitPolynomial, zero_pow (show d ≠ 0 by omega)]
      rw [h]
      exact ⟨monic_X, by simp⟩
  | succ n ih =>
      let P := criticalOrbitPolynomial d (n + 1)
      have hm : P.Monic := ih.1
      have hdeg : P.natDegree = d ^ n := ih.2
      have hpdeg : (P ^ d).natDegree = d * P.natDegree := hm.natDegree_pow d
      have hlt : (X : Polynomial ℂ).natDegree < (P ^ d).natDegree := by
        rw [natDegree_X, hpdeg, hdeg]
        have hpos : 0 < d ^ n := pow_pos (by omega) _
        exact (show 1 < d by omega).trans_le (Nat.le_mul_of_pos_right d hpos)
      change (P ^ d + X).Monic ∧ (P ^ d + X).natDegree = d ^ (n + 1)
      refine ⟨(hm.pow d).add_of_left (degree_lt_degree hlt), ?_⟩
      rw [natDegree_add_eq_left_of_natDegree_lt hlt, hpdeg, hdeg, pow_succ, mul_comm]

/-- There are only finitely many parameters whose critical orbit returns at a given positive time. -/
theorem finite_criticalOrbit_zero {d n : ℕ} (hd : 2 ≤ d) (hn : 0 < n) :
    Set.Finite {c : ℂ | criticalOrbit d c n = 0} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hm := (monic_degree_criticalOrbitPolynomial hd m).1
  have hnonzero : criticalOrbitPolynomial d (m + 1) ≠ 0 := hm.ne_zero
  have hfin := Polynomial.finite_setOfPred_isRoot hnonzero
  exact hfin.subset fun c hc => by
    change (criticalOrbitPolynomial d (m + 1)).eval c = 0
    rw [eval_criticalOrbitPolynomial]
    exact hc

/-- In particular exact-period centers form a finite set. -/
theorem finite_centers {d n : ℕ} (hd : 2 ≤ d) (hn : 0 < n) :
    Set.Finite {c : ℂ | IsCenter d c n} :=
  (finite_criticalOrbit_zero hd hn).subset fun _ hc => (ExactPeriodicPoint.periodic hc).2

/-! ## Algebraic multiplier relation, independent of the choice of a periodic branch -/

open Polynomial in
/-- Iteration polynomial with an arbitrary coefficient-ring parameter. -/
noncomputable def formalOrbit {R : Type*} [CommRing R] (d : ℕ) (a : R) : ℕ → Polynomial R
  | 0 => X
  | n + 1 => formalOrbit d a n ^ d + C a

open Polynomial in
noncomputable def formalMultiplier {R : Type*} [CommRing R] (d : ℕ) (a : R) : ℕ → Polynomial R
  | 0 => 1
  | n + 1 => (C (d : R) * formalOrbit d a n ^ (d - 1)) * formalMultiplier d a n

open Polynomial in
@[simp] theorem map_formalOrbit {R S : Type*} [CommRing R] [CommRing S]
    (ev : R →+* S) (d n : ℕ) (a : R) :
    (formalOrbit d a n).map ev = formalOrbit d (ev a) n := by
  induction n with
  | zero => simp [formalOrbit]
  | succ n ih => simp [formalOrbit, ih]

open Polynomial in
@[simp] theorem map_formalMultiplier {R S : Type*} [CommRing R] [CommRing S]
    (ev : R →+* S) (d n : ℕ) (a : R) :
    (formalMultiplier d a n).map ev = formalMultiplier d (ev a) n := by
  induction n with
  | zero => simp [formalMultiplier]
  | succ n ih => simp [formalMultiplier, ih]

open Polynomial in
@[simp] theorem eval_formalOrbit (d n : ℕ) (c z : ℂ) :
    (formalOrbit d c n).eval z = orbitPoint d c z n := by
  induction n with
  | zero => simp [formalOrbit]
  | succ n ih => simp [formalOrbit, orbitPoint_succ, ih]

open Polynomial in
@[simp] theorem eval_formalMultiplier (d n : ℕ) (c z : ℂ) :
    (formalMultiplier d c n).eval z = cycleMultiplier d c z n := by
  induction n with
  | zero => simp [formalMultiplier]
  | succ n ih => simp [formalMultiplier, cycleMultiplier_succ, ih]

open Polynomial in
theorem monic_degree_formalOrbit {R : Type*} [CommRing R] [Nontrivial R]
    {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (a : R) :
    (formalOrbit d a n).Monic ∧ (formalOrbit d a n).natDegree = d ^ n := by
  induction n with
  | zero => exact ⟨monic_X, by simp [formalOrbit]⟩
  | succ n ih =>
      let P := formalOrbit d a n
      have hm : P.Monic := ih.1
      have hdeg : P.natDegree = d ^ n := ih.2
      have hpdeg : (P ^ d).natDegree = d * P.natDegree := hm.natDegree_pow d
      have hlt : (C a : Polynomial R).natDegree < (P ^ d).natDegree := by
        rw [natDegree_C, hpdeg, hdeg]
        positivity
      change (P ^ d + C a).Monic ∧ (P ^ d + C a).natDegree = d ^ (n + 1)
      exact ⟨(hm.pow d).add_of_left (degree_lt_degree hlt), by
        rw [natDegree_add_eq_left_of_natDegree_lt hlt, hpdeg, hdeg, pow_succ, mul_comm]⟩

open Polynomial in
theorem monic_formalPeriodicEquation {R : Type*} [CommRing R] [Nontrivial R]
    {d n : ℕ} (hd : 2 ≤ d) (hn : 0 < n) (a : R) :
    (formalOrbit d a n - X).Monic := by
  obtain ⟨hm, hdeg⟩ := monic_degree_formalOrbit hd n a
  have hlt : (X : Polynomial R).natDegree < (formalOrbit d a n).natDegree := by
    rw [natDegree_X, hdeg]
    exact one_lt_pow₀ (by omega : 1 < d) hn.ne'
  exact hm.sub_of_left (degree_lt_degree hlt)

open Polynomial in
/-- Eliminate the periodic point by a single polynomial in c and the multiplier.
The outer variable is c and the inner coefficient variable is the multiplier. -/
noncomputable def multiplierResultant (d n : ℕ) : Polynomial (Polynomial ℂ) :=
  let a : Polynomial (Polynomial ℂ) := X
  let b : Polynomial (Polynomial ℂ) := C X
  let F := formalOrbit d a n - X
  let G := formalMultiplier d a n - C b
  F.resultant G

open Polynomial in
theorem eval_multiplierResultant_eq_zero_iff {d n : ℕ} (hd : 2 ≤ d) (hn : 0 < n)
    (c μ : ℂ) :
    ((multiplierResultant d n).map (evalRingHom μ)).eval c = 0 ↔
    ∃ z : ℂ, PeriodicPointOfPeriod d c z n ∧ cycleMultiplier d c z n = μ := by
  let a : Polynomial (Polynomial ℂ) := X
  let b : Polynomial (Polynomial ℂ) := C X
  let F := formalOrbit d a n - X
  let G := formalMultiplier d a n - C b
  let ev : Polynomial (Polynomial ℂ) →+* ℂ := (evalRingHom c).comp (mapRingHom (evalRingHom μ))
  have ha : ev a = c := by simp [ev, a]
  have hb : ev b = μ := by simp [ev, b]
  have hm : F.Monic := monic_formalPeriodicEquation hd hn a
  change ev (F.resultant G) = 0 ↔ _
  rw [← resultant_map_map F G F.natDegree G.natDegree ev]
  rw [← hm.natDegree_map ev]
  rw [resultant_eq_prod_eval (F.map ev) (G.map ev) G.natDegree natDegree_map_le
    (IsAlgClosed.splits _)]
  simp only [(hm.map ev).leadingCoeff, one_pow, one_mul, Multiset.prod_eq_zero_iff,
    Multiset.mem_map]
  constructor
  · rintro ⟨z, hz, hzg⟩
    have hzf := (mem_roots (hm.map ev).ne_zero).mp hz
    have hfe : (F.map ev).eval z = orbitPoint d c z n - z := by simp [F, ha]
    have hge : (G.map ev).eval z = cycleMultiplier d c z n - μ := by simp [G, ha, hb]
    change (F.map ev).eval z = 0 at hzf
    rw [hfe] at hzf
    rw [hge] at hzg
    exact ⟨z, ⟨hn, sub_eq_zero.mp hzf⟩, sub_eq_zero.mp hzg⟩
  · rintro ⟨z, hz, hzg⟩
    refine ⟨z, (mem_roots (hm.map ev).ne_zero).mpr ?_, ?_⟩
    · change (F.map ev).eval z = 0
      simp [F, ha, hz.2]
    · simp [G, ha, hb, hzg]

open Polynomial in
/-- Each specialized fixed-multiplier polynomial is nonzero, by large-parameter growth. -/
theorem multiplierResultant_specialization_ne_zero {d n : ℕ} (hd : 2 ≤ d) (hn : 0 < n)
    (μ : ℂ) : (multiplierResultant d n).map (evalRingHom μ) ≠ 0 := by
  obtain ⟨R, hR⟩ := periodic_multiplier_large_parameter hd hn ‖μ‖
  let c : ℂ := (max R 0 + 1 : ℝ)
  have hc : R < ‖c‖ := by
    dsimp [c]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [le_max_left R 0]
  intro hz
  have he : ((multiplierResultant d n).map (evalRingHom μ)).eval c = 0 := by simp [hz]
  obtain ⟨z, hz, hmult⟩ := (eval_multiplierResultant_eq_zero_iff hd hn c μ).mp he
  have hcontr := hR c z hc hz
  rw [hmult] at hcontr
  exact (lt_irrefl _ hcontr)

open Polynomial in
/-- For arbitrary positive period and fixed multiplier there are finitely many parameters.
In particular no analytic periodic branch can have a locally constant multiplier. -/
theorem finite_parameters_of_period_multiplier {d n : ℕ} (hd : 2 ≤ d) (hn : 0 < n)
    (μ : ℂ) : Set.Finite {c : ℂ | ∃ z : ℂ,
      PeriodicPointOfPeriod d c z n ∧ cycleMultiplier d c z n = μ} := by
  have hfin := Polynomial.finite_setOfPred_isRoot (multiplierResultant_specialization_ne_zero hd hn μ)
  exact hfin.subset fun c hc => (eval_multiplierResultant_eq_zero_iff hd hn c μ).mpr hc


open Polynomial in
/-- A fixed-degree polynomial cannot be tiny at a point with no nearby root unless it is
comparably tiny at every fixed nearby or distant point. Works even if leading coefficients vanish
in a parameter limit. -/
theorem norm_polynomial_eval_le_of_away_roots (p : Polynomial ℂ) (D : ℕ)
    (hdeg : p.natDegree ≤ D) (a b : ℂ) {ε : ℝ} (hε : 0 < ε)
    (haway : ∀ z ∈ p.roots, ε ≤ ‖a - z‖) :
    ‖p.eval b‖ ≤ (1 + ‖b - a‖ / ε) ^ D * ‖p.eval a‖ := by
  let L := 1 + ‖b - a‖ / ε
  have hL : 1 ≤ L := by
    dsimp [L]
    linarith [div_nonneg (norm_nonneg (b - a)) hε.le]
  have hfac (w : ℂ) : ‖p.eval w‖ =
      ‖p.leadingCoeff‖ * (p.roots.map fun z => ‖w - z‖).prod := by
    rw [(IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul]
    congr 1
    exact Multiset.norm_prod_map p.roots (fun z => w - z)
  have hper (z : ℂ) (hz : z ∈ p.roots) : ‖b - z‖ ≤ L * ‖a - z‖ := by
    calc
      ‖b - z‖ ≤ ‖b - a‖ + ‖a - z‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (b - a) (a - z)
      _ ≤ L * ‖a - z‖ := by
        have hmul := mul_le_mul_of_nonneg_left (haway z hz) (div_nonneg (norm_nonneg (b-a)) hε.le)
        rw [div_mul_cancel₀ _ hε.ne'] at hmul
        dsimp [L]
        rw [add_mul, one_mul]
        linarith
  have hprod := Multiset.prod_map_le_prod_map₀ (s := p.roots)
    (fun z => ‖b - z‖) (fun z => L * ‖a - z‖) (fun z _ => norm_nonneg _) hper
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate] at hprod
  have hpow : L ^ p.roots.card ≤ L ^ D :=
    pow_le_pow_right₀ hL (p.card_roots'.trans hdeg)
  calc
    ‖p.eval b‖ = ‖p.leadingCoeff‖ * (p.roots.map fun z => ‖b - z‖).prod := hfac b
    _ ≤ ‖p.leadingCoeff‖ * (L ^ p.roots.card * (p.roots.map fun z => ‖a - z‖).prod) :=
      mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = L ^ p.roots.card * ‖p.eval a‖ := by rw [hfac a]; ring
    _ ≤ L ^ D * ‖p.eval a‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)

open Polynomial in
/-- Evaluation at a fixed parameter c after specializing the multiplier is continuous in μ. -/
theorem continuous_eval_specialized_polynomial (p : Polynomial (Polynomial ℂ)) (c : ℂ) :
    Continuous (fun μ : ℂ => (p.map (evalRingHom μ)).eval c) := by
  have he : (fun μ : ℂ => (p.map (evalRingHom μ)).eval c) =
      fun μ => (p.eval (C c)).eval μ := by
    funext μ
    simpa using eval_map_apply (p := p) (evalRingHom μ) (C c)
  rw [he]
  exact (p.eval (C c)).continuous

open Polynomial in
/-- Every genuine neutral orbit of every degree d≥2 can be approximated by attracting parameters.
This includes multiplier 1 and arbitrary multiplicities of the periodic-point polynomial, without
an analytic branch hypothesis and without any dynamical density theorem. -/
theorem neutral_mem_closure_attracting {d : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (hneutral : HasNeutralCycle d c) : c ∈ closure {t : ℂ | HasAttractingCycle d t} := by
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
  have haway (μ : ℂ) (hμ : μ ∈ ball (0 : ℂ) 1) :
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
      exact ⟨a, haU, n, w, hw, by rw [hmw]; exact mem_ball_zero_iff.1 hμ⟩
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
  obtain ⟨μ, hμH, hμball⟩ := (mem_closure_iff_nhds.mp hμ₀) _ hUn
  have hnpos := haway μ hμball
  change 0 < ‖E μ b‖ - K * ‖E μ c‖ at hμH
  linarith

end GeneralMultibrot
