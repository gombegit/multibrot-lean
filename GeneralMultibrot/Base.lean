/-
Copyright notice: escape/compactness proofs adapted from Kaarel Kurik's
`mandelbrot-mlc`, MLC/Mandelbrot.lean, commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296.
The source is licensed under Apache-2.0; see the accompanying reference LICENSE.
Modified for arbitrary natural degree, including degrees zero and one.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! # Critical-orbit definition and elementary foundations for the Multibrot sets. -/

open Set Filter Topology Metric

namespace GeneralMultibrot

/-- The polynomial of degree parameter `d`, with parameter `c`. -/
def criticalIter (d : ℕ) (c z : ℂ) : ℂ := z ^ d + c

/-- The `n`-th point of the orbit starting at zero. -/
def criticalOrbit (d : ℕ) (c : ℂ) (n : ℕ) : ℂ := (criticalIter d c)^[n] 0

/-- The Multibrot set defined by boundedness of the critical orbit. -/
def multibrotSet (d : ℕ) : Set ℂ :=
  {c | Bornology.IsBounded (Set.range fun n : ℕ => (fun z : ℂ => z ^ d + c)^[n] 0)}

@[simp] theorem criticalOrbit_zero (d : ℕ) (c : ℂ) : criticalOrbit d c 0 = 0 := by
  simp [criticalOrbit]

theorem criticalOrbit_succ (d : ℕ) (c : ℂ) (n : ℕ) :
    criticalOrbit d c (n + 1) = (criticalOrbit d c n) ^ d + c := by
  simp only [criticalOrbit, Function.iterate_succ_apply', criticalIter]

@[simp] theorem criticalOrbit_one_of_pos {d : ℕ} (hd : 0 < d) (c : ℂ) :
    criticalOrbit d c 1 = c := by
  simp [criticalOrbit, criticalIter, zero_pow hd.ne']

theorem mem_multibrotSet_iff_bounded (d : ℕ) (c : ℂ) : c ∈ multibrotSet d ↔
    Bornology.IsBounded (Set.range fun n : ℕ => criticalOrbit d c n) := Iff.rfl

@[simp] theorem criticalOrbit_degree_zero_succ (c : ℂ) (n : ℕ) :
    criticalOrbit 0 c (n + 1) = 1 + c := by
  rw [criticalOrbit_succ, pow_zero]

@[simp] theorem multibrotSet_zero : multibrotSet 0 = Set.univ := by
  ext c
  simp only [Set.mem_univ, iff_true]
  rw [mem_multibrotSet_iff_bounded]
  refine isBounded_iff_forall_norm_le.2 ⟨‖1 + c‖, ?_⟩
  rintro z ⟨n, rfl⟩
  cases n with
  | zero => simp
  | succ n => simp

@[simp] theorem criticalOrbit_degree_one (c : ℂ) (n : ℕ) :
    criticalOrbit 1 c n = (n : ℂ) * c := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [criticalOrbit_succ, pow_one, ih, Nat.cast_succ, add_mul, one_mul]

@[simp] theorem multibrotSet_one : multibrotSet 1 = ({0} : Set ℂ) := by
  ext c
  rw [Set.mem_singleton_iff, mem_multibrotSet_iff_bounded]
  constructor
  · intro h
    by_contra hne
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 h
    have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt (C / ‖c‖)
    have hlt : C < (n : ℝ) * ‖c‖ := (div_lt_iff₀ hcpos).1 hn
    have hb := hC (criticalOrbit 1 c n) ⟨n, rfl⟩
    rw [criticalOrbit_degree_one, norm_mul, Complex.norm_natCast] at hb
    exact (not_lt_of_ge hb) hlt
  · intro hc
    subst c
    refine isBounded_iff_forall_norm_le.2 ⟨0, ?_⟩
    rintro z ⟨n, rfl⟩
    simp

/-- Growth once an iterate is outside a sufficiently large disk. -/
lemma escape {d : ℕ} (hd : 2 ≤ d) {c z : ℂ} {r : ℝ} (hr : 1 ≤ r)
    (hc : ‖c‖ ≤ ‖z‖) (hz : r + 1 ≤ ‖z‖) (k : ℕ) :
    r ^ k * ‖z‖ ≤ ‖(criticalIter d c)^[k] z‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      set w := (criticalIter d c)^[k] z
      have h1 : ‖z‖ ≤ ‖w‖ := by
        calc
          ‖z‖ = 1 * ‖z‖ := by simp
          _ ≤ r ^ k * ‖z‖ := mul_le_mul_of_nonneg_right (one_le_pow₀ hr) (norm_nonneg z)
          _ ≤ ‖w‖ := ih
      have hw : 1 ≤ ‖w‖ := by linarith
      have hpow : ‖w‖ ^ 2 ≤ ‖w‖ ^ d := pow_le_pow_right₀ hw hd
      have h2 : ‖w‖ ^ d - ‖c‖ ≤ ‖criticalIter d c w‖ := by
        have := norm_sub_le (w ^ d + c) c
        simp only [add_sub_cancel_right, norm_pow] at this
        unfold criticalIter
        linarith
      have h3 : r * ‖w‖ ≤ ‖w‖ ^ 2 - ‖c‖ := by
        have hcw := hc.trans h1
        have hz' := hz.trans h1
        nlinarith [mul_nonneg (show 0 ≤ ‖w‖ - (r + 1) by linarith) (norm_nonneg w)]
      calc
        r ^ (k + 1) * ‖z‖ = r * (r ^ k * ‖z‖) := by ring
        _ ≤ r * ‖w‖ := by gcongr
        _ ≤ ‖w‖ ^ 2 - ‖c‖ := h3
        _ ≤ ‖w‖ ^ d - ‖c‖ := sub_le_sub_right hpow _
        _ ≤ ‖criticalIter d c w‖ := h2

lemma not_mem_multibrotSet_of_escape {d : ℕ} (hd : 2 ≤ d) {c : ℂ} {n : ℕ}
    (hc : ‖c‖ ≤ ‖criticalOrbit d c n‖) (h2 : 2 < ‖criticalOrbit d c n‖) :
    c ∉ multibrotSet d := by
  intro hM
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 ((mem_multibrotSet_iff_bounded d c).1 hM)
  set z := criticalOrbit d c n
  have hr : 1 < ‖z‖ - 1 := by linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C hr
  have h := escape hd hr.le hc (by linarith) k
  have hb := hC (criticalOrbit d c (k + n)) ⟨k + n, rfl⟩
  unfold criticalOrbit at hb
  rw [Function.iterate_add_apply] at hb
  change ‖(criticalIter d c)^[k] z‖ ≤ C at hb
  have hprod : (‖z‖ - 1) ^ k ≤ (‖z‖ - 1) ^ k * ‖z‖ := by
    calc
      (‖z‖ - 1) ^ k = (‖z‖ - 1) ^ k * 1 := by ring
      _ ≤ (‖z‖ - 1) ^ k * ‖z‖ := mul_le_mul_of_nonneg_left
        (by linarith) (pow_nonneg (by linarith) _)
  exact (not_lt_of_ge (hprod.trans (h.trans hb))) hk

/-- The universal escape radius `2` works in every degree at least two. -/
theorem mem_multibrotSet_iff {d : ℕ} (hd : 2 ≤ d) {c : ℂ} :
    c ∈ multibrotSet d ↔ ∀ n : ℕ, ‖criticalOrbit d c n‖ ≤ 2 := by
  constructor
  · intro hM
    have hdpos : 0 < d := by omega
    have hc : ‖c‖ ≤ 2 := by
      by_contra h
      have h' : 2 < ‖c‖ := lt_of_not_ge h
      exact not_mem_multibrotSet_of_escape hd (n := 1) (by simp [criticalOrbit_one_of_pos hdpos])
        (by simpa [criticalOrbit_one_of_pos hdpos] using h') hM
    intro n
    by_contra h
    have h' : 2 < ‖criticalOrbit d c n‖ := lt_of_not_ge h
    exact not_mem_multibrotSet_of_escape hd (by linarith) h' hM
  · intro h
    rw [mem_multibrotSet_iff_bounded]
    refine isBounded_iff_forall_norm_le.2 ⟨2, ?_⟩
    rintro z ⟨n, rfl⟩
    exact h n

theorem continuous_criticalOrbit (d n : ℕ) : Continuous fun c : ℂ => criticalOrbit d c n := by
  induction n with
  | zero => simpa using (continuous_const : Continuous fun _ : ℂ => (0 : ℂ))
  | succ n ih =>
      have hfun : (fun c : ℂ => criticalOrbit d c (n + 1)) =
          ((fun c : ℂ => criticalOrbit d c n) ^ d + id) := by
        funext c
        simp only [criticalOrbit_succ, Pi.add_apply, Pi.pow_apply, id_eq]
      rw [hfun]
      exact (ih.pow d).add continuous_id

theorem isClosed_multibrotSet_of_two_le {d : ℕ} (hd : 2 ≤ d) : IsClosed (multibrotSet d) := by
  have heq : multibrotSet d = ⋂ n : ℕ, {c | ‖criticalOrbit d c n‖ ≤ 2} := by
    ext c
    simp only [mem_iInter, mem_ofPred_eq]
    exact mem_multibrotSet_iff hd
  rw [heq]
  exact isClosed_iInter fun n => isClosed_le (continuous_criticalOrbit d n).norm continuous_const

theorem isClosed_multibrotSet (d : ℕ) : IsClosed (multibrotSet d) := by
  rcases d with _ | _ | d
  · simp
  · simp
  · exact isClosed_multibrotSet_of_two_le (by omega)

theorem multibrotSet_subset_closedBall {d : ℕ} (hd : 2 ≤ d) :
    multibrotSet d ⊆ closedBall 0 2 := by
  intro c hc
  have hdpos : 0 < d := by omega
  simpa [criticalOrbit_one_of_pos hdpos] using (mem_multibrotSet_iff hd).1 hc 1

theorem isCompact_multibrotSet_of_two_le {d : ℕ} (hd : 2 ≤ d) : IsCompact (multibrotSet d) :=
  (isCompact_closedBall 0 2).of_isClosed_subset (isClosed_multibrotSet d)
    (multibrotSet_subset_closedBall hd)

theorem isCompact_multibrotSet {d : ℕ} (hd : 0 < d) : IsCompact (multibrotSet d) := by
  rcases d with _ | _ | d
  · omega
  · simp
  · exact isCompact_multibrotSet_of_two_le (by omega)

/-- A uniform small parameter disk whose critical orbits stay inside the radius-`1/2` disk. -/
theorem norm_criticalOrbit_le_half {d : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (hc : ‖c‖ ≤ 1 / 4) (n : ℕ) : ‖criticalOrbit d c n‖ ≤ 1 / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [criticalOrbit_succ]
      have hp : ‖criticalOrbit d c n‖ ^ d ≤ ‖criticalOrbit d c n‖ ^ 2 :=
        pow_le_pow_of_le_one (norm_nonneg _) (by linarith) hd
      have hsq : ‖criticalOrbit d c n‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ih 2
      calc
        ‖criticalOrbit d c n ^ d + c‖ ≤ ‖criticalOrbit d c n ^ d‖ + ‖c‖ := norm_add_le _ _
        _ = ‖criticalOrbit d c n‖ ^ d + ‖c‖ := by rw [norm_pow]
        _ ≤ 1 / 2 := by linarith

/-- The closed parameter disk of radius `1/4` lies in every `M_d` for `d ≥ 2`. -/
theorem closedBall_quarter_subset_multibrotSet {d : ℕ} (hd : 2 ≤ d) :
    closedBall (0 : ℂ) (1 / 4) ⊆ multibrotSet d := by
  intro c hc
  apply (mem_multibrotSet_iff hd).2
  intro n
  exact (norm_criticalOrbit_le_half hd (mem_closedBall_zero_iff.1 hc) n).trans (by norm_num)

@[simp] theorem zero_mem_multibrotSet (d : ℕ) : (0 : ℂ) ∈ multibrotSet d := by
  rcases d with _ | _ | d
  · simp
  · simp
  · exact closedBall_quarter_subset_multibrotSet (by omega) (by norm_num [mem_closedBall_zero_iff])

/-- A bounded critical orbit cannot tend to infinity in the bornological sense. -/
theorem not_tendsto_criticalOrbit_of_bounded {d : ℕ} {c : ℂ}
    (h : Bornology.IsBounded (Set.range (criticalOrbit d c))) :
    ¬ Tendsto (criticalOrbit d c) atTop (Bornology.cobounded ℂ) := by
  intro ht
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 h
  have ht' := tendsto_norm_atTop_iff_cobounded.mpr ht
  obtain ⟨n, hn⟩ := (ht'.eventually_ge_atTop (C + 1)).exists
  have hb := hC (criticalOrbit d c n) ⟨n, rfl⟩
  linarith

/-- Escape past radius two and past the parameter norm implies genuine divergence. -/
theorem tendsto_criticalOrbit_cobounded_of_escape {d : ℕ} (hd : 2 ≤ d) {c : ℂ}
    {n : ℕ} (hc : ‖c‖ ≤ ‖criticalOrbit d c n‖) (h2 : 2 < ‖criticalOrbit d c n‖) :
    Tendsto (criticalOrbit d c) atTop (Bornology.cobounded ℂ) := by
  apply tendsto_norm_atTop_iff_cobounded.mp
  refine tendsto_atTop.2 ?_
  intro C
  set z := criticalOrbit d c n
  have hr : 1 < ‖z‖ - 1 := by linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C hr
  refine eventually_atTop.2 ⟨k + n, ?_⟩
  intro l hl
  let m := l - n
  have hm : k ≤ m := by dsimp [m]; omega
  have hln : m + n = l := by dsimp [m]; omega
  have hpow : (‖z‖ - 1) ^ k ≤ (‖z‖ - 1) ^ m := pow_le_pow_right₀ hr.le hm
  have hmul : (‖z‖ - 1) ^ m ≤ (‖z‖ - 1) ^ m * ‖z‖ := by
    calc
      (‖z‖ - 1) ^ m = (‖z‖ - 1) ^ m * 1 := by ring
      _ ≤ (‖z‖ - 1) ^ m * ‖z‖ := mul_le_mul_of_nonneg_left
        (by linarith) (pow_nonneg (by linarith) _)
  have hg := escape hd hr.le hc (by linarith) m
  have ho : criticalOrbit d c l = (criticalIter d c)^[m] z := by
    rw [← hln]
    unfold criticalOrbit
    rw [Function.iterate_add_apply]
    rfl
  rw [ho]
  exact hk.le.trans (hpow.trans (hmul.trans hg))

theorem tendsto_criticalOrbit_one_cobounded {c : ℂ} (hc : c ≠ 0) :
    Tendsto (criticalOrbit 1 c) atTop (Bornology.cobounded ℂ) := by
  apply tendsto_norm_atTop_iff_cobounded.mp
  refine tendsto_atTop.2 ?_
  intro C
  have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨k, hk⟩ := exists_nat_gt (C / ‖c‖)
  refine eventually_atTop.2 ⟨k, ?_⟩
  intro n hn
  have hcast : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  rw [criticalOrbit_degree_one, norm_mul, Complex.norm_natCast]
  exact ((div_lt_iff₀ hpos).1 hk).le.trans (mul_le_mul_of_nonneg_right hcast hpos.le)

/-- In every natural degree, an unbounded critical orbit genuinely tends to infinity. -/
theorem tendsto_criticalOrbit_of_unbounded {d : ℕ} {c : ℂ}
    (h : ¬ Bornology.IsBounded (Set.range (criticalOrbit d c))) :
    Tendsto (criticalOrbit d c) atTop (Bornology.cobounded ℂ) := by
  have hM : c ∉ multibrotSet d := fun hmem => h ((mem_multibrotSet_iff_bounded d c).1 hmem)
  rcases d with _ | _ | d
  · simp at hM
  · exact tendsto_criticalOrbit_one_cobounded (by simpa using hM)
  · have hd : 2 ≤ d + 2 := by omega
    by_cases hc : ‖c‖ ≤ 2
    · have hex : ¬ ∀ n : ℕ, ‖criticalOrbit (d + 2) c n‖ ≤ 2 := fun hn =>
        hM ((mem_multibrotSet_iff hd).2 hn)
      obtain ⟨n, hn⟩ := not_forall.mp hex
      have hn' : 2 < ‖criticalOrbit (d + 2) c n‖ := lt_of_not_ge hn
      exact tendsto_criticalOrbit_cobounded_of_escape hd (hc.trans hn'.le) hn'
    · have hdpos : 0 < d + 2 := by omega
      have hc' : 2 < ‖c‖ := lt_of_not_ge hc
      exact tendsto_criticalOrbit_cobounded_of_escape hd (n := 1)
        (by simp [criticalOrbit_one_of_pos hdpos])
        (by simpa [criticalOrbit_one_of_pos hdpos] using hc')

/-- Exact equivalence between bounded orbit and the nonescape convention. -/
theorem not_tendsto_criticalOrbit_iff_bounded (d : ℕ) (c : ℂ) :
    (¬ Tendsto (criticalOrbit d c) atTop (Bornology.cobounded ℂ)) ↔
      Bornology.IsBounded (Set.range (criticalOrbit d c)) := by
  constructor
  · intro h
    by_contra hb
    exact h (tendsto_criticalOrbit_of_unbounded hb)
  · exact not_tendsto_criticalOrbit_of_bounded

/-- The conventional bounded-orbit set equals the set defined by nonescape. -/
theorem multibrotSet_eq_nonescape (d : ℕ) : multibrotSet d =
    {c | ¬ Tendsto (fun n : ℕ => (fun z : ℂ => z ^ d + c)^[n] 0)
      atTop (Bornology.cobounded ℂ)} := by
  ext c
  change Bornology.IsBounded (Set.range (criticalOrbit d c)) ↔
    ¬ Tendsto (criticalOrbit d c) atTop (Bornology.cobounded ℂ)
  exact (not_tendsto_criticalOrbit_iff_bounded d c).symm

end GeneralMultibrot
