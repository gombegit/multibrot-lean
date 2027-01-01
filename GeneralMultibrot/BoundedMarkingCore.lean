/-
Private GeneralMultibrot research development.
The return-word and lifted-fan arguments generalize the Apache-2.0
reference Kaarel Kurik, mandelbrot-mlc @
1927e00ddc59c199d6968d699b3ab8f20c5e8296, MLC/WvQ.lean
(especially hw_low, hw_turn, Fa, fa_per, fa_nat, fa_mono, fa_turn).
The source's geometric existence and separation hypotheses are NOT
claimed here. This module proves the ordered numerical fan from
degree-d one-step affine return branches on a common marked sector.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace GeneralMultibrot.BoundedMarkingCore

/-- Real angles modulo one full turn, represented without an arbitrary
    choice of fundamental interval. -/
def AngleCongruent (x y : ℝ) : Prop := ∃ k : ℤ, x = y + (k : ℝ)

theorem AngleCongruent.symm {x y : ℝ} (h : AngleCongruent x y) :
    AngleCongruent y x := by
  obtain ⟨k, hk⟩ := h
  exact ⟨-k, by push_cast; linarith⟩

theorem AngleCongruent.trans {x y z : ℝ}
    (hxy : AngleCongruent x y) (hyz : AngleCongruent y z) :
    AngleCongruent x z := by
  obtain ⟨i, hi⟩ := hxy
  obtain ⟨j, hj⟩ := hyz
  refine ⟨j+i, ?_⟩
  push_cast
  linarith

/-- Affine inverse branches of a degree-D exterior return, where the
    local branch count d and the absolute exterior multiplier D are
    distinguished. For a return of period P, D = d^P. -/
noncomputable def branchAngle (D : ℕ) (A : ℕ → ℤ) (j : ℕ) (θ : ℝ) : ℝ :=
  ((A j : ℝ) + θ) / (D : ℝ)

/-- The d-ary word of length r encoded by m, acting by consecutive
    actual affine inverse-angle branches. This is the degree-d analogue
    of WvQ's binary word action. -/
noncomputable def wordAngle (d D : ℕ) (A : ℕ → ℤ) : ℕ → ℕ → ℝ → ℝ
  | 0, _, θ => θ
  | r + 1, m, θ =>
    branchAngle D A (m / d^r) (wordAngle d D A r (m % d^r) θ)

/-- One-step interval preservation from the endpoint inequalities
    of the affine branch; the strictness is automatic for interior
    angles. -/
theorem branch_in_interval {D : ℕ} (hD : 0 < D) {A : ℕ → ℤ}
    {j : ℕ} {l u θ : ℝ}
    (hlo : l ≤ branchAngle D A j l)
    (hhi : branchAngle D A j u ≤ u)
    (hθl : l < θ) (hθu : θ < u) :
    l < branchAngle D A j θ ∧ branchAngle D A j θ < u := by
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  constructor
  · apply lt_of_le_of_lt hlo
    unfold branchAngle
    apply div_lt_div_of_pos_right _ hD'
    linarith
  · apply lt_of_lt_of_le _ hhi
    unfold branchAngle
    apply div_lt_div_of_pos_right _ hD'
    linarith

/-- Every d-ary word of length r stays in the marked return interval.
    The only interval hypothesis is the actual one-step branch enclosure. -/
theorem word_in_interval {d D : ℕ} (hd : 0 < d) (hD : 0 < D)
    {A : ℕ → ℤ} {l u : ℝ}
    (hlo : ∀ j < d, l ≤ branchAngle D A j l)
    (hhi : ∀ j < d, branchAngle D A j u ≤ u) :
    ∀ r m : ℕ, m < d^r → ∀ θ : ℝ, l < θ → θ < u →
      l < wordAngle d D A r m θ ∧ wordAngle d D A r m θ < u := by
  intro r
  induction r with
  | zero =>
    intro m hm θ hθl hθu
    simpa [wordAngle] using And.intro hθl hθu
  | succ r ih =>
    intro m hm θ hθl hθu
    have hdp : 0 < d^r := Nat.pow_pos hd
    have hmj : m / d^r < d := by
      apply (Nat.div_lt_iff_lt_mul hdp).2
      rw [pow_succ] at hm
      simpa [Nat.mul_comm] using hm
    obtain ⟨h1, h2⟩ := ih (m % d^r) (Nat.mod_lt _ hdp) θ hθl hθu
    exact branch_in_interval hD (hlo _ hmj) (hhi _ hmj) h1 h2

/-- d-ary word ordering, even for different seed angles. Distinct top
    digits have integer block spacing at least one, which strictly
    exceeds the width of the chosen sector; equal digits reduce to the
    remaining word. This is the degree-sensitive replacement of WvQ's
    binary word order, not an assumed ordering of the full fan. -/
theorem word_order {d D : ℕ} (hd : 0 < d) (hD : 0 < D)
    {A : ℕ → ℤ} {l u : ℝ}
    (hWidth : u-l < 1)
    (hBlocks : ∀ i j : ℕ, i < j → j < d → A i < A j)
    (hlo : ∀ j < d, l ≤ branchAngle D A j l)
    (hhi : ∀ j < d, branchAngle D A j u ≤ u) :
    ∀ r m n : ℕ, m < n → n < d^r →
      ∀ θ θ' : ℝ, l < θ → θ < u → l < θ' → θ' < u →
        wordAngle d D A r m θ < wordAngle d D A r n θ' := by
  intro r
  induction r with
  | zero =>
    intro m n hmn hn
    simp only [pow_zero] at hn
    omega
  | succ r ih =>
    intro m n hmn hn θ θ' hθl hθu hθ'l hθ'u
    have hDp : 0 < (D : ℝ) := by exact_mod_cast hD
    have hdp : 0 < d^r := Nat.pow_pos hd
    have hnj : n / d^r < d := by
      apply (Nat.div_lt_iff_lt_mul hdp).2
      rw [pow_succ] at hn
      simpa [Nat.mul_comm] using hn
    have hj : m / d^r ≤ n / d^r := Nat.div_le_div_right hmn.le
    have hmr := Nat.mod_lt m hdp
    have hnr := Nat.mod_lt n hdp
    rw [wordAngle, wordAngle]
    rcases hj.eq_or_lt with he | hlt
    · have hmdec := Nat.mod_add_div m (d^r)
      have hndec := Nat.mod_add_div n (d^r)
      rw [he] at hmdec
      have hmods : m % d^r < n % d^r := by omega
      have ht := ih (m % d^r) (n % d^r) hmods hnr θ θ' hθl hθu hθ'l hθ'u
      rw [he]
      unfold branchAngle
      apply div_lt_div_of_pos_right _ hDp
      linarith
    · have hb := hBlocks _ _ hlt hnj
      have hbI : A (m / d^r) + 1 ≤ A (n / d^r) := by omega
      have hbR : (A (m / d^r) : ℝ) + 1 ≤ (A (n / d^r) : ℝ) := by exact_mod_cast hbI
      obtain ⟨_, htail⟩ := word_in_interval hd hD hlo hhi r (m % d^r) hmr θ hθl hθu
      obtain ⟨htail', _⟩ := word_in_interval hd hD hlo hhi r (n % d^r) hnr θ' hθ'l hθ'u
      unfold branchAngle
      apply div_lt_div_of_pos_right _ hDp
      linarith

/-- Compose r affine inverse branches: one r-fold exterior return sends
    each word ray back to the seed ray, up to integral winding. -/
theorem word_turn {d D : ℕ} (hD : 0 < D) (A : ℕ → ℤ) :
    ∀ r m : ℕ, ∃ k : ℤ, ∀ θ : ℝ,
      (D : ℝ)^r * wordAngle d D A r m θ = θ + (k : ℝ) := by
  intro r
  induction r with
  | zero =>
    intro m
    exact ⟨0, fun θ => by simp [wordAngle]⟩
  | succ r ih =>
    intro m
    obtain ⟨k, hk⟩ := ih (m % d^r)
    refine ⟨(D : ℤ)^r * A (m / d^r) + k, fun θ => ?_⟩
    have hDp : 0 < (D : ℝ) := by exact_mod_cast hD
    rw [wordAngle, branchAngle]
    push_cast
    calc
      (D : ℝ)^(r+1) * (((A (m / d^r) : ℝ) +
          wordAngle d D A r (m % d^r) θ) / (D : ℝ)) =
          (D : ℝ)^r * (A (m / d^r) : ℝ) +
            (D : ℝ)^r * wordAngle d D A r (m % d^r) θ := by
        rw [pow_succ]
        field_simp [hDp.ne']
      _ = θ + ((D : ℝ)^r * (A (m / d^r) : ℝ) + (k : ℝ)) := by
        rw [hk]
        ring

/-- Periodic lift of the d^r selected word rays to the real universal
    angle line. The Euclidean remainder is the word index, the quotient
    is the physical deck turn. -/
noncomputable def liftedFan (d D : ℕ) (A : ℕ → ℤ) (r : ℕ) (θ : ℝ) (m : ℤ) : ℝ :=
  wordAngle d D A r (m % (d : ℤ)^r).toNat θ +
    (m / (d : ℤ)^r : ℤ)

/-- The lifted fan has the exact d^r deck period, not the absolute
    exterior return degree D^r. -/
theorem liftedFan_period {d : ℕ} (hd : 0 < d)
    (D : ℕ) (A : ℕ → ℤ) (r : ℕ) (θ : ℝ) (m k : ℤ) :
    liftedFan d D A r θ (m + k * (d : ℤ)^r) =
      liftedFan d D A r θ m + (k : ℝ) := by
  have hd' : 0 < (d : ℤ) := by exact_mod_cast hd
  have h : (d : ℤ)^r ≠ 0 := pow_ne_zero _ hd'.ne'
  rw [liftedFan, liftedFan, Int.add_mul_emod_self_right, Int.add_mul_ediv_right _ _ h]
  push_cast
  ring

theorem liftedFan_nat {d D r m : ℕ} (A : ℕ → ℤ) (θ : ℝ) (hm : m < d^r) :
    liftedFan d D A r θ (m : ℤ) = wordAngle d D A r m θ := by
  have h0 : (m : ℤ) < (d : ℤ)^r := by exact_mod_cast hm
  rw [liftedFan, Int.emod_eq_of_lt (by positivity) h0,
    Int.ediv_eq_zero_of_lt (by positivity) h0]
  simp

/-- The full lifted fan is strictly ordered, including across the
    transition from the last d-ary word to the first word on the next
    deck turn. The ordering is deduced from the word proof above. -/
theorem liftedFan_strictMono {d D : ℕ} (hd : 0 < d) (hD : 0 < D)
    {A : ℕ → ℤ} {l u θ : ℝ}
    (hWidth : u-l < 1) (hθl : l < θ) (hθu : θ < u)
    (hBlocks : ∀ i j : ℕ, i < j → j < d → A i < A j)
    (hlo : ∀ j < d, l ≤ branchAngle D A j l)
    (hhi : ∀ j < d, branchAngle D A j u ≤ u) (r : ℕ) :
    StrictMono (liftedFan d D A r θ) := by
  refine strictMono_int_of_lt_succ fun m => ?_
  have hd' : 0 < (d : ℤ) := by exact_mod_cast hd
  have hp : 0 < (d : ℤ)^r := pow_pos hd' _
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = m % (d : ℤ)^r :=
    ⟨(m % (d : ℤ)^r).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')⟩
  have hn' : n < d^r := by
    have h := Int.emod_lt_of_pos m hp
    rw [← hn] at h
    exact_mod_cast h
  have hm : m = (n : ℤ) + (m / (d : ℤ)^r) * (d : ℤ)^r := by
    rw [hn]
    have h := Int.emod_add_mul_ediv m ((d : ℤ)^r)
    linarith [mul_comm ((d : ℤ)^r) (m / (d : ℤ)^r)]
  rw [hm, show ((n : ℤ) + m / (d : ℤ)^r * (d : ℤ)^r + 1) =
      ((n : ℤ) + 1) + m / (d : ℤ)^r * (d : ℤ)^r by ring,
    liftedFan_period hd, liftedFan_period hd, liftedFan_nat A θ hn']
  by_cases hnext : n + 1 < d^r
  · rw [show ((n : ℤ) + 1) = ((n+1 : ℕ) : ℤ) by push_cast; ring,
      liftedFan_nat A θ hnext]
    have h := word_order hd hD hWidth hBlocks hlo hhi r n (n+1) (by omega)
      hnext θ θ hθl hθu hθl hθu
    linarith
  · have he : n + 1 = d^r := by omega
    have he' : (n : ℤ) + 1 = (0 : ℤ) + 1 * (d : ℤ)^r := by
      have h : ((n+1 : ℕ) : ℤ) = (d : ℤ)^r := by exact_mod_cast he
      simpa using h
    rw [he', liftedFan_period hd]
    have h0 : 0 < d^r := Nat.pow_pos hd
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by simp, liftedFan_nat A θ h0]
    obtain ⟨_, hnU⟩ := word_in_interval hd hD hlo hhi r n hn' θ hθl hθu
    obtain ⟨h0L, _⟩ := word_in_interval hd hD hlo hhi r 0 h0 θ hθl hθu
    push_cast
    linarith

/-- Every member of the lifted word fan maps to the same seed ray after
    the exterior return, including negative deck indices. -/
theorem liftedFan_turn {d D : ℕ} (hD : 0 < D) (A : ℕ → ℤ) (r : ℕ)
    (θ : ℝ) (m : ℤ) :
    AngleCongruent ((D : ℝ)^r * liftedFan d D A r θ m) θ := by
  obtain ⟨k, hk⟩ := word_turn (d := d) hD A r (m % (d : ℤ)^r).toNat
  refine ⟨k + (D : ℤ)^r * (m / (d : ℤ)^r), ?_⟩
  rw [liftedFan, mul_add, hk]
  push_cast
  ring

/-- Any strictly ordered lifted fan with exact period N identifies deck
    classes precisely modulo N. In particular two distinct word indices
    in one period represent distinct actual angles. -/
theorem ordered_fan_congruence {N : ℕ} {α : ℤ → ℝ}
    (hMono : StrictMono α)
    (hPer : ∀ m k : ℤ, α (m+k*(N : ℤ)) = α m + (k : ℝ))
    (i j : ℤ) :
    AngleCongruent (α i) (α j) ↔ (N : ℤ) ∣ i-j := by
  constructor
  · rintro ⟨k, hk⟩
    have he : α i = α (j+k*(N : ℤ)) := by rw [hPer, hk]
    have hi := hMono.injective he
    exact ⟨k, by rw [hi]; ring⟩
  · rintro ⟨k, hk⟩
    have hi : i = j + k*(N : ℤ) := by linarith [mul_comm (N : ℤ) k]
    exact ⟨k, by rw [hi, hPer]⟩

/-- There are exactly d^r distinct selected word angles modulo one turn:
    the congruence classes of the lifted indices are precisely modulo d^r.
    The geometric premise remains the d actual marked one-step
    branches in a common sector. -/
theorem liftedFan_congruence {d D : ℕ} (hd : 0 < d) (hD : 0 < D)
    {A : ℕ → ℤ} {l u θ : ℝ}
    (hWidth : u-l < 1) (hθl : l < θ) (hθu : θ < u)
    (hBlocks : ∀ i j : ℕ, i < j → j < d → A i < A j)
    (hlo : ∀ j < d, l ≤ branchAngle D A j l)
    (hhi : ∀ j < d, branchAngle D A j u ≤ u) (r : ℕ) (i j : ℤ) :
    AngleCongruent (liftedFan d D A r θ i) (liftedFan d D A r θ j) ↔
      ((d^r : ℕ) : ℤ) ∣ i-j := by
  apply ordered_fan_congruence
  · exact liftedFan_strictMono hd hD hWidth hθl hθu hBlocks hlo hhi r
  · intro m k
    push_cast
    exact liftedFan_period hd D A r θ m k

/-- Exact leading-zero word identity. It uses the actual first branch
    repeatedly, never a binary expansion assumption. -/
theorem word_zero_prefix {d D k m : ℕ} (hd : 0 < d)
    (A : ℕ → ℤ) (θ : ℝ) (hm : m < d^k) :
    ∀ a : ℕ, wordAngle d D A (a+k) m θ =
      (branchAngle D A 0)^[a] (wordAngle d D A k m θ) := by
  intro a
  induction a with
  | zero => simp
  | succ a ih =>
    have h : m < d^(a+k) := hm.trans_le (Nat.pow_le_pow_right hd (by omega))
    rw [show a+1+k = (a+k)+1 by omega, wordAngle,
      Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, ih,
      Function.iterate_succ_apply']


/-- Every angle of an ordered N-periodic fan has one and only one word
    representative among the N indices in a period. This is the finite
    covering-interface count rather than a cardinality assertion about
    unmarked global rays. -/
theorem ordered_fan_unique_residue {N : ℕ} (hN : 0 < N) {α : ℤ → ℝ}
    (hMono : StrictMono α)
    (hPer : ∀ m k : ℤ, α (m+k*(N : ℤ)) = α m + (k : ℝ))
    {x : ℝ} (hx : ∃ m : ℤ, AngleCongruent x (α m)) :
    ∃! j : Fin N, AngleCongruent x (α (j.val : ℤ)) := by
  obtain ⟨m, hm⟩ := hx
  have hNp : 0 < (N : ℤ) := by exact_mod_cast hN
  have hr0 : 0 ≤ m % (N : ℤ) := Int.emod_nonneg _ hNp.ne'
  have hrN : m % (N : ℤ) < N := Int.emod_lt_of_pos _ hNp
  let j : Fin N := ⟨(m % (N : ℤ)).toNat, by
    have h := Int.toNat_of_nonneg hr0
    exact_mod_cast (show ((m % (N : ℤ)).toNat : ℤ) < N by rw [h]; exact hrN)⟩
  have hj : (j.val : ℤ) = m % (N : ℤ) := Int.toNat_of_nonneg hr0
  have hdiv : (N : ℤ) ∣ m - (j.val : ℤ) := by
    refine ⟨m / N, ?_⟩
    rw [hj]
    have h := Int.emod_add_mul_ediv m (N : ℤ)
    omega
  have hchosen := hm.trans ((ordered_fan_congruence hMono hPer _ _).2 hdiv)
  refine ⟨j, hchosen, fun i hi => ?_⟩
  have hcon := hi.symm.trans hchosen
  obtain ⟨k, hk⟩ := (ordered_fan_congruence hMono hPer (i.val : ℤ) (j.val : ℤ)).1 hcon
  have hiseq : (i.val : ℤ) = (j.val : ℤ) + k * (N : ℤ) := by
    linarith [mul_comm (N : ℤ) k]
  have hmod : (i.val : ℤ) % N = (j.val : ℤ) % N := by
    rw [hiseq, Int.add_mul_emod_self_right]
  have hiN : (i.val : ℤ) < (N : ℤ) := by exact_mod_cast i.isLt
  have hjN : (j.val : ℤ) < (N : ℤ) := by exact_mod_cast j.isLt
  rw [Int.emod_eq_of_lt (by positivity) hiN, Int.emod_eq_of_lt (by positivity) hjN] at hmod
  exact Fin.ext (by exact_mod_cast hmod)

/-- The d^r actual word ray indices have unique representatives modulo
    deck period, using the proven lifted-fan ordering. -/
theorem liftedFan_unique_word {d D : ℕ} (hd : 0 < d) (hD : 0 < D)
    {A : ℕ → ℤ} {l u θ : ℝ}
    (hWidth : u-l < 1) (hθl : l < θ) (hθu : θ < u)
    (hBlocks : ∀ i j : ℕ, i < j → j < d → A i < A j)
    (hlo : ∀ j < d, l ≤ branchAngle D A j l)
    (hhi : ∀ j < d, branchAngle D A j u ≤ u) (r : ℕ)
    {x : ℝ} (hx : ∃ m : ℤ, AngleCongruent x (liftedFan d D A r θ m)) :
    ∃! j : Fin (d^r), AngleCongruent x (liftedFan d D A r θ (j.val : ℤ)) := by
  refine ordered_fan_unique_residue (Nat.pow_pos hd)
    (liftedFan_strictMono hd hD hWidth hθl hθu hBlocks hlo hhi r) ?_ hx
  intro m k
  push_cast
  exact liftedFan_period hd D A r θ m k

/-- Given two distinct residue classes in a degree-N circle covering,
    choose the second attachment lift strictly between the first and
    its next full turn. -/
theorem cyclic_second_lift {N : ℕ} (hN : 0 < N) {i j : ℤ}
    (hdistinct : ¬ (N : ℤ) ∣ j-i) :
    ∃ j' : ℤ, i < j' ∧ j' < i + (N : ℤ) ∧ (N : ℤ) ∣ j'-j := by
  have hNp : 0 < (N : ℤ) := by exact_mod_cast hN
  let r := (j-i) % (N : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hNp.ne'
  have hrN : r < (N : ℤ) := Int.emod_lt_of_pos _ hNp
  have hrp : 0 < r := by
    by_contra! h
    have : r = 0 := by omega
    exact hdistinct (Int.dvd_iff_emod_eq_zero.2 this)
  refine ⟨i+r, by omega, by omega, ?_⟩
  refine ⟨-((j-i)/(N : ℤ)), ?_⟩
  have he := Int.emod_add_mul_ediv (j-i) (N : ℤ)
  change r + (N : ℤ) * ((j-i)/(N : ℤ)) = j-i at he
  rw [mul_neg]
  linarith

/-- One full elementary preimage side for the d elementary sides of a
    target petal, in the universal coordinate of a degree-N annular
    return. Its left endpoint is a preimage of the marked beta access 0. -/
noncomputable def preimageSide (d N : ℕ) (i : ℤ) : Set ℝ :=
  Set.Icc ((i : ℝ)/(N : ℝ)) (((i : ℝ)+1/(d : ℝ))/(N : ℝ))

/-- A whole elementary preimage side, not merely a test point on it,
    maps bijectively onto the target elementary side [0,1/d]. The degree
    N may be d raised to any local iterate. -/
theorem preimage_side_bijective {d N : ℕ} (_hd : 0 < d) (hN : 0 < N) (i : ℤ) :
    Set.BijOn (fun x : ℝ => (N : ℝ)*x-(i : ℝ))
      (preimageSide d N i) (Set.Icc 0 (1/(d : ℝ))) := by
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨h1,h2⟩ := hx
    have l := (div_le_iff₀ hNp).1 h1
    have u := (le_div_iff₀ hNp).1 h2
    constructor <;> linarith
  · intro x hx y hy h
    have he : (N : ℝ)*x = (N : ℝ)*y := by linarith
    exact mul_left_cancel₀ hNp.ne' he
  · intro y hy
    refine ⟨((y+(i : ℝ))/(N : ℝ)), ?_, ?_⟩
    · constructor
      · apply div_le_div_of_nonneg_right _ hNp.le
        linarith [hy.1]
      · apply div_le_div_of_nonneg_right _ hNp.le
        linarith [hy.2]
    · field_simp [hNp.ne']
      ring

/-- Two distinct ordered lifts of the beta access split the circumference
    into two directions. Each direction contains an entire elementary
    side, with exact target-side bijection supplied by
    preimage_side_bijective. The inequalities merely record physical
    direction order, not any choice of an actual path through it. -/
theorem complete_sides_both_directions {d N : ℕ} (hd : 2 ≤ d) (hN : 0 < N)
    {i j : ℤ} (hij : i < j) (hji : j < i + (N : ℤ)) :
    preimageSide d N i ⊆ Set.Icc ((i : ℝ)/(N : ℝ)) ((j : ℝ)/(N : ℝ)) ∧
    preimageSide d N j ⊆
      Set.Icc ((j : ℝ)/(N : ℝ)) (((i : ℝ)+(N : ℝ))/(N : ℝ)) ∧
    Set.BijOn (fun x : ℝ => (N : ℝ)*x-(i : ℝ)) (preimageSide d N i)
      (Set.Icc 0 (1/(d : ℝ))) ∧
    Set.BijOn (fun x : ℝ => (N : ℝ)*x-(j : ℝ)) (preimageSide d N j)
      (Set.Icc 0 (1/(d : ℝ))) := by
  have hdp : 0 < d := by omega
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hdp
  have hdR2 : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  have hstep1 : (i : ℝ)+1 ≤ (j : ℝ) := by
    exact_mod_cast (show i+1 ≤ j by omega)
  have hstep2 : (j : ℝ)+1 ≤ (i : ℝ)+(N : ℝ) := by
    exact_mod_cast (show j+1 ≤ i+(N : ℤ) by omega)
  have hdInv : 1/(d : ℝ) ≤ 1 := (div_le_iff₀ hdR).2 (by linarith)
  refine ⟨?_, ?_, preimage_side_bijective hdp hN i, preimage_side_bijective hdp hN j⟩
  · intro x hx
    exact ⟨hx.1, hx.2.trans (div_le_div_of_nonneg_right (by linarith) hNp.le)⟩
  · intro x hx
    exact ⟨hx.1, hx.2.trans (div_le_div_of_nonneg_right (by linarith) hNp.le)⟩

/-- Choice of two complete elementary sides for the two directions,
    starting from arbitrary distinct deck residues, not pre-ordered
    lifts. -/
theorem two_sides_of_distinct_marks {d N : ℕ} (hd : 2 ≤ d) (hN : 0 < N) {i j : ℤ}
    (hdistinct : ¬ (N : ℤ) ∣ j-i) :
    ∃ j' : ℤ, (N : ℤ) ∣ j'-j ∧
      i<j' ∧ j'<i+(N : ℤ) ∧
      preimageSide d N i ⊆ Set.Icc ((i : ℝ)/(N : ℝ)) ((j' : ℝ)/(N : ℝ)) ∧
      preimageSide d N j' ⊆ Set.Icc ((j' : ℝ)/(N : ℝ)) (((i : ℝ)+(N : ℝ))/(N : ℝ)) := by
  obtain ⟨j', h1, h2, h3⟩ := cyclic_second_lift hN hdistinct
  obtain ⟨ha,hb,_,_⟩ := complete_sides_both_directions hd hN h1 h2
  exact ⟨j',h3,h1,h2,ha,hb⟩

/-- A foot interval of width at most one falls either within the bounded
    turn window or entirely beyond one of the spiral thresholds. -/
theorem classify_foot_interval {a b : ℝ} (_hab : a ≤ b) (hWidth : b-a ≤ 1) :
    (-18 ≤ a ∧ b ≤ 18) ∨ 17 < a ∨ b < -17 := by
  by_cases ha : -18 ≤ a
  · by_cases hb : b ≤ 18
    · exact Or.inl ⟨ha,hb⟩
    · right; left; linarith
  · right; right; linarith

/-- Spiral to the positive side: there is one common physical deck
    translate containing the complete free-side interval in the first
    cover to the left of x, and in the degree-d cover strictly to the
    right of its marked endpoint y. The full circumferences bound the
    interval widths, so these are whole-interval margins. -/
theorem positive_spiral_margin {d : ℕ} (hd : 2 ≤ d)
    {x y a b : ℝ} (hx : 17 < x) (hy : y ≤ x+1)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) :
    ∃ k : ℤ, a+(k : ℝ)+1 ≤ x-1 ∧
      y < b+(d : ℝ)*(k : ℝ)-(d : ℝ) := by
  let k : ℤ := ⌊x-a⌋ - 2
  have hdR : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hdp : 0 < (d : ℝ) := by linarith
  have kUpper : (k : ℝ) ≤ x-a-2 := by
    dsimp [k]
    push_cast
    linarith [Int.floor_le (x-a)]
  have kLower : x-a-3 < (k : ℝ) := by
    dsimp [k]
    push_cast
    linarith [Int.lt_floor_add_one (x-a)]
  refine ⟨k,by linarith,?_⟩
  have hmul1 := mul_lt_mul_of_pos_left (show x-5 < (k : ℝ)-1 by linarith) hdp
  have hmul2 := mul_le_mul_of_nonneg_right hdR (show 0 ≤ x-5 by linarith)
  nlinarith [hmul1,hmul2]

/-- Negative spiral, with the same physical deck translate in both
    coordinates; both directions have strict whole-side separation. -/
theorem negative_spiral_margin {d : ℕ} (hd : 2 ≤ d)
    {x y a b : ℝ} (hx : x < -17) (hy : x-1 ≤ y)
    (ha0 : 0 < a) (ha1 : a < 1) (hb1 : b < (d : ℝ)) :
    ∃ k : ℤ, x+1 ≤ a+(k : ℝ)-1 ∧
      b+(d : ℝ)*(k : ℝ)+(d : ℝ) < y := by
  let k : ℤ := ⌈x-a⌉ + 2
  have hdR : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hdp : 0 < (d : ℝ) := by linarith
  have kLower : x-a+2 ≤ (k : ℝ) := by
    dsimp [k]
    push_cast
    linarith [Int.le_ceil (x-a)]
  have kUpper : (k : ℝ) < x-a+3 := by
    dsimp [k]
    push_cast
    linarith [Int.ceil_lt_add_one (x-a)]
  refine ⟨k,by linarith,?_⟩
  have hmul1 := mul_lt_mul_of_pos_left (show (k : ℝ)+2 < x+5 by linarith) hdp
  have hmul2 := mul_le_mul_of_nonpos_right hdR (show x+5 ≤ 0 by linarith)
  nlinarith [hmul1,hmul2]

/-- Exact grid-depth inequality for the bounded-turn alternative: the
    witness interval of size ±18 in a d^s-fold fan fits into the angle
    margin of size 1/(d^(2q+2)*(d^q−1)). This is the local q and s, never
    the absolute renormalization period. -/
theorem bounded_turn_gap_nat (d q s : ℕ) (hd : 2 ≤ d) (hs : 3*q+10 ≤ s) :
    18 * (d^q-1) * d^(2*q+2) < d^s := by
  have hdp : 0 < d := by omega
  have hp8 : 18 < d^8 := lt_of_lt_of_le (by decide : 18 < 2^8)
    (Nat.pow_le_pow_left hd 8)
  calc
    18 * (d^q-1) * d^(2*q+2) ≤ 18 * d^q * d^(2*q+2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ < d^8*d^q*d^(2*q+2) :=
      Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_right hp8 (Nat.pow_pos hdp))
        (Nat.pow_pos hdp)
    _ = d^(3*q+10) := by rw [← pow_add, ← pow_add]; congr 1; omega
    _ ≤ d^s := Nat.pow_le_pow_right hdp hs

theorem bounded_turn_gap (d q s : ℕ) (hd : 2 ≤ d) (hq : 0 < q)
    (hs : 3*q+10 ≤ s) :
    (18 : ℝ)/(d : ℝ)^s <
      1 / ((d : ℝ)^(2*q+2) * ((d : ℝ)^q-1)) := by
  have hdp : 0 < d := by omega
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hdp
  have hds : 0 < (d : ℝ)^s := pow_pos hdR _
  have hdq : 1 < d^q := Nat.one_lt_pow hq.ne' (by omega)
  have hdqR : 1 < (d : ℝ)^q := by exact_mod_cast hdq
  have hden : 0 < (d : ℝ)^(2*q+2) * ((d : ℝ)^q-1) :=
    mul_pos (pow_pos hdR _) (by linarith)
  apply (div_lt_div_iff₀ hds hden).2
  have hn := bounded_turn_gap_nat d q s hd hs
  have hcast : ((18*(d^q-1)*d^(2*q+2) : ℕ) : ℝ) <
      ((d^s : ℕ) : ℝ) := by exact_mod_cast hn
  push_cast [Nat.cast_sub hdq.le] at hcast
  nlinarith [hcast]

end GeneralMultibrot.BoundedMarkingCore
