/-
Private GeneralMultibrot research development.
The architecture of the weak-record reduction follows Jaswal's unbounded
denominator proof and the Apache-2.0 reference Kaarel Kurik,
mandelbrot-mlc @ 1927e00ddc59c199d6968d699b3ab8f20c5e8296, MLC/WrA.lean.
The elementary arithmetic proofs below are written directly for arbitrary
degree; none asserts the continuing analytic inputs as facts.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# General-degree unbounded satellite arithmetic

This file isolates the elementary scalar and angle calculations.  Analytic
inputs concerning actual copies and the marked inverse-multiplier chart are
stated as hypotheses, not as axioms or hidden definitions.
-/

namespace GeneralMultibrot.UnboundedQuantitative

def WeakRecord (p : Nat → Nat) (j : Nat) : Prop := ∀ i ≤ j, p i ≤ p j

/-- A finite prefix has a maximal entry attained at a weak record. -/
theorem prefix_record (p : Nat → Nat) (n : Nat) :
    ∃ j ≤ n, ∀ i ≤ n, p i ≤ p j := by
  induction n with
  | zero =>
    refine ⟨0, Nat.le_refl _, ?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨j, hj, hmax⟩ := ih
    by_cases hs : p (n + 1) ≤ p j
    · refine ⟨j, by omega, ?_⟩
      intro i hi
      by_cases hit : i ≤ n
      · exact hmax i hit
      · have : i = n + 1 := by omega
        subst i
        exact hs
    · refine ⟨n + 1, Nat.le_refl _, ?_⟩
      intro i hi
      by_cases hit : i ≤ n
      · exact Nat.le_trans (hmax i hit) (by omega)
      · have : i = n + 1 := by omega
        subst i
        exact Nat.le_refl _

/-- Unbounded denominators give arbitrarily large weak records beyond any
chosen finite prefix. -/
theorem weak_record_unbounded (p : Nat → Nat)
    (hunbounded : ∀ B, ∃ n, B ≤ p n) (n₀ B : Nat) :
    ∃ j, n₀ < j ∧ B ≤ p j ∧ WeakRecord p j := by
  obtain ⟨r, hr, hmax⟩ := prefix_record p n₀
  obtain ⟨m, hm⟩ := hunbounded (max (p r + 1) B)
  obtain ⟨j, hj, hprefix⟩ := prefix_record p m
  have hjhigh : max (p r + 1) B ≤ p j :=
    Nat.le_trans hm (hprefix m (Nat.le_refl _))
  have hjrecord : WeakRecord p j := fun i hi => hprefix i (Nat.le_trans hi hj)
  have hn₀ : n₀ < j := by
    by_cases h : n₀ < j
    · exact h
    · have hj₀ : j ≤ n₀ := by omega
      have h₁ := hmax j hj₀
      have h₂ : p r + 1 ≤ p j := Nat.le_trans (Nat.le_max_left _ _) hjhigh
      omega
  exact ⟨j, hn₀, Nat.le_trans (Nat.le_max_right _ _) hjhigh, hjrecord⟩

/-! ## Angle arithmetic (integer numerators, before division by the common
denominator). -/

/-- The last-digit congruence excludes wrapping into a small residue in any
of the noncritical phases. This holds for composite degrees too. -/
theorem not_dvd_scaled_digit_difference {d n s A : Nat}
    (hd : 2 ≤ d) (hs : s < n) (hmod : A % d = 1) :
    ¬ d ^ n ∣ d ^ s * A := by
  intro h
  have hsplit : n = s + (n - s) := by omega
  rw [hsplit, Nat.pow_add] at h
  have hdAdvd : d ^ (n - s) ∣ A :=
    Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by omega)) h
  have hpow : d ∣ d ^ (n - s) := by
    simpa only [Nat.pow_one] using Nat.pow_dvd_pow d (show 1 ≤ n - s by omega)
  have hzero : A % d = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hpow hdAdvd)
  omega

/-- A shift by fewer than `n` digits is at most half of the return base. -/
theorem twice_phase_scale_le {d n s : Nat} (hd : 2 ≤ d) (hs : s < n) :
    2 * d ^ s ≤ d ^ n := by
  have hpow : d ≤ d ^ (n - s) := by
    simpa only [Nat.pow_one] using
      Nat.pow_le_pow_right (show 0 < d by omega) (show 1 ≤ n - s by omega)
  have h : 2 ≤ d ^ (n - s) := Nat.le_trans hd hpow
  have hsplit : n = s + (n - s) := by omega
  calc
    2 * d ^ s = d ^ s * 2 := Nat.mul_comm _ _
    _ ≤ d ^ s * d ^ (n - s) := Nat.mul_le_mul_left _ h
    _ = d ^ n := by
      have h' := Nat.pow_add d s (n - s)
      rw [← hsplit] at h'
      exact h'.symm

/-- For all but the last potentially wrapped non-wrap gap, multiplication
by a phase power cannot reduce the gap. `C` is `d^s*A`, and `D=d^n`. -/
theorem early_nonwrap_gap {D A C q j : Nat}
    (hD : 2 ≤ D) (hAC : A < C) (hC : 2*C < D^2)
    (hq : 4 ≤ q) (hj : j + 3 ≤ q) :
    A * (D - 1) < (C * (D - 1) * D^j) % (D^q - 1) := by
  have hDpos : 0 < D := by omega
  have hjpos : 0 < D^j := Nat.pow_pos hDpos
  have hDj : 1 ≤ D^j := by omega
  have hlow₁ : A * (D - 1) < C * (D - 1) :=
    Nat.mul_lt_mul_of_pos_right hAC (by omega)
  have hlow₂ : C * (D - 1) ≤ C * (D - 1) * D^j := by
    simpa using Nat.mul_le_mul_left (C * (D - 1)) hDj
  have hh₁ : (2*C) * (D-1) ≤ (2*C) * D :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hh₂ : (2*C) * D < D^2 * D :=
    Nat.mul_lt_mul_of_pos_right hC hDpos
  have hh₃ : (2*C) * (D-1) * D^j < D^2 * D * D^j :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt hh₁ hh₂) hjpos
  have hh₄ : D^2 * D * D^j = D^(j+3) := by
    rw [← Nat.pow_succ, ← Nat.pow_add, Nat.add_comm]
  have hh₅ : D^(j+3) ≤ D^q := Nat.pow_le_pow_right hDpos hj
  have hfull : 2 * (C * (D - 1) * D^j) < D^q := by
    calc
      2 * (C * (D - 1) * D^j) = (2*C) * (D-1) * D^j := by ac_rfl
      _ < D^2 * D * D^j := hh₃
      _ = D^(j+3) := hh₄
      _ ≤ D^q := hh₅
  have hqpow : 2 ≤ D^q := by
    have hqpow' : D ≤ D^q := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right hDpos (show 1 ≤ q by omega)
    exact Nat.le_trans hD hqpow'
  have hlt : C * (D - 1) * D^j < D^q - 1 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  exact Nat.lt_of_lt_of_le hlow₁ hlow₂

/-- For the last non-wrap gap, division by `D²` gives the exact modular
residue. The digit congruence ensures the remainder is nonzero. -/
theorem late_nonwrap_gap {D A C q : Nat}
    (hD : 2 ≤ D) (hA : A < D) (hC : C < D^2) (hq : 4 ≤ q)
    (hnd : ¬ D ∣ C) :
    A * (D - 1) < (C * (D - 1) * D^(q-2)) % (D^q - 1) := by
  let W := C * (D - 1)
  let a := W / D^2
  let b := W % D^2
  let E := D^(q-2)
  let N := D^q - 1
  have hDpos : 0 < D := by omega
  have hD2pos : 0 < D^2 := Nat.pow_pos hDpos
  have hW : W = a * D^2 + b := by
    unfold a b
    have h := Nat.div_add_mod W (D^2)
    rw [Nat.mul_comm (D^2)] at h
    exact h.symm
  have hWadd : W + C = C * D := by
    unfold W
    calc
      C*(D-1) + C = C*(D-1) + C*1 := by rw [Nat.mul_one]
      _ = C*((D-1)+1) := (Nat.mul_add _ _ _).symm
      _ = C*D := by congr 1; omega
  have hbpos : 0 < b := by
    by_cases h : b = 0
    · have hDsq : D ∣ D^2 := by
        simpa only [Nat.pow_one] using Nat.pow_dvd_pow D (show 1 ≤ 2 by omega)
      have hDsqW : D^2 ∣ W := by
        rw [hW, h, Nat.add_zero]
        exact Nat.dvd_mul_left _ _
      have hDW := Nat.dvd_trans hDsq hDsqW
      have hCD : D ∣ C*D := Nat.dvd_mul_left _ _
      have hsub := Nat.dvd_sub hCD hDW
      have heq : C*D-W=C := by omega
      rw [heq] at hsub
      exact False.elim (hnd hsub)
    · exact Nat.pos_of_ne_zero h
  have hblt : b < D^2 := Nat.mod_lt W hD2pos
  have halt : a < D := by
    unfold a
    apply (Nat.div_lt_iff_lt_mul hD2pos).2
    calc
      W ≤ C * D := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ < D * D^2 := by
        rw [Nat.mul_comm D (D^2)]
        exact Nat.mul_lt_mul_of_pos_right hC hDpos
  have hE : D^2 ≤ E := Nat.pow_le_pow_right hDpos (by omega)
  have hEpos : 0 < E := by omega
  have hpowEq : D^2*E=D^q := by
    unfold E
    rw [← Nat.pow_add]
    congr 1
    omega
  have hN : N+1=D^q := by
    unfold N
    have h : 0 < D^q := Nat.pow_pos hDpos
    omega
  have htwoD : 2 * D ≤ D^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right D hD
  have haE : a+1 < E := by omega
  have hupper₁ : (b+1)*E ≤ D^2*E := Nat.mul_le_mul_right E (by omega)
  rw [Nat.add_mul, Nat.one_mul, hpowEq, ← hN] at hupper₁
  have hRlt : a+b*E < N := by omega
  have hR : W*E = a*N+(a+b*E) := by
    calc
      W*E=(a*D^2+b)*E := by rw [hW]
      _=a*(D^2*E)+b*E := by rw [Nat.add_mul, Nat.mul_assoc]
      _=a*(N+1)+b*E := by rw [hpowEq, hN]
      _=a*N+(a+b*E) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
  have hmin : A*(D-1) < D^2 := by
    calc
      A*(D-1) ≤ A*D := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ < D*D := Nat.mul_lt_mul_of_pos_right hA hDpos
      _ = D^2 := (Nat.pow_two _).symm
  have hBE : E ≤ b*E := by
    simpa using Nat.mul_le_mul_right E (show 1 ≤ b by omega)
  change A*(D-1) < (W*E)%N
  rw [hR, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hRlt]
  exact Nat.lt_of_lt_of_le hmin
    (Nat.le_trans hE (Nat.le_trans hBE (Nat.le_add_left _ _)))

/-- The gap passing through the integer angle has the claimed large
residue after phase multiplication; there is no hidden assumption that
the degree is prime. `P=d^s`, `D=d^n`. -/
theorem wrap_gap {D A P q : Nat}
    (hD : 2 ≤ D) (hA : 0 < A) (hAl : A < D)
    (hP : 0 < P) (hPl : P < D) (hq : 4 ≤ q)
    (hnd : ¬ D ∣ P*A) :
    A*(D-1) < (P*(D^q-1-A*(D^(q-1)-1))) % (D^q-1) := by
  let C := P*A
  let a := C/D
  let b := C%D
  let E := D^(q-1)
  let N := D^q-1
  let gap := N-A*(E-1)
  let R := N-b*E+(C-a)
  have hDpos : 0 < D := by omega
  have hEpos : 0 < E := Nat.pow_pos hDpos
  have hDE : D*E=D^q := by
    unfold E
    calc
      D * D^(q-1) = D^1 * D^(q-1) := by simp
      _ = D^(1+(q-1)) := (Nat.pow_add _ _ _).symm
      _ = D^q := by congr 1; omega
  have hN : N+1 = D^q := by
    unfold N
    exact Nat.sub_add_cancel (Nat.pow_pos hDpos)
  have hC : C = a*D+b := by
    unfold a b
    have h := Nat.div_add_mod C D
    rw [Nat.mul_comm D] at h
    exact h.symm
  have haP : a < P := by
    unfold a C
    exact (Nat.div_lt_iff_lt_mul hDpos).2 (Nat.mul_lt_mul_of_pos_left hAl hP)
  have hbpos : 0 < b := by
    by_cases h : b=0
    · have hd : D ∣ C := Nat.dvd_of_mod_eq_zero h
      exact False.elim (hnd hd)
    · exact Nat.pos_of_ne_zero h
  have hbD : b < D := Nat.mod_lt C hDpos
  have hPC : P ≤ C := by
    unfold C
    simpa using Nat.mul_le_mul_left P (show 1 ≤ A by omega)
  have haC : a < C := Nat.lt_of_lt_of_le haP hPC
  have hC2 : C < D^2 := by
    unfold C
    calc
      P*A < P*D := Nat.mul_lt_mul_of_pos_left hAl hP
      _ < D*D := Nat.mul_lt_mul_of_pos_right hPl hDpos
      _ = D^2 := (Nat.pow_two _).symm
  have htwoD : 2*D ≤ D^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right D hD
  have h3E : D^3 ≤ E := Nat.pow_le_pow_right hDpos (by omega)
  have hEbig : 2*D^2 ≤ E := by
    calc
      2*D^2 = D^2*2 := Nat.mul_comm _ _
      _ ≤ D^2*D := Nat.mul_le_mul_left _ hD
      _ = D^3 := (Nat.pow_succ _ _).symm
      _ ≤ E := h3E
  have hU : A*(D-1) < D^2 := by
    calc
      A*(D-1) ≤ A*D := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ < D*D := Nat.mul_lt_mul_of_pos_right hAl hDpos
      _ = D^2 := (Nat.pow_two _).symm
  have hAE : A*(E-1) ≤ N := by
    have haux : A*(E-1) ≤ A*E := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hlt : A*E < D*E := Nat.mul_lt_mul_of_pos_right hAl hEpos
    rw [hDE, ← hN] at hlt
    omega
  have hbEN : b*E ≤ N := by
    have hlt : b*E < D*E := Nat.mul_lt_mul_of_pos_right hbD hEpos
    rw [hDE, ← hN] at hlt
    omega
  have hbEnext : b*E+E ≤ N+1 := by
    have haux : (b+1)*E ≤ D*E := Nat.mul_le_mul_right E (by omega)
    simpa only [Nat.add_mul, Nat.one_mul, hDE, ← hN] using haux
  have hbE : E ≤ b*E := by
    simpa using Nat.mul_le_mul_right E (show 1 ≤ b by omega)
  have hRlt : R < N := by
    have hlt : C < E := by omega
    have hca : C-a ≤ C := Nat.sub_le _ _
    have hlt' : C-a < b*E := Nat.lt_of_le_of_lt hca (Nat.lt_of_lt_of_le hlt hbE)
    unfold R
    omega
  have hRmin : A*(D-1) < R := by
    have hdiff : E-1 ≤ N-b*E := by omega
    have h₁ : D^2 ≤ E-1 := by omega
    exact Nat.lt_of_lt_of_le hU (Nat.le_trans h₁ (Nat.le_trans hdiff (Nat.le_add_right _ _)))
  -- Both expansions give the same sum after adding `C*(E-1)`.
  have hCE : C*E=a*N+a+b*E := by
    calc
      C*E=(a*D+b)*E := by rw [hC]
      _=a*(D*E)+b*E := by rw [Nat.add_mul, Nat.mul_assoc]
      _=a*(N+1)+b*E := by rw [hDE, hN]
      _=a*N+a+b*E := by rw [Nat.mul_add, Nat.mul_one]
  have hCterm : C*(E-1)+C=C*E := by
    calc
      C*(E-1)+C=C*(E-1)+C*1 := by rw [Nat.mul_one]
      _=C*((E-1)+1) := (Nat.mul_add _ _ _).symm
      _=C*E := by congr 1; omega
  have hRplus : R+C*(E-1)=(a+1)*N := by
    rw [Nat.add_mul, Nat.one_mul]
    unfold R
    omega
  have hGapPlus : P*gap+C*(E-1)=P*N := by
    have heq : gap+A*(E-1)=N := Nat.sub_add_cancel hAE
    calc
      P*gap+C*(E-1)=P*gap+P*(A*(E-1)) := by unfold C; ac_rfl
      _=P*(gap+A*(E-1)) := (Nat.mul_add _ _ _).symm
      _=P*N := by rw [heq]
  have hPN : P*N=(P-(a+1))*N+(a+1)*N := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (show a+1 ≤ P by omega)]
  have hgap_eq : P*gap=(P-(a+1))*N+R := by omega
  change A*(D-1) < (P*gap)%N
  rw [hgap_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hRlt]
  exact hRmin

/-- All adjacent gaps in phases `s` strictly between `0` and `n` have
larger integer numerators than the first gap in the critical-value phase.

The chosen two external blocks differ by `A`; their last-digit condition
is the explicit hypothesis `A % d = 1`. -/
theorem sibling_gap_phase_min {d n A q s : Nat}
    (hd : 2 ≤ d) (hmod : A % d = 1) (hA : A < d^n)
    (hq : 4 ≤ q) (hs0 : 0 < s) (hs : s < n) :
    (∀ j ≤ q-2,
      A*(d^n-1) < (d^s*(A*(d^n-1))*(d^n)^j) % ((d^n)^q-1)) ∧
    A*(d^n-1) < (d^s*((d^n)^q-1-A*((d^n)^(q-1)-1))) % ((d^n)^q-1) := by
  let D := d^n
  let P := d^s
  let C := P*A
  have hD : 2 ≤ D := by
    have hh : d ≤ d^n := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0 < d by omega)
        (show 1 ≤ n by omega)
    exact Nat.le_trans hd hh
  have hP : 0 < P := Nat.pow_pos (by omega)
  have hP2 : 2 ≤ P := by
    have hh : d ≤ d^s := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0 < d by omega)
        (show 1 ≤ s by omega)
    exact Nat.le_trans hd hh
  have h2P : 2*P ≤ D := twice_phase_scale_le hd hs
  have hPl : P < D := by omega
  have hApos : 0 < A := by
    by_cases h : A=0
    · rw [h, Nat.zero_mod] at hmod
      omega
    · exact Nat.pos_of_ne_zero h
  have hAC : A < C := by
    have hh : 2*A ≤ C := Nat.mul_le_mul_right A hP2
    omega
  have h2C : 2*C < D^2 := by
    calc
      2*C=(2*P)*A := by unfold C; ac_rfl
      _ ≤ D*A := Nat.mul_le_mul_right _ h2P
      _ < D*D := Nat.mul_lt_mul_of_pos_left hA (by omega : 0 < D)
      _ = D^2 := (Nat.pow_two _).symm
  have hC : C < D^2 := by omega
  have hnd : ¬ D ∣ C := not_dvd_scaled_digit_difference hd hs hmod
  constructor
  · intro j hj
    by_cases hh : j+3 ≤ q
    · have h := early_nonwrap_gap hD hAC h2C hq hh
      simpa only [D, P, C, Nat.mul_assoc] using h
    · have heq : j=q-2 := by omega
      subst j
      have h := late_nonwrap_gap hD hA hC hq hnd
      simpa only [D, P, C, Nat.mul_assoc] using h
  · exact wrap_gap hD hApos hA hP hPl hq hnd

/-- In phase zero, the smallest adjacent positive numerator is
`A*(D−1)`. The cyclic wrap is strictly larger. -/
theorem sibling_gap_initial_min {D A q : Nat}
    (hD : 2 ≤ D) (hA0 : 0 < A) (hA : A < D) (hq : 4 ≤ q) :
    (∀ j, 0 < j → A*(D-1) < A*(D-1)*D^j) ∧
      A*(D-1) < D^q-1-A*(D^(q-1)-1) := by
  have hDpos : 0 < D := by omega
  have hUpos : 0 < A*(D-1) := Nat.mul_pos hA0 (by omega)
  constructor
  · intro j hj
    have hDj : D ≤ D^j := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right hDpos (show 1 ≤ j by omega)
    have hDj' : 1 < D^j := by omega
    simpa using Nat.mul_lt_mul_of_pos_left hDj' hUpos
  · let E := D^(q-1)
    let N := D^q-1
    have hDE : D*E=D^q := by
      unfold E
      calc
        D * D^(q-1) = D^1 * D^(q-1) := by simp
        _ = D^(1+(q-1)) := (Nat.pow_add _ _ _).symm
        _ = D^q := by congr 1; omega
    have hN : N+1=D^q := Nat.sub_add_cancel (Nat.pow_pos hDpos)
    have h2D2 : 2*D^2≤D^3 := by
      calc
        2*D^2=D^2*2 := Nat.mul_comm _ _
        _ ≤ D^2*D := Nat.mul_le_mul_left _ hD
        _ = D^3 := (Nat.pow_succ _ _).symm
    have h3E : D^3≤E := Nat.pow_le_pow_right hDpos (by omega)
    have hEbig : D^2 ≤ E-1 := by
      have hpos : 0 < D^2 := Nat.pow_pos hDpos
      omega
    have hAterm : A*(E-1)≤(D-1)*E :=
      Nat.le_trans (Nat.mul_le_mul_left A (Nat.sub_le _ _))
        (Nat.mul_le_mul_right E (by omega))
    have hDEsub : (D-1)*E + E = D^q := by
      calc
        (D-1)*E + E = (D-1)*E+1*E := by rw [Nat.one_mul]
        _ = ((D-1)+1)*E := (Nat.add_mul _ _ _).symm
        _ = D*E := by congr 1; omega
        _ = D^q := hDE
    have hgap : E-1≤N-A*(E-1) := by omega
    have hU : A*(D-1)<D^2 := by
      calc
        A*(D-1) ≤ A*D := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ < D*D := Nat.mul_lt_mul_of_pos_right hA hDpos
        _ = D^2 := (Nat.pow_two _).symm
    exact Nat.lt_of_lt_of_le hU (Nat.le_trans hEbig hgap)

/-- Geometric sum `1+D+...+D^(q-1)` (the numerator of an all-one word). -/
def blockSum (D : Nat) : Nat → Nat
  | 0 => 0
  | q+1 => D^q + blockSum D q

theorem blockSum_identity {D : Nat} (hD : 1 ≤ D) (q : Nat) :
    (D-1)*blockSum D q=D^q-1 := by
  induction q with
  | zero => simp [blockSum]
  | succ q ih =>
    have hpos : 0 < D := by omega
    have hqpow : 0 < D^q := Nat.pow_pos hpos
    have hmono : D^q ≤ D^(q+1) := Nat.pow_le_pow_right hpos (by omega)
    have hpart : (D-1)*D^q=D^(q+1)-D^q := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm D, ← Nat.pow_succ]
    rw [blockSum, Nat.mul_add, ih, hpart]
    omega

/-- Value of a finite word in base `D`, with the first letter most significant. -/
def blockValue (D : Nat) : List Nat → Nat
  | [] => 0
  | a :: w => a * D^w.length + blockValue D w

theorem blockValue_repeated (D A : Nat) (q : Nat) :
    blockValue D (List.replicate q A) = A * blockSum D q := by
  induction q with
  | zero => simp [blockValue, blockSum]
  | succ q ih =>
    rw [List.replicate_succ, blockValue, List.length_replicate, ih, blockSum,
      Nat.mul_add]

/-- Exact numerator of the finite word `A0^i A1 A0^j`, where `A1=A0+A`.
The value of the endlessly repeated word is this numerator divided by
`D^(i+1+j)-1`. -/
theorem blockValue_singleReplacement (D A0 A i j : Nat) :
    blockValue D (List.replicate i A0 ++ (A0+A) :: List.replicate j A0) =
      A0*blockSum D (i+1+j) + A*D^j := by
  induction i with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, blockValue, List.length_replicate,
      blockValue_repeated, Nat.zero_add]
    rw [Nat.add_comm 1 j, blockSum, Nat.add_mul, Nat.mul_add]
    ac_rfl
  | succ i ih =>
    rw [List.replicate_succ, List.cons_append, blockValue, ih]
    have hlen : (List.replicate i A0 ++ (A0+A) :: List.replicate j A0).length = i+1+j := by
      simp only [List.length_append, List.length_replicate, List.length_cons]
      omega
    rw [hlen, show i+1+1+j=(i+1+j)+1 by omega, blockSum, Nat.mul_add]
    ac_rfl

/-- Angle word numerator indexed by the location `l` of the single `A1`.
This is the exact formula behind the sibling angular difference, before
division by `D^q-1`. -/
theorem sibling_word_numerator {D A0 A q l : Nat} (hl : 1 ≤ l) (hlq : l ≤ q) :
    blockValue D (List.replicate (l-1) A0 ++ (A0+A) :: List.replicate (q-l) A0) =
      A0 * blockSum D q + A*D^(q-l) := by
  have h := blockValue_singleReplacement D A0 A (l-1) (q-l)
  rw [show l-1+1+(q-l)=q by omega] at h
  exact h

/-- Consecutive words have the claimed numerator gap. -/
theorem sibling_consecutive_gap {D A0 A q l : Nat}
    (hlq : l < q) :
    (A0*blockSum D q+A*D^(q-l)) -
      (A0*blockSum D q+A*D^(q-(l+1))) = A*(D-1)*D^(q-l-1) := by
  have hpow : D^(q-l)=D*D^(q-l-1) := by
    calc
      D^(q-l)=D^((q-l-1)+1) := by congr 1; omega
      _=D^(q-l-1)*D := Nat.pow_succ _ _
      _=D*D^(q-l-1) := Nat.mul_comm _ _
  rw [show q-(l+1)=q-l-1 by omega, hpow]
  rw [Nat.add_sub_add_left, ← Nat.mul_sub]
  have hp : D*D^(q-l-1)-D^(q-l-1) = (D-1)*D^(q-l-1) := by
    rw [Nat.sub_mul, Nat.one_mul]
  rw [hp]
  ac_rfl

/-- Difference between the largest and smallest sibling-word numerators,
which determines the remaining cyclic gap. -/
theorem sibling_extreme_gap (D A0 A q : Nat) :
    (A0*blockSum D q+A*D^(q-1)) - (A0*blockSum D q+A) =
      A*(D^(q-1)-1) := by
  rw [Nat.add_sub_add_left]
  have he : A*D^(q-1)-A*1=A*(D^(q-1)-1) := (Nat.mul_sub _ _ _).symm
  rw [Nat.mul_one] at he
  exact he

/-- Exact integer identity for the final precritical angle shift. After
division by `d*((d^n)^q-1)`, this says that the shift is `1/d` modulo
an integer together with the small angular error `A/(d*((d^n)^q-1))`.
The condition `A%d=1` is essential for this specified branch. -/
theorem sibling_precritical_digit_identity {d n q A : Nat}
    (hd : 2 ≤ d) (hn : 0 < n) (hq : 0 < q) (hmod : A % d=1) :
    d*(d^(n*q-1)*A) = (d*(A/d))*((d^n)^q-1) + ((d^n)^q-1) + A := by
  let N := (d^n)^q-1
  have hD : 0 < (d^n)^q := Nat.pow_pos (Nat.pow_pos (by omega))
  have hN : N+1 = (d^n)^q := Nat.sub_add_cancel hD
  have hNq : 0 < n*q := Nat.mul_pos hn hq
  have hexp : d*d^(n*q-1)=(d^n)^q := by
    calc
      d*d^(n*q-1)=d^(n*q-1)*d := Nat.mul_comm _ _
      _=d^((n*q-1)+1) := (Nat.pow_succ _ _).symm
      _=d^(n*q) := by congr 1; omega
      _=(d^n)^q := Nat.pow_mul _ _ _
  have hdigit : d*(A/d)+1=A := by
    simpa only [hmod] using Nat.div_add_mod A d
  change d*(d^(n*q-1)*A)=(d*(A/d))*N+N+A
  calc
    d*(d^(n*q-1)*A)=(d*d^(n*q-1))*A := by ac_rfl
    _=(N+1)*A := by rw [hexp, hN]
    _=A*N+A := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm N A]
    _=(d*(A/d)+1)*N+A := by rw [hdigit]
    _=(d*(A/d))*N+N+A := by rw [Nat.add_mul, Nat.one_mul]

/-! ## Abstract quantitative contraction along weak records

The geometric estimates for the actual child copies are explicit hypotheses.
This section proves their scalar consequences, including the need for
arbitrarily late large records rather than a bound at one fixed record.
-/

open Filter Topology

theorem weak_record_shrinking (p : ℕ → ℕ) (size rate : ℕ → ℝ)
    (size_nonneg : ∀ j, 0 ≤ size j) (size_anti : Antitone size)
    (hunbounded : ∀ b, ∃ n, b ≤ p n) (threshold : ℕ)
    (hbound : ∀ j, WeakRecord p j → threshold ≤ p j → size j ≤ rate (p j))
    (hrate : Tendsto rate atTop (𝓝 0)) : Tendsto size atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hrate ε hε
  obtain ⟨j, _, hjhigh, hjrecord⟩ :=
    weak_record_unbounded p hunbounded 0 (max threshold N)
  have hjthreshold : threshold ≤ p j := le_trans (Nat.le_max_left _ _) hjhigh
  have hjN : N ≤ p j := le_trans (Nat.le_max_right _ _) hjhigh
  have hsmall : rate (p j) < ε := by
    have hr := hN (p j) hjN
    rw [Real.dist_eq, sub_zero] at hr
    exact (abs_lt.mp hr).2
  refine ⟨j, ?_⟩
  intro n hn
  have hlt : size n < ε := lt_of_le_of_lt
    ((size_anti hn).trans (hbound j hjrecord hjthreshold)) hsmall
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (size_nonneg n)] using hlt

/-- A uniformly bounded chart scale and a genuine negative power in the
record estimate force the whole antitone size sequence to shrink. -/
theorem weak_record_rpow_shrinking (p : ℕ → ℕ) (size scale : ℕ → ℝ)
    (size_nonneg : ∀ j, 0 ≤ size j) (size_anti : Antitone size)
    (hunbounded : ∀ b, ∃ n, b ≤ p n) (threshold : ℕ)
    (ε C S : ℝ) (hε : 0 < ε) (hC : 0 ≤ C) (hscale : ∀ j, scale j ≤ S)
    (hbound : ∀ j, WeakRecord p j → threshold ≤ p j →
      size j ≤ C * scale j * (p j : ℝ) ^ (-ε)) :
    Tendsto size atTop (𝓝 0) := by
  let rate : ℕ → ℝ := fun p => (C*S) * (p : ℝ) ^ (-ε)
  have hlim : Tendsto (fun p : ℕ => (p : ℝ) ^ (-ε)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hε).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hrate : Tendsto rate atTop (𝓝 0) := by
    simpa only [rate, mul_zero] using hlim.const_mul (C*S)
  apply weak_record_shrinking p size rate size_nonneg size_anti hunbounded threshold _ hrate
  intro j hj hthreshold
  have hp := Real.rpow_nonneg (Nat.cast_nonneg (p j)) (-ε)
  have hs : C*scale j ≤ C*S := mul_le_mul_of_nonneg_left (hscale j) hC
  exact (hbound j hj hthreshold).trans (mul_le_mul_of_nonneg_right hs hp)

/-- Taking an integer sibling order costs only a factor two when the real
target is at least 2. -/
theorem floor_reciprocal_le (x : ℝ) (hx : 2 ≤ x) :
    1 / (⌊x⌋₊ : ℝ) ≤ 2 / x := by
  have hf := Nat.lt_floor_add_one x
  have hhalf : x/2 ≤ (⌊x⌋₊ : ℝ) := by linarith
  have hhalfpos : 0 < x/2 := by linarith
  calc
    1 / (⌊x⌋₊ : ℝ) ≤ 1 / (x/2) := one_div_le_one_div_of_le hhalfpos hhalf
    _ = 2 / x := one_div_div _ _

/-- Exponential PLY bound reduces to a linear bound on a sufficiently small
nonnegative exponent. -/
theorem exp_displacement_le {z x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hz : z ≤ Real.exp x - 1) : z ≤ 2*x := by
  have habs := Real.abs_exp_sub_one_le (show |x| ≤ 1 by simpa [abs_of_nonneg hx] using hx1)
  exact hz.trans (le_trans (le_abs_self _) (by simpa only [abs_of_nonneg hx] using habs))

/-- Scalar part of both ordinary PLY cases. The exponent `θ=0`, `k=1`
recovers the ordinary loop case, and `k ≤ p^θ` handles the previous-parent
loop. The geometric loop bound is a hypothesis. -/
theorem ply_record_displacement {p C A L k α θ z : ℝ}
    (hp : 1 ≤ p) (hC : 0 ≤ C) (hA : 0 ≤ A) (hα : 0 ≤ α)
    (hk : 0 ≤ k) (hkBound : k ≤ p^θ) (hL : L ≤ A*p^α)
    (hsmall : C*(1+A)*p^(θ+α-1) ≤ 1)
    (hPLY : z ≤ Real.exp (C*k*(1+L)/p) - 1) :
    z ≤ 2*C*(1+A)*p^(θ+α-1) := by
  have hp0 : 0 < p := by linarith
  have hpα : 1 ≤ p^α := Real.one_le_rpow hp hα
  have hL' : 1+L ≤ (1+A)*p^α := by
    rw [add_mul, one_mul]
    linarith
  have hK : 0 ≤ (1+A)*p^α :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hp0.le _)
  have hexp : C*k*(1+L)/p ≤ C*(1+A)*p^(θ+α-1) := by
    calc
      C*k*(1+L)/p ≤ (C*k*((1+A)*p^α))/p :=
        (div_le_div_iff_of_pos_right hp0).2
          (mul_le_mul_of_nonneg_left hL' (mul_nonneg hC hk))
      _ ≤ (C*p^θ*((1+A)*p^α))/p :=
        (div_le_div_iff_of_pos_right hp0).2
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkBound hC) hK)
      _ = C*(1+A)*p^(θ+α-1) := by
        rw [Real.rpow_sub hp0, Real.rpow_one, Real.rpow_add hp0]
        ring
  have hx : 0 ≤ C*(1+A)*p^(θ+α-1) :=
    mul_nonneg (mul_nonneg hC (by linarith)) (Real.rpow_nonneg hp0.le _)
  have hz : z ≤ Real.exp (C*(1+A)*p^(θ+α-1)) - 1 :=
    hPLY.trans (sub_le_sub_right (Real.exp_le_exp.2 hexp) 1)
  calc
    z ≤ 2*(C*(1+A)*p^(θ+α-1)) := exp_displacement_le hx hsmall hz
    _ = 2*C*(1+A)*p^(θ+α-1) := by ring

/-- A strictly faster negative power eventually lies strictly inside the
cutoff radius, regardless of its fixed real prefactor. -/
theorem eventual_rpow_strict_comparison {K α β : ℝ} (hab : α < β) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → K*(p : ℝ)^(-β) < (p : ℝ)^(-α) := by
  have hδ : 0 < β-α := by linarith
  have hlim : Tendsto (fun p : ℕ => (p : ℝ)^(-(β-α))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hδ).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hlimK : Tendsto (fun p : ℕ => K*(p : ℝ)^(-(β-α))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul K
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlimK.eventually_lt_const (by norm_num : (0:ℝ) < 1))
  refine ⟨max 1 N, ?_⟩
  intro p hp
  have hp1 : 1 ≤ p := le_trans (Nat.le_max_left _ _) hp
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hpN : N ≤ p := le_trans (Nat.le_max_right _ _) hp
  have hpowpos : 0 < (p : ℝ)^(-α) := Real.rpow_pos_of_pos hp0 _
  calc
    K*(p : ℝ)^(-β) = (K*(p : ℝ)^(-(β-α)))*(p : ℝ)^(-α) := by
      rw [show -β = -(β-α) + (-α) by ring, Real.rpow_add hp0]
      ring
    _ < 1*(p : ℝ)^(-α) := mul_lt_mul_of_pos_right (hN p hpN) hpowpos
    _ = (p : ℝ)^(-α) := one_mul _

/-- The scalar cutoff for the root-near sibling is finite for every strictly
positive prescribed exponent. -/
theorem sibling_floor_cutoff (θ : ℝ) (hθ : 0 < θ) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → 2 ≤ (p : ℝ) ^ (θ/2) := by
  have hlim : Tendsto (fun p : ℕ => (p : ℝ) ^ (θ/2)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < θ/2 by linarith)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun p : ℕ => (p : ℝ)) atTop atTop)
  exact eventually_atTop.mp (hlim.eventually_ge_atTop 2)

/-- Abstract assembly of the two ordinary record cases and the hard
root-near case with an integer sibling order. The three whole-copy bounds
are explicit hypotheses, with their separate actual geometric proofs
not asserted here. -/
theorem three_range_record_shrinking
    (p k : ℕ → ℕ) (size scale rootDistance : ℕ → ℝ)
    (threshold : ℕ) (b θ β C S : ℝ)
    (hθ : 0 < θ) (hβ : 0 < β) (hC : 0 ≤ C)
    (size_nonneg : ∀ j, 0 ≤ size j) (size_anti : Antitone size)
    (scale_nonneg : ∀ j, 0 ≤ scale j) (scale_bound : ∀ j, scale j ≤ S)
    (hunbounded : ∀ r, ∃ n, r ≤ p n)
    (hfar : ∀ j, WeakRecord p j → threshold ≤ p j →
      (p j : ℝ)^(-b) ≤ rootDistance j →
      size j ≤ C*scale j*(p j : ℝ)^(-β))
    (hsmall : ∀ j, WeakRecord p j → threshold ≤ p j →
      rootDistance j < (p j : ℝ)^(-b) → (k j : ℝ) ≤ (p j : ℝ)^θ →
      size j ≤ C*scale j*(p j : ℝ)^(-β))
    (hhard : ∀ j, WeakRecord p j → threshold ≤ p j →
      rootDistance j < (p j : ℝ)^(-b) → (p j : ℝ)^θ < (k j : ℝ) →
      size j ≤ C*scale j * (1 / (⌊(p j : ℝ)^(θ/2)⌋₊ : ℝ))) :
    Tendsto size atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := sibling_floor_cutoff θ hθ
  let P := max 1 (max N threshold)
  let ε := min β (θ/2)
  have hε : 0 < ε := lt_min hβ (by linarith)
  have h2C : 0 ≤ 2*C := by linarith
  apply weak_record_rpow_shrinking p size scale size_nonneg size_anti hunbounded P
    ε (2*C) S hε h2C scale_bound
  intro j hj hjP
  have hj1 : 1 ≤ p j := le_trans (Nat.le_max_left _ _) hjP
  have hjN : N ≤ p j := le_trans (Nat.le_max_left N threshold)
    (le_trans (Nat.le_max_right 1 (max N threshold)) hjP)
  have hjth : threshold ≤ p j := le_trans (Nat.le_max_right N threshold)
    (le_trans (Nat.le_max_right 1 (max N threshold)) hjP)
  have hp1 : (1 : ℝ) ≤ (p j : ℝ) := by exact_mod_cast hj1
  have hprod : 0 ≤ C*scale j := mul_nonneg hC (scale_nonneg j)
  have hprod2 : 0 ≤ (2*C)*scale j := mul_nonneg h2C (scale_nonneg j)
  have hpowβ : (p j : ℝ)^(-β) ≤ (p j : ℝ)^(-ε) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg (min_le_left _ _))
  have hpowθ : (p j : ℝ)^(-(θ/2)) ≤ (p j : ℝ)^(-ε) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg (min_le_right _ _))
  have aux (hh : size j ≤ C*scale j*(p j : ℝ)^(-β)) :
      size j ≤ (2*C)*scale j*(p j : ℝ)^(-ε) := by
    calc
      size j ≤ C*scale j*(p j : ℝ)^(-β) := hh
      _ ≤ C*scale j*(p j : ℝ)^(-ε) := mul_le_mul_of_nonneg_left hpowβ hprod
      _ ≤ (2*C)*scale j*(p j : ℝ)^(-ε) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
        linarith [hprod]
  by_cases hf : (p j : ℝ)^(-b) ≤ rootDistance j
  · exact aux (hfar j hj hjth hf)
  · have hn : rootDistance j < (p j : ℝ)^(-b) := lt_of_not_ge hf
    by_cases hk : (k j : ℝ) ≤ (p j : ℝ)^θ
    · exact aux (hsmall j hj hjth hn hk)
    · have hb : (p j : ℝ)^θ < (k j : ℝ) := lt_of_not_ge hk
      calc
        size j ≤ C*scale j * (1 / (⌊(p j : ℝ)^(θ/2)⌋₊ : ℝ)) :=
          hhard j hj hjth hn hb
        _ ≤ C*scale j * (2 / ((p j : ℝ)^(θ/2))) :=
          mul_le_mul_of_nonneg_left (floor_reciprocal_le _ (hN _ hjN)) hprod
        _ = (2*C)*scale j*(p j : ℝ)^(-(θ/2)) := by
          rw [Real.rpow_neg (by linarith : 0 ≤ (p j : ℝ)), div_eq_mul_inv]
          ring
        _ ≤ (2*C)*scale j*(p j : ℝ)^(-ε) := mul_le_mul_of_nonneg_left hpowθ hprod2

end GeneralMultibrot.UnboundedQuantitative
