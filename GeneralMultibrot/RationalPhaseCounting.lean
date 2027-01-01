/-
Degree-general congruence replacing the quadratic parity argument in
Kurik, mandelbrot-mlc, MilSI.lean (pinned commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0).
This arithmetic theorem does not assume that higher-degree parameter
rays come in pairs. For d≥3 they do not: co-roots carry one ray.
The intended grouping is by full hyperbolic component (d ray occurrences
at root and co-roots); verifying that actual geometric grouping is a
separate step, not assumed in the arithmetic proof.
-/
module

public import GeneralMultibrot.ParameterRayClassification

noncomputable section

@[expose] public section

open Set Filter Topology

namespace GeneralMultibrot.RationalPhaseCounting

/-- All real representatives of angles fixed by multiplication by d^N
modulo one. -/
def fixedAngles (d N : ℕ) : Set ℝ := {x | ∃ j : ℤ, ((d:ℝ)^N-1)*x=j}

/-- Count with explicit floor and ceiling; no hidden asymptotic bound. -/
def intervalCount (d N : ℕ) (a b : ℝ) : ℤ :=
  ⌈((d:ℝ)^N-1)*b⌉-1-⌊((d:ℝ)^N-1)*a⌋

theorem fixedAngles_count_between {d N : ℕ} (hd : 2≤d) (hN : 0<N)
    {a b : ℝ} (hab : a<b) :
    ((fixedAngles d N ∩ Ioo a b).ncard : ℤ)=intervalCount d N a b := by
  classical
  have hpos : 0<(d:ℝ)^N-1 := sub_pos.mpr (one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hN.ne')
  have hEq : fixedAngles d N ∩ Ioo a b =
      (fun j : ℤ => (j:ℝ)/((d:ℝ)^N-1)) ''
       (Finset.Ioo ⌊((d:ℝ)^N-1)*a⌋ ⌈((d:ℝ)^N-1)*b⌉ : Finset ℤ) := by
    ext u
    simp only [mem_inter_iff,mem_image,Finset.coe_Ioo,mem_Ioo,fixedAngles,mem_ofPred_eq]
    constructor
    · rintro ⟨⟨m,hm⟩,h₁,h₂⟩
      refine ⟨m,⟨Int.floor_lt.mpr ?_,Int.lt_ceil.mpr ?_⟩,?_⟩
      · rw [← hm]; exact mul_lt_mul_of_pos_left h₁ hpos
      · rw [← hm]; exact mul_lt_mul_of_pos_left h₂ hpos
      · rw [← hm]; field_simp
    · rintro ⟨m,⟨h₁,h₂⟩,rfl⟩
      have h₃ := Int.floor_lt.mp h₁
      have h₄ := Int.lt_ceil.mp h₂
      have ha : a < (m:ℝ)/((d:ℝ)^N-1) := by rw [lt_div_iff₀ hpos]; linarith
      have hb : (m:ℝ)/((d:ℝ)^N-1)<b := by rw [div_lt_iff₀ hpos]; linarith
      exact ⟨⟨m,by field_simp⟩,ha,hb⟩
  have hle : ⌊((d:ℝ)^N-1)*a⌋ < ⌈((d:ℝ)^N-1)*b⌉ :=
    Int.floor_lt.mpr ((mul_lt_mul_of_pos_left hab hpos).trans_le (Int.le_ceil _))
  rw [hEq,ncard_image_of_injective _ (fun i j h => by
    have h' := (div_left_inj₀ hpos.ne').mp h
    exact_mod_cast h'),ncard_coe_finset,Int.card_Ioo]
  unfold intervalCount
  omega

/-- Exact count difference between N=l and N=l+P if both endpoints
are eventually periodic with common eventual period P. -/
theorem intervalCount_difference {d l P : ℕ} {a b : ℝ} {i j : ℤ}
    (hi : (d:ℝ)^l*((d:ℝ)^P-1)*a=i)
    (hj : (d:ℝ)^l*((d:ℝ)^P-1)*b=j) :
    intervalCount d (l+P) a b-intervalCount d l a b=j-i := by
  have q₁ : ((d:ℝ)^(l+P)-1)*a = ((d:ℝ)^l-1)*a+i := by rw [← hi,pow_add]; ring
  have q₂ : ((d:ℝ)^(l+P)-1)*b = ((d:ℝ)^l-1)*b+j := by rw [← hj,pow_add]; ring
  unfold intervalCount
  rw [q₁,q₂,Int.ceil_add_intCast,Int.floor_add_intCast]
  ring

/-- A genuinely minimal positive preperiod means the numerator is
not divisible by d, including composite d. -/
theorem minimal_preperiod_not_dvd {d l P : ℕ} (hd : 2≤d) (hl : 0<l)
    {a : ℝ} {i : ℤ}
    (hi : (d:ℝ)^l*((d:ℝ)^P-1)*a=i)
    (hmin : ∀ m : ℤ,(d:ℝ)^(l-1)*((d:ℝ)^P-1)*a≠m) :
    ¬ (d:ℤ)∣i := by
  rintro ⟨m,hm⟩
  apply hmin m
  obtain ⟨k,rfl⟩ : ∃ k,l=k+1 := ⟨l-1,by omega⟩
  rw [hm,pow_succ] at hi
  push_cast at hi
  have hdR : (d:ℝ)≠0 := by exact_mod_cast (show d≠0 by omega)
  rw [show k+1-1=k by omega]
  apply mul_left_cancel₀ hdR
  linear_combination hi

/-- General-d substitute for the parity contradiction. If one endpoint
is genuinely strictly preperiodic and the other periodic, the number of
N-fixed rational angles in this interval cannot have the same residue
modulo d when N increases from its minimal preperiod l to l+P. -/
theorem preperiodic_interval_congruence_obstruction {d l P : ℕ}
    (hd : 2≤d) (hl : 0<l) (hP : 0<P) {a b : ℝ} (hab : a<b)
    {i j : ℤ} (hi : (d:ℝ)^l*((d:ℝ)^P-1)*a=i)
    (hj : (d:ℝ)^l*((d:ℝ)^P-1)*b=j)
    (hne : (¬ (d:ℤ)∣i) ∧ (d:ℤ)∣j ∨ (d:ℤ)∣i ∧ ¬ (d:ℤ)∣j) :
    ¬ (d:ℤ) ∣ ((fixedAngles d (l+P) ∩ Ioo a b).ncard : ℤ) -
      ((fixedAngles d l ∩ Ioo a b).ncard : ℤ) := by
  intro h
  rw [fixedAngles_count_between hd (by omega : 0<l+P) hab,
    fixedAngles_count_between hd hl hab,intervalCount_difference hi hj] at h
  rcases hne with ⟨hn,hy⟩ | ⟨hy,hn⟩
  · have hh := dvd_sub hy h
    apply hn
    simpa using hh
  · have hh := dvd_add h hy
    apply hn
    convert hh using 1; ring

end GeneralMultibrot.RationalPhaseCounting
