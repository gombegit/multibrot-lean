/-
Private GeneralMultibrot research development.
The exact partial inverse degree and marked arm relation for the
canonical total periodic actual based inverse family.
-/
module
public import GeneralMultibrot.UnboundedActualBasedFamily
public import GeneralMultibrot.UnboundedActualPartialArmShift
public import GeneralMultibrot.UnboundedActualBasedCovers
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualBasedFamilyArms
open UnboundedActualBasedFamily UnboundedActualPartialArmShift
open UnboundedCuspTheory UnboundedActualCenterWind
open CenterPhaseDynamics CenterPhaseJordan
open UnboundedActualCenterNetLift
set_option maxHeartbeats 1800000

def phaseIdx (n : ℕ) (i : ℤ) : ℕ := (i%(n:ℤ)).toNat
lemma phaseIdx_cast {n : ℕ} (hn : 0<n) (i : ℤ) : (phaseIdx n i:ℤ)=i%n :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hn.ne'))
lemma phaseIdx_lt {n : ℕ} (hn : 0<n) (i : ℤ) : phaseIdx n i<n := by
  have hh := phaseIdx_cast hn i
  have hlt := Int.emod_lt_of_pos i (show (0:ℤ)<n by exact_mod_cast hn)
  omega
lemma phaseIdx_add_nat {n : ℕ} (hn : 0<n) (i : ℤ) (a : ℕ) :
    phaseIdx n (i+a)=(phaseIdx n i+a)%n := by
  have hmod : Int.ModEq (n:ℤ) i (phaseIdx n i:ℤ) := by
    change i%n=(phaseIdx n i:ℤ)%n
    rw [phaseIdx_cast hn,Int.emod_emod]
  have h : Int.ModEq (n:ℤ) (i+a) ((phaseIdx n i:ℤ)+a) := hmod.add_right _
  change (i+a)%n=((phaseIdx n i:ℤ)+a)%n at h
  rw [←phaseIdx_cast hn (i+a)] at h
  exact_mod_cast h
lemma phaseIdx_period {n : ℕ} (hn : 0<n) (i : ℤ) : phaseIdx n (i+n)=phaseIdx n i := by
  rw [phaseIdx_add_nat hn,Nat.add_mod,Nat.mod_self,add_zero,Nat.mod_mod,Nat.mod_eq_of_lt (phaseIdx_lt hn i)]
lemma phaseIdx_back {n : ℕ} (hn : 0<n) (i : ℤ) : phaseIdx n (i-n)=phaseIdx n i := by
  have hh := phaseIdx_period hn (i-n)
  rw [sub_add_cancel] at hh; exact hh.symm

lemma partialExponent_pos {d n j m : ℕ} (hd : 2≤d) : 0<partialExponent d n j m := by
  unfold partialExponent;split_ifs <;> omega
lemma partialExponent_full {d n j : ℕ} (hn : 0<n) (hj : j<n) : partialExponent d n j n=d := by
  unfold partialExponent
  by_cases hj0:j=0
  · rw [if_pos (Or.inl ⟨hn,hj0⟩)]
  · rw [if_pos (Or.inr (by omega))]

/-- Every traversal of a full actual center period crosses zero
once, split into any two complementary time intervals. -/
lemma partialExponent_product {d n j m : ℕ} (hn : 0<n) (hj : j<n) (hm : m≤n) :
    partialExponent d n j m*partialExponent d n ((j+m)%n) (n-m)=d := by
  rcases eq_or_ne m 0 with rfl|hm0
  · rw [add_zero,Nat.mod_eq_of_lt hj,Nat.sub_zero,partialExponent_full hn hj]
    simp [partialExponent,not_lt.mpr hj.le]
  rcases eq_or_ne m n with rfl|hmn
  · rw [Nat.add_mod,Nat.mod_self,add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hj,
      Nat.sub_self,partialExponent_full hn hj]
    simp [partialExponent,not_lt.mpr hj.le]
  have hmpos : 0<m := by omega
  have hmlt : m<n := by omega
  by_cases hj0:j=0
  · subst j
    rw [zero_add,Nat.mod_eq_of_lt hmlt]
    unfold partialExponent
    have h1 : (0<m∧(0:ℕ)=0)∨n<0+m := Or.inl ⟨hmpos,rfl⟩
    have h2 : ¬ ((0<n-m∧m=0)∨n<m+(n-m)) := by omega
    rw [if_pos h1,if_neg h2,mul_one]
  · rcases lt_trichotomy (j+m) n with hlt | heq | hgt
    · rw [Nat.mod_eq_of_lt hlt]
      unfold partialExponent
      have h1 : ¬ ((0<m∧j=0)∨n<j+m) := by omega
      have h2 : (0<n-m∧j+m=0)∨n<j+m+(n-m) := Or.inr (by omega)
      rw [if_neg h1,if_pos h2,one_mul]
    · rw [heq,Nat.mod_self]
      unfold partialExponent
      have h1 : ¬ ((0<m∧j=0)∨n<j+m) := by omega
      have h2 : (0<n-m∧(0:ℕ)=0)∨n<0+(n-m) := Or.inl ⟨by omega,rfl⟩
      rw [if_neg h1,if_pos h2,one_mul]
    · have hq : (j+m)%n=j+m-n := by
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      rw [hq]
      unfold partialExponent
      have h1 : (0<m∧j=0)∨n<j+m := Or.inr hgt
      have h2 : ¬ ((0<n-m∧j+m-n=0)∨n<j+m-n+(n-m)) := by omega
      rw [if_pos h1,if_neg h2,mul_one]

def ePhase (d n : ℕ) (i : ℤ) (m : ℕ) : ℕ := partialExponent d n (phaseIdx n (i-m)) m
lemma ePhase_pos {d n : ℕ} (hd : 2≤d) (i : ℤ) (m : ℕ) : 0<ePhase d n i m := partialExponent_pos hd
lemma ePhase_full {d n : ℕ} (hn : 0<n) (i : ℤ) : ePhase d n i n=d :=
  partialExponent_full hn (phaseIdx_lt hn _)
lemma ePhase_mul {d n : ℕ} (hn : 0<n) (i : ℤ) {m : ℕ} (hm : m≤n) :
    ePhase d n i m*ePhase d n (i-m) (n-m)=d := by
  have hidx : phaseIdx n i=(phaseIdx n (i-m)+m)%n := by
    have hh := phaseIdx_add_nat hn (i-m) m
    rwa [sub_add_cancel] at hh
  have hback : phaseIdx n ((i-m)-(n-m:ℕ))=phaseIdx n i := by
    rw [show (i-m)-(n-m:ℕ)=i-n by rw [Int.ofNat_sub hm];ring,phaseIdx_back hn]
  unfold ePhase
  rw [hback,hidx]
  exact partialExponent_product hn (phaseIdx_lt hn _) hm

/-- The canonical total inverse family has the exact actual partial
internal arm shift, not just a return at the full critical period. -/
theorem actual_based_family_arm_shift {d n : ℕ} (hd : 2≤d) {c : ℂ} (hc : IsCenter d c n)
    (G : MarkedPhaseFamily d n c) {P A : ℤ→ℂ→ℂ} {R : ℤ→ℕ→ℂ→ℂ}
    (hP : ∀ i,Univ (centerMarks d c)ᶜ (P i))
    (hBase : ∀ i,P i 0=G.H (phaseIdx n i) 1)
    (hAc : ∀ i,ContinuousOn (A i) H) (hAm : ∀ i u,u∈H→‖A i u‖<1)
    (hAe : ∀ i u,u∈H→P i (A i u)=G.H (phaseIdx n i) (Complex.exp (-u)))
    (hA0 : ∀ i,A i 0=0)
    (hRd : ∀ i m,DifferentiableOn ℂ (R i m) (ball 0 1))
    (hRm : ∀ i m,MapsTo (R i m) (ball 0 1) (ball 0 1))
    (hR0 : ∀ i m,R i m 0=0)
    (hRe : ∀ i m,∀ u∈ball (0:ℂ) 1,(criticalIter d c)^[m] (P (i-m) (R i m u))=P i u) :
    ∀ i m,m≤n→∀ u∈H,R i m (A i u)=A (i-m) (u/(ePhase d n i m:ℂ)) := by
  have hn := hc.periodic.1
  intro i m hm u hu
  let j := phaseIdx n (i-m)
  have hj : j<n := phaseIdx_lt hn _
  have hidx : phaseIdx n i=(j+m)%n := by
    have hh := phaseIdx_add_nat hn (i-m) m
    rwa [sub_add_cancel] at hh
  have hQ0 : P i 0=G.H ((j+m)%n) 1 := by rw [hBase,hidx]
  have hBe : ∀ y∈H,P i (A i y)=G.H ((j+m)%n) (Complex.exp (-y)) := by
    intro y hy
    rw [hAe i y hy,hidx]
  obtain ⟨T,hTd,hTm,hT0,hTe,hTa,_⟩ :=
    actual_partial_arm_inverse_shift hd hc G hj hm (hP (i-m)) (hP i) (hBase _) hQ0
      (hAc _) (hAm _) (hAe _) (hA0 _) (hAc _) (hAm _) hBe (hA0 _)
  have hEq := actual_based_inverse_unique hd c m (hP (i-m)) (hP i)
    (hRd i m) hTd (hRm i m) hTm (hR0 i m) hT0 (hRe i m) hTe
  rw [hEq (mem_ball_zero_iff.2 (hAm i u hu)),hTa u hu]
  rfl

end GeneralMultibrot.UnboundedActualBasedFamilyArms
