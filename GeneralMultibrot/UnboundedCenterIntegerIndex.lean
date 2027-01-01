/- Degree-neutral finite integer index convention used by both
actual log-cycle labels and actual center phase data. -/
module
public import GeneralMultibrot.ActualArcOrderCore
@[expose] public section
open Set Function
namespace GeneralMultibrot.UnboundedCenterIntegerIndex
set_option maxHeartbeats 500000
def idx (n : ℕ) (i : ℤ) : ℕ := (i%(n:ℤ)).toNat
lemma idx_cast {n : ℕ} (hn : 0<n) (i : ℤ) : (idx n i:ℤ)=i%n :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hn.ne'))
lemma idx_lt {n : ℕ} (hn : 0<n) (i : ℤ) : idx n i<n := by
  have hh := idx_cast hn i
  have hlt := Int.emod_lt_of_pos i (show (0:ℤ)<n by exact_mod_cast hn)
  omega
lemma idx_add_nat {n : ℕ} (hn : 0<n) (i : ℤ) (a : ℕ) :
    idx n (i+a)=(idx n i+a)%n := by
  have hmod : Int.ModEq (n:ℤ) i (idx n i:ℤ) := by
    change i%n=(idx n i:ℤ)%n
    rw [idx_cast hn,Int.emod_emod]
  have h : Int.ModEq (n:ℤ) (i+a) ((idx n i:ℤ)+a) := hmod.add_right _
  change (i+a)%n=((idx n i:ℤ)+a)%n at h
  rw [←idx_cast hn (i+a)] at h
  exact_mod_cast h
lemma idx_period {n : ℕ} (hn : 0<n) (i : ℤ) : idx n (i+n)=idx n i := by
  rw [idx_add_nat hn,Nat.add_mod,Nat.mod_self,add_zero,Nat.mod_mod,Nat.mod_eq_of_lt (idx_lt hn i)]
lemma idx_ne {n : ℕ} (hn : 0<n) {i j : ℤ} (hne : ¬ (n:ℤ)∣j-i) :
    idx n j≠idx n i := by
  intro h
  have hh := congrArg (fun q : ℕ=>(q:ℤ)) h
  rw [idx_cast hn,idx_cast hn] at hh
  exact hne (Int.modEq_iff_dvd.1 (show i≡j [ZMOD n] from hh.symm))

end GeneralMultibrot.UnboundedCenterIntegerIndex
