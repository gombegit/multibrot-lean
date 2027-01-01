module

public import GeneralMultibrot.FinitePostcriticalDynamics

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FinitePostcriticalDynamics

namespace GeneralMultibrot.FinitePostcriticalDynamics

set_option maxHeartbeats 1000000

/-- The true postcritical set of an actual critical value eventually
reaching a repelling cycle is finite, forward invariant, and every
one of its points eventually reaches that same repelling periodic
point. Hence the filled Julia set of every Misiurewicz parameter
has empty interior. -/
theorem misiurewicz_filled_interior_empty {d m n : ℕ} (hd : 2 ≤ d) (hn : 0 < n)
    {c w : ℂ} (hw : orbitPoint d c c m=w)
    (hfix : orbitPoint d c w n=w) (hrep : 1 < ‖cycleMultiplier d c w n‖) :
    interior (filledJuliaSet d c)=∅ := by
  let B : Set ℂ := range (fun k : ℕ=>orbitPoint d c c k)
  have hperiod : ∀ k : ℕ,orbitPoint d c w (n*k)=w := by
    intro k
    unfold orbitPoint
    rw [iterate_mul]
    exact Function.iterate_fixed hfix k
  have hres : ∀ j : ℕ,m ≤ j → orbitPoint d c c j=orbitPoint d c c (m+(j-m)%n) := by
    intro j hj
    have he : j=(j-m)%n+n*((j-m)/n)+m := by
      have h := Nat.mod_add_div (j-m) n
      omega
    calc
      orbitPoint d c c j=orbitPoint d c c ((j-m)%n+n*((j-m)/n)+m) := congrArg (orbitPoint d c c) he
      _=orbitPoint d c w ((j-m)%n) := by rw [orbitPoint_add,orbitPoint_add,hw,hperiod]
      _=orbitPoint d c c (m+(j-m)%n) := by rw [Nat.add_comm,orbitPoint_add,hw]
  have hB : B.Finite := by
    apply ((Finset.range (m+n)).finite_toSet.image (fun k=>orbitPoint d c c k)).subset
    rintro _ ⟨j,rfl⟩
    by_cases hj : j < m
    · exact ⟨j,Finset.mem_range.2 (by omega),rfl⟩
    · have hj' : m ≤ j := le_of_not_gt hj
      refine ⟨m+(j-m)%n,Finset.mem_range.2 ?_,(hres j hj').symm⟩
      have h := Nat.mod_lt (j-m) hn
      omega
  have hpost : ∀ i,1 ≤ i → criticalOrbit d c i ∈ B := by
    intro i hi
    refine ⟨i-1,?_⟩
    change orbitPoint d c c (i-1)=orbitPoint d c 0 i
    calc
      orbitPoint d c c (i-1)=orbitPoint d c 0 ((i-1)+1) := by
        rw [orbitPoint_add,orbitPoint_succ,orbitPoint_zero,zero_pow (by omega : d≠0),zero_add]
      _=orbitPoint d c 0 i := by rw [Nat.sub_add_cancel hi]
  have hforward : ∀ b ∈ B,∀ i,orbitPoint d c b i ∈ B := by
    rintro b ⟨j,rfl⟩ i
    exact ⟨i+j,orbitPoint_add d c c i j⟩
  have hBrep : ∀ b ∈ B,∃ m' p : ℕ,0 < p ∧
      orbitPoint d c (orbitPoint d c b m') p=orbitPoint d c b m' ∧
      1 < ‖cycleMultiplier d c (orbitPoint d c b m') p‖ := by
    rintro b ⟨j,rfl⟩
    let t := n*(j+1)+m-j
    have hjle : j ≤ n*(j+1)+m := by
      have h := Nat.le_mul_of_pos_left (j+1) hn
      omega
    have htw : orbitPoint d c (orbitPoint d c c j) t=w := by
      rw [← orbitPoint_add]
      have ht : t+j=n*(j+1)+m := Nat.sub_add_cancel hjle
      rw [ht,orbitPoint_add,hw,hperiod]
    exact ⟨t,n,hn,by rw [htw]; exact hfix,by rw [htw]; exact hrep⟩
  exact no_interior_finite_repelling_postcritical hd hB hpost hforward hBrep

end GeneralMultibrot.FinitePostcriticalDynamics
