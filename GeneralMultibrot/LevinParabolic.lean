/-
Exact parameter transversality at an actual multiplier-one cycle in arbitrary
unicritical degree, using the independent simple-pole strict flux obstruction.
-/
module

public import GeneralMultibrot.LevinMixedStrict
public import GeneralMultibrot.LevinTwoCycles

@[expose] public section

open Set Filter Topology Metric Function Complex MeasureTheory
open scoped BigOperators

namespace GeneralMultibrot.LevinMixed
open GeneralMultibrot.Levin GeneralMultibrot.LevinMixedFlux

/-- Residues for the parabolic simple-pole differential, normalized at phase zero. -/
noncomputable def parCoeff (d : ℕ) (c z : ℂ) : ℕ→ℂ
  | 0 => 1
  | i+1 => parCoeff d c z i / factor d (orbitPoint d c z i)

@[simp] theorem parCoeff_zero (d : ℕ) (c z : ℂ) : parCoeff d c z 0=1 := rfl

theorem parCoeff_succ (d : ℕ) (c z : ℂ) (i : ℕ) :
    parCoeff d c z (i+1)=parCoeff d c z i/factor d (orbitPoint d c z i) := rfl

theorem parCoeff_eq_inv_multiplier (d : ℕ) (c z : ℂ) (n : ℕ) :
    parCoeff d c z n=(cycleMultiplier d c z n)⁻¹ := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [parCoeff_succ,ih,cycleMultiplier_succ]
    change (cycleMultiplier d c z i)⁻¹/factor d (orbitPoint d c z i)=
      (factor d (orbitPoint d c z i)*cycleMultiplier d c z i)⁻¹
    rw [mul_inv_rev,div_eq_mul_inv]

theorem parCoeff_periodic {d p : ℕ} {c z : ℂ} (hm : cycleMultiplier d c z p=1) :
    parCoeff d c z p=parCoeff d c z 0 := by
  rw [parCoeff_eq_inv_multiplier,hm,parCoeff_zero,inv_one]

theorem parCoeff_residue_eq_parameterSlope {d p : ℕ} (hd : 2≤d) {c z : ℂ}
    (hm : cycleMultiplier d c z p=1) :
    (∑ i∈Finset.range p,parCoeff d c z i)=parameterSlope d c z p := by
  let a := parCoeff d c z
  have hb (i : ℕ) (hi : i<p) : orbitPoint d c z i≠0 := fun he=>one_ne_zero (hm.symm.trans
    ((cycleMultiplier_eq_zero_iff hd c z p).2 ⟨i,hi,he⟩))
  have hsum (n : ℕ) (hn : n≤p) :
      a n*parameterSlope d c z n=∑ i∈Finset.range n,a (i+1) := by
    induction n with
    | zero => simp
    | succ i ih =>
      have hrec : a (i+1)*factor d (orbitPoint d c z i)=a i :=
        div_mul_cancel₀ _ (factor_ne_zero hd (hb i (by omega)))
      rw [parameterSlope_succ,Finset.sum_range_succ,← ih (by omega)]
      change a (i+1)*(factor d (orbitPoint d c z i)*parameterSlope d c z i+1)=_
      rw [mul_add,← mul_assoc,hrec,mul_one]
  have h := hsum p le_rfl
  rw [sum_range_shift_eq p a (parCoeff_periodic hm)] at h
  rw [show a p=1 by rw [show a p=a 0 from parCoeff_periodic hm];rfl,one_mul] at h
  exact h.symm

/-- Exact residue first moment, before assuming the residue vanishes. -/
theorem parCoeff_first_moment {d p : ℕ} (hd : 2≤d) {c z : ℂ}
    (hp : PeriodicPointOfPeriod d c z p) (hm : cycleMultiplier d c z p=1) :
    ((d:ℂ)-1)*(∑ i∈Finset.range p,orbitPoint d c z i*parCoeff d c z i)=
      (d:ℂ)*c*(∑ i∈Finset.range p,parCoeff d c z i) := by
  let b := orbitPoint d c z
  let a := parCoeff d c z
  have hb (i : ℕ) (hi : i<p) : b i≠0 := fun he=>one_ne_zero (hm.symm.trans
    ((cycleMultiplier_eq_zero_iff hd c z p).2 ⟨i,hi,he⟩))
  have ha : a p=a 0 := parCoeff_periodic hm
  have hbs : b p=b 0 := hp.2.trans (orbitPoint_zero _ _ _).symm
  have hperProd : b p*a p=b 0*a 0 := by rw [ha,hbs]
  have hpoint (i : ℕ) (hi : i<p) :
      (d:ℂ)*(b (i+1)*a (i+1))=b i*a i+(d:ℂ)*c*a (i+1) := by
    have hrec : a (i+1)*factor d (b i)=a i :=
      div_mul_cancel₀ _ (factor_ne_zero hd (hb i hi))
    have hbpow : b i*b i^(d-1)=b i^d := by
      rw [mul_comm,← pow_succ,Nat.sub_add_cancel (by omega : 1≤d)]
    have hs : b (i+1)=b i^d+c := orbitPoint_succ _ _ _ _
    rw [hs,← hbpow]
    calc
      _ = b i*(a (i+1)*factor d (b i))+(d:ℂ)*c*a (i+1) := by unfold factor; ring
      _ = _ := by rw [hrec]
  have hsum := Finset.sum_congr rfl (fun i hi => hpoint i (Finset.mem_range.1 hi))
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum] at hsum
  rw [sum_range_shift_eq p (fun i=>b i*a i) hperProd,sum_range_shift_eq p a ha] at hsum
  change ((d:ℂ)-1)*(∑ i∈Finset.range p,b i*a i)=
    (d:ℂ)*c*(∑ i∈Finset.range p,a i)
  linear_combination hsum

/-- Actual parabolic rational quadratic differential, with simple poles only. -/
noncomputable def parQ (d p : ℕ) (c z w : ℂ) : ℂ :=
  ∑ i∈Finset.range p, parCoeff d c z i*(1/(w-orbitPoint d c z i))

theorem push_parQ {d p : ℕ} (hd : 2≤d) {c z w : ℂ}
    (hp : PeriodicPointOfPeriod d c z p) (hm : cycleMultiplier d c z p=1)
    (hwc : w≠c) (hwb : ∀ i<p,w≠orbitPoint d c z i) :
    push d c (parQ d p c z) w=parQ d p c z w-
      (∑ i∈Finset.range p,parCoeff d c z i)*(1/(w-c)) := by
  let b := orbitPoint d c z
  let a := parCoeff d c z
  let T (i : ℕ) (u : ℂ) := a i*(1/(u-b i))
  have hb0 (i : ℕ) (hi : i<p) : b i≠0 := fun he=>one_ne_zero (hm.symm.trans
    ((cycleMultiplier_eq_zero_iff hd c z p).2 ⟨i,hi,he⟩))
  have hap : a p=a 0 := parCoeff_periodic hm
  have hbp : b p=b 0 := hp.2.trans (orbitPoint_zero _ _ _).symm
  have hTp : T p w=T 0 w := by simp [T,hap,hbp]
  have hloc (i : ℕ) (hi : i<p) :
      push d c (T i) w=T (i+1) w-a (i+1)*(1/(w-c)) := by
    have hn : w≠b (i+1) := by
      by_cases he : i+1=p
      · rw [he,hbp]
        exact hwb 0 hp.1
      · exact hwb (i+1) (by omega)
    have hden : (b i)^d≠w-c := by
      intro he
      apply hn
      show w=orbitPoint d c z (i+1)
      rw [orbitPoint_succ,show orbitPoint d c z i^d=w-c from he,sub_add_cancel]
    have hstep : criticalIter d c (b i)=b (i+1) := (orbitPoint_succ _ _ _ _).symm
    rw [show T i=(fun u=>a i*(1/(u-b i))) from rfl,
      push_const_mul,push_simple_pole hd hwc hden (hb0 i hi),hstep]
    dsimp only [T]
    rw [show a (i+1)=a i/factor d (b i) from rfl]
    ring
  change push d c (fun u=>∑ i∈Finset.range p,T i u) w=
    (∑ i∈Finset.range p,T i w)-(∑ i∈Finset.range p,a i)*(1/(w-c))
  rw [push_sum_range]
  calc
    _ = ∑ i∈Finset.range p,(T (i+1) w-a (i+1)*(1/(w-c))) :=
      Finset.sum_congr rfl (fun i hi=>hloc i (Finset.mem_range.1 hi))
    _ = _ := by
      rw [Finset.sum_sub_distrib,← Finset.sum_mul,sum_range_shift_eq p (fun i=>T i w) hTp,
        sum_range_shift_eq p a hap]

/-- Every actual exact multiplier-one cycle unfolds transversely with the parameter. -/
theorem parabolic_residue_ne_zero {d p : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) (hm : cycleMultiplier d c z p=1) :
    (∑ i∈Finset.range p,parCoeff d c z i)≠0 := by
  classical
  intro hR
  have hd1 : (d:ℂ)-1≠0 := by
    rw [← show ((d-1:ℕ):ℂ)=(d:ℂ)-1 by exact_mod_cast (Nat.cast_sub (by omega : 1≤d))]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hmoment := parCoeff_first_moment hd hz.periodic hm
  rw [hR,mul_zero] at hmoment
  have hmoment' := (mul_eq_zero.1 hmoment).resolve_left hd1
  let D : MixedFluxData (Fin p) :=
    { b := fun i=>orbitPoint d c z i
      γ := fun i=>parCoeff d c z i
      β := fun _=>0
      b_inj := orbitPoint_fin_injective hz
      res := by simpa only [Fin.sum_univ_eq_sum_range] using hR
      moment := by
        simp only [zero_add]
        rw [Fin.sum_univ_eq_sum_range (fun i : ℕ=>parCoeff d c z i*orbitPoint d c z i)]
        rw [← hmoment']
        exact Finset.sum_congr rfl (fun i _=>mul_comm _ _) }
  have hQeq : D.Q=parQ d p c z := by
    funext w
    change (∑ i : Fin p,(0/(w-orbitPoint d c z i)^2+
      parCoeff d c z i/(w-orbitPoint d c z i)))=_
    simp only [zero_div,zero_add]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ=>parCoeff d c z i/(w-orbitPoint d c z i)),parQ]
    exact Finset.sum_congr rfl (fun i _=>by ring)
  have hb0 (i : Fin p) : D.b i≠0 := fun he=>one_ne_zero (hm.symm.trans
    ((cycleMultiplier_eq_zero_iff hd c z p).2 ⟨i,i.isLt,he⟩))
  have hinv (w : ℂ) (hwc : w≠c) (hwb : w∉range D.b) : push d c D.Q w=D.Q w := by
    rw [hQeq,push_parQ hd hz.periodic hm hwc (fun i hi he=>hwb ⟨⟨i,hi⟩,he.symm⟩),hR,zero_mul,sub_zero]
  have hstrict := mixed_log_derivative_sum_strict_pos D hd (cycleNext_injective hz)
    (cycleNext_step hz) hb0 ⟨0,hz.1⟩ (Or.inr (show parCoeff d c z 0≠0 by simp)) hinv
  simp [D] at hstrict

theorem parabolic_parameterSlope_ne_zero {d p : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) (hm : cycleMultiplier d c z p=1) :
    parameterSlope d c z p≠0 := by
  rw [← parCoeff_residue_eq_parameterSlope hd hm]
  exact parabolic_residue_ne_zero hd hz hm

end GeneralMultibrot.LevinMixed
