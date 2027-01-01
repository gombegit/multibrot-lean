/-
The actual shortest angular orbit-portrait gap is strictly below 1/d.
The equality case is excluded by actual noncritical ray lifting;
larger gaps would alternate with a distinct d-th rotational preimage
portrait. In particular a characteristic pair cannot have ray period 1.
-/
module
public import GeneralMultibrot.ActualCharacteristicSector

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualOrbitPortraitUnlink

namespace GeneralMultibrot.ActualCharacteristicGapWidth
set_option maxHeartbeats 1000000

theorem phaseAngle_ne_of_strict_turn {a b : ℝ} (hab : a<b) (hb1 : b<a+1) :
    phaseAngle a≠phaseAngle b := by
  intro h
  obtain ⟨j,hj⟩ := phaseAngle_eq_iff.1 h
  have h0 : (-1:ℝ)<j := by linarith
  have h1 : (j:ℝ)<0 := by linarith
  have h0' : -1<j := by exact_mod_cast h0
  have h1' : j<0 := by exact_mod_cast h1
  omega

/-- Every shortest actual gap at a noncritical common landing is <1/d. -/
theorem shortest_actual_gap_lt_inv_degree {d : ℕ} (hd : 2≤d) {c y : ℂ}
    (hc : c∈multibrotSet d) (hy : y≠0) {A B : ℝ}
    (hAB : A<B) (hB1 : B<A+1)
    (hA : A∈landingAngles d hd c y) (hB : B∈landingAngles d hd c y)
    (hMin : ∀ α β,α∈landingAngles d hd c y→β∈landingAngles d hd c y→
      α<β→β<α+1→B-A≤β-α) :
    B-A<1/(d:ℝ) := by
  have hdR : 1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
  have hd0 : 0<(d:ℝ) := zero_lt_one.trans hdR
  have hRev : A+1∈landingAngles d hd c y := by
    simpa only [Int.cast_one] using landingAngles_add_int hA 1
  have hM := hMin B (A+1) hB hRev hB1 (by linarith)
  have hHalf : B-A≤1/2 := by linarith
  have hne := phaseAngle_ne_of_strict_turn hAB hB1
  have hstep : cycleMultiplier d c y 1≠0 := by
    intro he
    obtain ⟨j,hj,hz⟩ := (cycleMultiplier_eq_zero_iff hd c y 1).1 he
    have hj0 : j=0 := by omega
    subst j
    exact hy (by simpa using hz)
  have hδne : B-A≠1/(d:ℝ) := by
    intro he
    have he' : (d:ℝ)*B=(d:ℝ)*A+1 := by
      have h := (eq_div_iff hd0.ne').1 he
      nlinarith
    have hP : (phaseAngle A)^d=(phaseAngle B)^d := by
      rw [← phaseAngle_pow,← phaseAngle_pow,he']
      simpa only [Int.cast_one] using (phaseAngle_add_int ((d:ℝ)*A) 1).symm
    apply hne
    exact landing_power_injective hd (globalChart d hd) hc hstep
      (norm_phaseAngle A) (norm_phaseAngle B) hA hB (by simpa only [pow_one] using hP)
  by_contra! h
  have hWide : 1/(d:ℝ)<B-A := lt_of_le_of_ne h (Ne.symm hδne)
  by_cases hd2 : d=2
  · subst d
    norm_num at hWide
    linarith
  have hd3 : (2:ℝ)<d := by exact_mod_cast (show 2<d by omega)
  have hInvHalf : 1/(d:ℝ)<1/2 := (div_lt_iff₀ hd0).2 (by linarith)
  let y' := phaseAngle (1/(d:ℝ))*y
  have hInv : 0<1/(d:ℝ) := div_pos one_pos hd0
  have hInv1 : 1/(d:ℝ)<1 := (div_lt_one hd0).2 hdR
  have hy' : y≠y' := by
    intro he
    have hh : (1:ℂ)*y=phaseAngle (1/(d:ℝ))*y := by simpa only [one_mul] using he
    have h := mul_right_cancel₀ hy hh
    have hp0 : phaseAngle 0=1 := by simp [phaseAngle]
    rw [← hp0] at h
    exact phaseAngle_ne_of_strict_turn hInv (by simpa using hInv1) h
  have hA' : A+1/(d:ℝ)∈landingAngles d hd c y' := by
    simpa only [Int.cast_one] using landingAngles_rotate hd hc hA 1
  have hB' : B+1/(d:ℝ)∈landingAngles d hd c y' := by
    simpa only [Int.cast_one] using landingAngles_rotate hd hc hB 1
  exact actual_unlink_real hd hc hy' hAB hB1 hA hB hA' hB'
    ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩

theorem shortest_actual_gap_ray_period_gt_one {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {A B : ℝ} (hAB : A<B) (hGap : B-A<1/(d:ℝ))
    (hA : (phaseAngle A)^(d^n)=phaseAngle A)
    (hB : (phaseAngle B)^(d^n)=phaseAngle B) : 1<n := by
  by_contra! hn1
  have he : n=1 := by omega
  subst n
  rw [pow_one,← phaseAngle_pow] at hA hB
  obtain ⟨j,hj⟩ := phaseAngle_eq_iff.1 hA
  obtain ⟨k,hk⟩ := phaseAngle_eq_iff.1 hB
  have hInt : ((d:ℝ)-1)*(B-A)=(k-j:ℤ) := by push_cast;linear_combination hk-hj
  have hdR : 1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
  have hd0 := zero_lt_one.trans hdR
  have hP : 0<((d:ℝ)-1)*(B-A) := mul_pos (sub_pos.2 hdR) (sub_pos.2 hAB)
  have hQ : (d:ℝ)*(B-A)<1 := by
    have h := (lt_div_iff₀ hd0).1 hGap
    simpa only [mul_comm] using h
  have h0 : 0<((k-j:ℤ):ℝ) := hInt ▸ hP
  have h1 : ((k-j:ℤ):ℝ)<1 := by rw [← hInt];nlinarith
  have h0' : 0<k-j := by exact_mod_cast h0
  have h1' : k-j<1 := by exact_mod_cast h1
  omega

end GeneralMultibrot.ActualCharacteristicGapWidth
