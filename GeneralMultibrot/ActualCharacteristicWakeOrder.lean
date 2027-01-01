/-
Exact integer-angle arithmetic in the characteristic wake argument.
The shorter predecessor gap alternative contradicts global minimality.
No estimate of critical potential or MLC enters this step.
-/
module
public import GeneralMultibrot.ActualCharacteristicSectorCore

@[expose] public section
open Set Complex Function
open scoped Real
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualShortestPortraitSector

namespace GeneralMultibrot.ActualCharacteristicWakeOrder
set_option maxHeartbeats 500000

/-- A phase avoiding all inverse critical directions has a strict
adjacent inverse-critical interval of width 1/d. -/
theorem locate_inverse_critical_interval {d : ℕ} (hd : 2≤d) {τ α : ℝ}
    (h : phaseAngle ((d:ℝ)*α)≠phaseAngle τ) :
    ∃ j : ℤ,(τ+j)/d<α ∧ α<(τ+j+1)/d := by
  let j := ⌊(d:ℝ)*α-τ⌋
  have hdR : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have h0 := Int.floor_le ((d:ℝ)*α-τ)
  have h1 := Int.lt_floor_add_one ((d:ℝ)*α-τ)
  have h0' : (j:ℝ)<(d:ℝ)*α-τ := by
    apply lt_of_le_of_ne h0
    intro he
    apply h
    exact phaseAngle_eq_iff.2 ⟨j,by linarith⟩
  refine ⟨j,(div_lt_iff₀ hdR).2 (by linarith),(lt_div_iff₀ hdR).2 (by linarith)⟩

/-- If the two predecessor phases fit in the same adjacent critical
interval, the shortest-gap inequality forces the parameter angle to
lie strictly between the characteristic phases A and B (modulo one). -/
theorem shortest_gap_forces_parameter_angle {d : ℕ} (hd : 2≤d)
    {A B α β τ : ℝ} (hAB : A<B) (hB1 : B<A+1)
    (hA : phaseAngle ((d:ℝ)*α)=phaseAngle A)
    (hB : phaseAngle ((d:ℝ)*β)=phaseAngle B)
    {j : ℤ} (hα : α∈Ioo ((τ+j)/d) ((τ+j+1)/d))
    (hβ : β∈Ioo ((τ+j)/d) ((τ+j+1)/d))
    (hMin : α<β→B-A≤β-α) :
    ∃ k : ℤ,τ+k∈Ioo A B := by
  have hdR : 1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
  have hd0 : (0:ℝ)<d := zero_lt_one.trans hdR
  obtain ⟨k,hk⟩ := phaseAngle_eq_iff.1 hA
  obtain ⟨l,hl⟩ := phaseAngle_eq_iff.1 hB
  have hα0 := (div_lt_iff₀ hd0).1 hα.1
  have hα1 := (lt_div_iff₀ hd0).1 hα.2
  have hβ0 := (div_lt_iff₀ hd0).1 hβ.1
  have hβ1 := (lt_div_iff₀ hd0).1 hβ.2
  have hdiff : (d:ℝ)*(β-α)=B-A+(l-k:ℤ) := by push_cast;linear_combination hl-hk
  have hne : α≠β := by
    intro he
    rw [he,hB] at hA
    obtain ⟨z,hz⟩ := phaseAngle_eq_iff.1 hA
    have hz0 : (0:ℝ)<z := by linarith
    have hz1 : (z:ℝ)<1 := by linarith
    have hz0' : 0<z := by exact_mod_cast hz0
    have hz1' : z<1 := by exact_mod_cast hz1
    omega
  have hord : β<α := by
    by_contra! hlt
    have hab : α<β := lt_of_le_of_ne hlt hne
    have hdif0 : 0<(d:ℝ)*(β-α) := mul_pos hd0 (sub_pos.2 hab)
    have hdif1 : (d:ℝ)*(β-α)<1 := by linarith [hα0,hβ1]
    have hIntLow : (-1:ℝ)<(l-k:ℤ) := by linarith
    have hIntHigh : ((l-k:ℤ):ℝ)<1 := by linarith
    have hLow : -1<l-k := by exact_mod_cast hIntLow
    have hHigh : l-k<1 := by exact_mod_cast hIntHigh
    have he : l-k=0 := by omega
    rw [he,Int.cast_zero,add_zero] at hdiff
    have hM := hMin hab
    have hgt : β-α<(d:ℝ)*(β-α) := lt_mul_of_one_lt_left (sub_pos.2 hab) hdR
    linarith
  have hdif0 : (d:ℝ)*(β-α)<0 := mul_neg_of_pos_of_neg hd0 (sub_neg.2 hord)
  have hdif1 : -1<(d:ℝ)*(β-α) := by linarith [hβ0,hα1]
  have hIntLow : (-2:ℝ)<(l-k:ℤ) := by linarith
  have hIntHigh : ((l-k:ℤ):ℝ)<0 := by linarith
  have hLow : -2<l-k := by exact_mod_cast hIntLow
  have hHigh : l-k<0 := by exact_mod_cast hIntHigh
  have he : l-k= -1 := by omega
  have he' : (k:ℝ)=(l:ℝ)+1 := by exact_mod_cast (show k=l+1 by omega)
  refine ⟨j-l,?_⟩
  constructor <;> push_cast <;> linarith [hk,hl,he',hα1,hβ0]

end GeneralMultibrot.ActualCharacteristicWakeOrder
