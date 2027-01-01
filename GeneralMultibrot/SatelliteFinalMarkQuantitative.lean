/- SPDX-License-Identifier: Apache-2.0
Physical parent correction mark: for q≤c_d/k² the final orbit mark
in the genuine normalized correction disk stays in a compact positive
phase band, uniformly in k and underlying physical period. -/
module
public import GeneralMultibrot.SatelliteNegativeMarkQuantitative

@[expose] public section
open Set Filter Topology Metric Complex Function Finset
open GeneralMultibrot.SatelliteDiskReturnFarAnalytic GeneralMultibrot.SatelliteActualParentReturn
open GeneralMultibrot.SatelliteFarReturnQuantitative GeneralMultibrot.SatelliteNegativeMarkQuantitative
open GeneralMultibrot.SatelliteNormalizedHalfPlaneModel
namespace GeneralMultibrot.SatelliteFinalMarkQuantitative
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000

lemma ratio_den_lower {t : ℝ} (ht : 0≤t) {w : ℂ} (hw : ‖w‖≤1) :
    1-t≤‖1-(t:ℂ)*w‖ := by
  have h := norm_sub_norm_le (1:ℂ) ((t:ℂ)*w)
  rw [norm_one,norm_mul,norm_real,Real.norm_of_nonneg ht] at h
  have hw' := mul_le_of_le_one_right ht hw
  linarith

lemma ratio_lipschitz {t : ℝ} (ht : 0≤t) (ht' : t<1) {u w : ℂ}
    (hu : ‖u‖≤1) (hw : ‖w‖≤1) :
    ‖ratio (t:ℂ) w-ratio (t:ℂ) u‖≤2*‖w-u‖/(1-t) := by
  let T : ℂ:=t
  have huD := ratio_den_lower ht hu
  have hwD := ratio_den_lower ht hw
  have hL : 0<1-t := by linarith
  have huN : 1-T*u≠0 := norm_pos_iff.mp (hL.trans_le huD)
  have hwN : 1-T*w≠0 := norm_pos_iff.mp (hL.trans_le hwD)
  have he : ratio T w-ratio T u= -(1-T^2)*(w-u)/((1-T*w)*(1-T*u)) := by
    unfold ratio;field_simp [huN,hwN];ring
  have hN : ‖1-T^2‖=1-t^2 := by
    rw [show 1-T^2=((1-t^2:ℝ):ℂ) by simp [T],norm_real,Real.norm_of_nonneg (by nlinarith)]
  rw [he,norm_div,norm_mul,norm_neg,hN,norm_mul]
  calc (1-t^2)*‖w-u‖/(‖1-T*w‖*‖1-T*u‖)≤(1-t^2)*‖w-u‖/((1-t)*(1-t)) := by
        gcongr
        exact mul_nonneg (by nlinarith) (norm_nonneg _)
    _=(1+t)*‖w-u‖/(1-t) := by field_simp [hL.ne'];ring
    _≤2*‖w-u‖/(1-t) := by gcongr;linarith

def baseCoord (d : ℕ) (t : ℝ) : ℝ := t*(∑ j∈range (d-1),t^j)/(∑ j∈range (d+1),t^j)

lemma baseCoord_cast {d : ℕ} (hd : 2≤d) {t : ℝ} (ht : 0≤t) (ht' : t<1) :
    ratio (t:ℂ) ((t:ℂ)^d)=(baseCoord d t:ℂ) := by
  have hG := geom_sum_mul_neg t (d-1)
  have hG' := geom_sum_mul_neg t (d+1)
  have hNum : t-t^d=t*((∑ j∈range (d-1),t^j)*(1-t)) := by
    rw [hG,mul_sub,mul_one,←pow_succ',show d-1+1=d by omega]
  have hDen : 1-t*t^d=(∑ j∈range (d+1),t^j)*(1-t) := by
    rw [hG',mul_comm t _,←pow_succ]
  have hEq : (t-t^d)/(1-t*t^d)=baseCoord d t := by
    unfold baseCoord
    rw [hNum,hDen,←mul_assoc,mul_div_mul_right _ _ (show 1-t≠0 by linarith)]
  unfold ratio
  exact_mod_cast hEq

lemma geom_real_bounds {t : ℝ} (ht : 0≤t) (ht' : t≤1) {n : ℕ} (hn : 0<n) :
    1≤(∑ j∈range n,t^j) ∧ (∑ j∈range n,t^j)≤(n:ℝ) := by
  constructor
  · have h := Finset.single_le_sum (f:=fun j:ℕ=>t^j) (fun j hj=>pow_nonneg ht _) (mem_range.mpr hn)
    simpa using h
  · calc (∑ j∈range n,t^j)≤∑ _j∈range n,(1:ℝ) := sum_le_sum fun _ _=>pow_le_one₀ ht ht'
      _=(n:ℝ):=by simp

lemma baseCoord_bounds {d : ℕ} (hd : 2≤d) {t : ℝ} (ht : 1/2≤t) (ht' : t<1) :
    1/(2*((d:ℝ)+1))≤baseCoord d t ∧ baseCoord d t≤1-1/((d:ℝ)+1) := by
  let N := ∑ j∈range (d-1),t^j
  let L := ∑ j∈range (d+1),t^j
  have h0 : 0≤t := by linarith
  have hN := geom_real_bounds h0 ht'.le (show 0<d-1 by omega)
  have hL := geom_real_bounds h0 ht'.le (show 0<d+1 by omega)
  change 1≤N ∧ _ at hN
  change 1≤L ∧ L≤((d+1:ℕ):ℝ) at hL
  push_cast at hL
  have hL0 : 0<L := by linarith [hL.1]
  have hD : 0<(d:ℝ)+1 := by positivity
  have hEq : L=t*N+1+t^d := by
    -- direct expansion from range d = {0} plus shifted range d−1
    have hFirst : (∑ j∈range d,t^j)=1+t*N := by
      have h := Finset.sum_range_succ' (fun j:ℕ=>t^j) (d-1)
      rw [Nat.sub_add_cancel (show 1≤d by omega),pow_zero] at h
      rw [h,add_comm]
      dsimp [N]
      rw [mul_sum]
      congr 1
      apply sum_congr rfl;intro j hj;rw [pow_succ']
    dsimp [L]
    rw [Finset.sum_range_succ,hFirst]
    ring
  change 1/(2*((d:ℝ)+1))≤t*N/L ∧ t*N/L≤1-1/((d:ℝ)+1)
  constructor
  · apply (le_div_iff₀ hL0).2
    have h : L/(2*((d:ℝ)+1))≤1/2 := by
      apply (div_le_iff₀ (by positivity : 0<2*((d:ℝ)+1))).2
      linarith [hL.2]
    have h' : t≤t*N := le_mul_of_one_le_right h0 hN.1
    rw [div_mul_eq_mul_div,mul_comm 1 L,mul_one]
    linarith
  · have h : 1/((d:ℝ)+1)≤(1+t^d)/L := by
      apply (le_div_iff₀ hL0).2
      have h' : L/((d:ℝ)+1)≤1 := (div_le_one hD).2 hL.2
      rw [div_mul_eq_mul_div,mul_comm 1 L,mul_one]
      linarith [pow_nonneg h0 d]
    have he : t*N/L=1-(1+t^d)/L := by apply (div_eq_iff hL0.ne').2;field_simp [hL0.ne'];linarith
    rw [he]
    linarith

/-- Explicit negative-side endpoint geometry uniform in every satellite
rotation order k. The constants depend only on d. -/
theorem actual_negative_mark_geometry {d k : ℕ} (hd : 2≤d) (hk : 2≤k)
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k) {q : ℝ} (hq : 0<q)
    (hs : q*(d:ℝ)^3*(k:ℝ)^2≤1/10000) :
    (∀ j:ℕ,0<j→j<k→‖coord q (marks d ξ q j)-1‖≤2*(k:ℝ)*q) ∧
    ‖coord q ξ⁻¹-1‖≤2*(k:ℝ)*q ∧
    1/(4*((d:ℝ)+1))≤(coord q (marks d ξ q k)).re ∧
    ‖coord q (marks d ξ q k)‖≤1-1/(2*((d:ℝ)+1)) ∧
    2*(k:ℝ)*q≤1/100 := by
  let D : ℝ:=d
  let K : ℝ:=k
  let t := radius q
  let u : ℂ:=(t:ℂ)^d
  let w := marks d ξ q k
  have hD : 2≤D := by dsimp [D];exact_mod_cast hd
  have hK : 2≤K := by dsimp [K];exact_mod_cast hk
  have hD1 : 1≤D := by linarith
  have hK1 : 1≤K := by linarith
  have hD3 : 1≤D^3 := one_le_pow₀ hD1
  have hK2 : K≤K^2 := by nlinarith [mul_nonneg (show 0≤K by linarith) (show 0≤K-1 by linarith)]
  have hqK : q*K≤1/10000 := by
    have he : K≤D^3*K^2 := hK2.trans (le_mul_of_one_le_left (by positivity) hD3)
    have he' := mul_le_mul_of_nonneg_left he hq.le
    change q*D^3*K^2≤1/10000 at hs
    nlinarith only [hs,he']
  have hqsmall : q≤1/10000 := (le_mul_of_one_le_right hq.le hK1).trans hqK
  have hq' : q<1 := by linarith
  have ht := radius_in q hq hq'
  have htHalf : 1/2≤t := by have h:=radius_deficit_le hq;change 1-t≤2*q at h;linarith
  obtain ⟨_,hprev,hInv,hErr⟩ := orbit_marks_control hd hk hξ hq hs
  have hξ1 : ‖ξ‖=1 := hξ.norm'_eq_one (by omega)
  have hW : ‖w‖≤1 := (mem_ball_zero_iff.mp ((diskPhase_maps (by omega) hξ1 ht.1.le ht.2).iterate k
    (show (t:ℂ)∈ball (0:ℂ) 1 by rw [mem_ball_zero_iff,norm_real,Real.norm_of_nonneg ht.1.le];exact ht.2))).le
  have hU : ‖u‖≤1 := by dsimp [u];rw [norm_pow,norm_real,Real.norm_of_nonneg ht.1.le];exact pow_le_one₀ ht.1.le ht.2.le
  have hu : ‖ratio (t:ℂ) w-ratio (t:ℂ) u‖≤1/(4*(D+1)) := by
    have hdef := radius_deficit_ge hq hq'.le
    have h := ratio_lipschitz ht.1.le ht.2 hU hW
    refine h.trans ?_
    have hqT : q≤1-t := hdef
    calc
      2*‖w-u‖/(1-t)≤2*(q/(100*D))/q := by gcongr
      _=1/(50*D) := by field_simp <;> norm_num
      _≤1/(4*(D+1)) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have hBase := baseCoord_bounds hd htHalf ht.2
  have he : ratio (t:ℂ) u=(baseCoord d t:ℂ) := baseCoord_cast hd ht.1.le ht.2
  rw [he] at hu
  have hN := norm_add_le (ratio (t:ℂ) w-(baseCoord d t:ℂ)) (baseCoord d t:ℂ)
  rw [sub_add_cancel,norm_real,Real.norm_of_nonneg ((by positivity : 0≤1/(2*((d:ℝ)+1))).trans hBase.1)] at hN
  have hRe := Complex.abs_re_le_norm (ratio (t:ℂ) w-(baseCoord d t:ℂ))
  rw [sub_re,ofReal_re] at hRe
  have hRe' := (neg_le_abs _).trans (hRe.trans hu)
  refine ⟨hprev,hInv,?_,?_,by change 2*K*q≤1/100;nlinarith only [hqK]⟩
  · change 1/(4*(D+1))≤(ratio (t:ℂ) w).re
    have h := hBase.1
    change 1/(2*(D+1))≤_ at h
    have heq : 1/(2*(D+1))=2*(1/(4*(D+1))) := by field_simp [show D+1≠0 by linarith] <;> norm_num
    rw [heq] at h
    linarith
  · change ‖ratio (t:ℂ) w‖≤1-1/(2*(D+1))
    have h := hBase.2
    change _≤1-1/(D+1) at h
    have heq₁ : 1/(D+1)=4*(1/(4*(D+1))) := by field_simp [show D+1≠0 by linarith] <;> norm_num
    have heq₂ : 1/(2*(D+1))=2*(1/(4*(D+1))) := by field_simp [show D+1≠0 by linarith] <;> norm_num
    rw [heq₁] at h
    rw [heq₂]
    linarith [show 0≤1/(4*(D+1)) by positivity]

end
end GeneralMultibrot.SatelliteFinalMarkQuantitative
