/- SPDX-License-Identifier: Apache-2.0
All-degree actual counterpart of Kurik/Jaswal Lemma 10.4(a), negative
side: the complete k critical-orbit marks in the actual normalized
disk return, with a uniform q ≤ c_d / k².  Root primitive order k is
independent of the physical parent period. -/
module
public import GeneralMultibrot.SatelliteFarReturnQuantitative
public import GeneralMultibrot.SatelliteBoundaryReturn

@[expose] public section
open Set Filter Topology Metric Complex Function Finset
open scoped Classical
open GeneralMultibrot.SatelliteDiskReturnFarAnalytic GeneralMultibrot.SatelliteActualParentReturn
open GeneralMultibrot.SatelliteComplexDiskNormalization GeneralMultibrot.SatelliteNormalizedHalfPlaneModel
open GeneralMultibrot.SatelliteFarReturnQuantitative GeneralMultibrot.SatelliteBoundaryReturn
namespace GeneralMultibrot.SatelliteNegativeMarkQuantitative
noncomputable section
set_option maxHeartbeats 2200000

def radius (q : ℝ) : ℝ := (1-q)/(1+q)

def marks (d : ℕ) (ξ : ℂ) (q : ℝ) (j : ℕ) : ℂ :=
  (diskPhase d ξ (radius q))^[j] (radius q:ℂ)

def coord (q : ℝ) (w : ℂ) : ℂ := ratio (radius q:ℂ) w

lemma radius_in (q : ℝ) (hq : 0<q) (hq' : q<1) : radius q∈Ioo (0:ℝ) 1 := by
  unfold radius
  exact ⟨div_pos (by linarith) (by linarith),(div_lt_one (by linarith)).2 (by linarith)⟩

lemma radius_deficit {q : ℝ} (hq : 0<q) : 1-radius q=2*q/(1+q) := by
  unfold radius;field_simp [show 1+q≠0 by linarith];ring

lemma radius_deficit_le {q : ℝ} (hq : 0<q) : 1-radius q≤2*q := by
  rw [radius_deficit hq]
  exact div_le_self (by positivity) (by linarith)

lemma radius_deficit_ge {q : ℝ} (hq : 0<q) (hq' : q≤1) : q≤1-radius q := by
  rw [radius_deficit hq,le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hq')]

lemma first_mark {d : ℕ} (hd : 0<d) {ξ : ℂ} {q : ℝ} (hq : 0<q) (hq' : q<1) :
    marks d ξ q 1=ξ*(radius q:ℂ)^d := by
  have hr := radius_in q hq hq'
  simp [marks,diskPhase,complexDiskReturn,hd.ne']

/-- Accumulated error in all genuine critical-orbit marks. No bound
on underlying physical period is used. -/
theorem orbit_marks_control {d k : ℕ} (hd : 2≤d) (hk : 2≤k) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k)
    {q : ℝ} (hq : 0<q) (hsmall : q*(d:ℝ)^3*(k:ℝ)^2≤1/10000) :
    (∀ j:ℕ,1≤j→j≤k→ ‖marks d ξ q j-ξ^j*(radius q:ℂ)^d‖≤16*(d:ℝ)^2*(k:ℝ)*((j:ℝ)-1)*q^2) ∧
    (∀ j:ℕ,0<j→j<k→‖coord q (marks d ξ q j)-1‖≤2*(k:ℝ)*q) ∧
    ‖coord q ξ⁻¹-1‖≤2*(k:ℝ)*q ∧
    ‖marks d ξ q k-(radius q:ℂ)^d‖≤q/(100*(d:ℝ)) := by
  let D : ℝ:=d
  let K : ℝ:=k
  let t := radius q
  have hD : 2≤D := by dsimp [D];exact_mod_cast hd
  have hK : 2≤K := by dsimp [K];exact_mod_cast hk
  have hD0 : 0<D := by linarith
  have hK0 : 0<K := by linarith
  have hD1 : 1≤D := by linarith
  have hK1 : 1≤K := by linarith
  have hs : q*D^3*K^2≤1/10000 := hsmall
  have hDKle : D*K≤D^3*K^2 := by
    have hDp : D≤D^3 := by
      have hP : 1≤D^2:=by nlinarith [sq_nonneg (D-1)]
      have h := mul_le_mul_of_nonneg_left hP hD0.le
      nlinarith only [h]
    have hKp : K≤K^2 := by nlinarith [mul_nonneg hK0.le (sub_nonneg.mpr hK1)]
    exact mul_le_mul hDp hKp hK0.le (by positivity)
  have hqDK : q*D*K≤1/10000 := by
    calc q*D*K=q*(D*K):=by ring
      _≤q*(D^3*K^2):=mul_le_mul_of_nonneg_left hDKle hq.le
      _≤1/10000:=by nlinarith only [hs]
  have hqK : q*K≤1/10000 := by
    have h := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hq.le hD1) hK0.le
    rw [mul_comm q D] at h
    nlinarith only [h,hqDK]
  have hqLt : q<1 := by
    have h := le_mul_of_one_le_right hq.le hK1
    linarith
  have ht := radius_in q hq hqLt
  have hdt : 1-t≤2*q := radius_deficit_le hq
  have htc : 0≤1-t := by dsimp [t];linarith [ht.2]
  have hDT : (d:ℝ)*((k:ℝ)+1)*(1-t)≤1/2 := by
    change D*(K+1)*(1-t)≤1/2
    calc D*(K+1)*(1-t)≤D*(2*K)*(2*q) := by gcongr <;> linarith
      _=4*(q*D*K) := by ring
      _≤1/2 := by linarith
  have hKT : (1-t)*(k:ℝ)≤1 := by
    change (1-t)*K≤1
    nlinarith [mul_le_mul_of_nonneg_right hdt hK0.le]
  have hE : 16*D^2*K^2*q≤1/(100*D) := by
    apply (le_div_iff₀ (by positivity : 0<100*D)).2
    nlinarith only [hs]
  have hξ1 : ‖ξ‖=1 := hξ.norm'_eq_one (by omega)
  have hξj (j : ℕ) : ‖ξ^j‖=1 := by rw [norm_pow,hξ1,one_pow]
  have hmarks (j : ℕ) : marks d ξ q j∈ball (0:ℂ) 1 :=
    (diskPhase_maps (by omega) hξ1 ht.1.le ht.2).iterate j
      (by rw [mem_ball_zero_iff,norm_real,Real.norm_of_nonneg ht.1.le];exact ht.2)
  have htn : ‖(t:ℂ)‖≤1 := by rw [norm_real,Real.norm_of_nonneg ht.1.le];exact ht.2.le
  have htPow : ‖(t:ℂ)^d-1‖≤2*D*q := by
    refine (pow_near_one htn d).trans ?_
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,norm_real,Real.norm_of_nonpos (by linarith [ht.2])]
    nlinarith [mul_le_mul_of_nonneg_left hdt hD0.le]
  have hnear (j : ℕ) (hj : 1≤j) (hjk : j≤k)
      (h : ‖marks d ξ q j-ξ^j*(t:ℂ)^d‖≤16*D^2*K*((j:ℝ)-1)*q^2) :
      ‖marks d ξ q j-ξ^j‖≤1/K := by
    have hjR : (j:ℝ)≤K := by dsimp [K];exact_mod_cast hjk
    have hj1 : 1≤(j:ℝ) := by exact_mod_cast hj
    have hh : 16*D^2*K*((j:ℝ)-1)*q^2≤q/(100*D) := by
      calc 16*D^2*K*((j:ℝ)-1)*q^2≤16*D^2*K*K*q^2:=by gcongr <;> linarith
        _=(16*D^2*K^2*q)*q:=by ring
        _≤(1/(100*D))*q:=mul_le_mul_of_nonneg_right hE hq.le
        _=q/(100*D):=by ring
    have he : marks d ξ q j-ξ^j=
        (marks d ξ q j-ξ^j*(t:ℂ)^d)+ξ^j*((t:ℂ)^d-1) := by ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,hξj j,one_mul]
    have he₁ : q/(100*D)≤D*q := by
      apply (div_le_iff₀ (by positivity : 0<100*D)).2
      have hD2 : 1≤100*D^2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hD2 hq.le]
    have he₂ : 3*D*q≤1/K := by
      apply (le_div_iff₀ hK0).2
      nlinarith only [hqDK]
    linarith [h.trans hh,htPow]
  have hfar (j : ℕ) (hj : 1≤j) (hjk : j<k) (h : ‖marks d ξ q j-ξ^j‖≤1/K) :
      3/K≤‖1-marks d ξ q j‖ := by
    have hR := root_dist hξ (by omega : 0<j) hjk
    have hT := norm_sub_le (1-marks d ξ q j) (-(marks d ξ q j-ξ^j))
    rw [show 1-marks d ξ q j- -(marks d ξ q j-ξ^j)=1-ξ^j by ring,norm_neg] at hT
    have he : 4/K=3/K+1/K:=by ring
    change 4/K≤_ at hR
    linarith
  have hest : ∀ j : ℕ,1≤j→j≤k→
      ‖marks d ξ q j-ξ^j*(t:ℂ)^d‖≤16*D^2*K*((j:ℝ)-1)*q^2 := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base =>
      intro _
      rw [first_mark (by omega : 0<d) hq hqLt,pow_one]
      simp [t]
    | succ j hj ih =>
      intro hjk
      have hprev := ih (by omega)
      have hfarj := hfar j hj (by omega) (hnear j hj (by omega) hprev)
      have he := far_return_error (by omega : 0<d) (by omega : 0<k) ht.1.le ht.2 hDT hKT (hmarks j) hfarj
      have he' : ‖complexDiskReturn d t (marks d ξ q j)-marks d ξ q j‖≤16*D^2*K*q^2 := by
        refine he.trans ?_
        have hsq : (1-t)^2≤(2*q)^2 := by gcongr
        have h := mul_le_mul_of_nonneg_left hsq (show 0≤4*D^2*K by positivity)
        nlinarith only [h]
      have hrec : marks d ξ q (j+1)=ξ*complexDiskReturn d t (marks d ξ q j) := by
        rw [marks,Function.iterate_succ_apply'];rfl
      rw [hrec,pow_succ']
      have heq : ξ*complexDiskReturn d t (marks d ξ q j)-ξ*ξ^j*(t:ℂ)^d =
          ξ*((complexDiskReturn d t (marks d ξ q j)-marks d ξ q j)+(marks d ξ q j-ξ^j*(t:ℂ)^d)) := by ring
      rw [heq,norm_mul,hξ1,one_mul]
      have h := (norm_add_le _ _).trans (add_le_add he' hprev)
      push_cast
      nlinarith only [h]
  refine ⟨hest,?_,?_,?_⟩
  · intro j hj hjk
    have hfj := hfar j (by omega) hjk (hnear j (by omega) hjk.le (hest j (by omega) hjk.le))
    have hden := far_den_lower (by omega : 0<k) ht.1.le ht.2.le hKT (mem_ball_zero_iff.mp (hmarks j)).le hfj
    have hχ := ratio_near_one (by omega : 0<k) ht.1.le ht.2.le (mem_ball_zero_iff.mp (hmarks j)).le hden
    exact hχ.trans (by change K*(1-t)≤2*K*q;nlinarith [mul_le_mul_of_nonneg_left hdt hK0.le])
  · have hInv : ξ⁻¹=ξ^(k-1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [←pow_succ',Nat.sub_add_cancel (by omega),hξ.pow_eq_one]
    have hnorm : ‖ξ⁻¹‖≤1 := by rw [norm_inv,hξ1,inv_one]
    have hfarInv : 3/K≤‖1-ξ⁻¹‖ := by
      rw [hInv]
      have hR := root_dist hξ (show 0<k-1 by omega) (show k-1<k by omega)
      change 4/K≤_ at hR
      exact (by gcongr;norm_num : 3/K≤4/K).trans hR
    have hden := far_den_lower (by omega : 0<k) ht.1.le ht.2.le hKT hnorm hfarInv
    have hχ := ratio_near_one (by omega : 0<k) ht.1.le ht.2.le hnorm hden
    exact hχ.trans (by change K*(1-t)≤2*K*q;nlinarith [mul_le_mul_of_nonneg_left hdt hK0.le])
  · have h := hest k (by omega) le_rfl
    rw [hξ.pow_eq_one,one_mul] at h
    change ‖marks d ξ q k-(t:ℂ)^d‖≤q/(100*D)
    refine h.trans ?_
    calc 16*D^2*K*((k:ℝ)-1)*q^2≤16*D^2*K*K*q^2 := by gcongr;dsimp [K];linarith
      _=(16*D^2*K^2*q)*q:=by ring
      _≤(1/(100*D))*q:=mul_le_mul_of_nonneg_right hE hq.le
      _=q/(100*D):=by ring

end
end GeneralMultibrot.SatelliteNegativeMarkQuantitative
