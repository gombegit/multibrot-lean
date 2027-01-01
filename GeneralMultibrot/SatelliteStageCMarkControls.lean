/- SPDX-License-Identifier: Apache-2.0
All genuine normalized negative-side marks satisfy the actual Stage C
puncture avoidance input, including the inner disk radius and logarithm
bound. No underlying parent-period dependence is introduced. -/
module
public import GeneralMultibrot.SatelliteActualOrbitCorrection
public import GeneralMultibrot.ActualStageCLogPath

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Classical Real
open GeneralMultibrot.SatelliteDiskReturnFarAnalytic
open GeneralMultibrot.SatelliteNegativeMarkQuantitative GeneralMultibrot.SatelliteFinalMarkQuantitative
namespace GeneralMultibrot.SatelliteStageCMarkControls
noncomputable section
set_option maxHeartbeats 1200000

abbrev stageChi := GeneralMultibrot.ActualMotionQuasisymmetry.chi

def δd (d : ℕ) : ℝ := 1/(4*((d:ℝ)+1))

lemma stageChi_eq_coord {q : ℝ} (hq : 0<q) (w : ℂ) : stageChi q w=coord q w := by
  let Q : ℂ:=q
  have hQ : 1+Q≠0:=by dsimp [Q];exact_mod_cast (show 1+q≠0 by linarith)
  have ht : (radius q:ℂ)=(1-Q)/(1+Q):=by unfold radius;push_cast;rfl
  change ((1-w)-Q*(1+w))/((1-w)+Q*(1+w))=((radius q:ℂ)-w)/(1-(radius q:ℂ)*w)
  rw [ht]
  have hN : (1-Q)/(1+Q)-w=((1-w)-Q*(1+w))/(1+Q):=by field_simp [hQ];ring
  have hD : 1-((1-Q)/(1+Q))*w=((1-w)+Q*(1+w))/(1+Q):=by field_simp [hQ];ring
  rw [hN,hD,div_div_div_cancel_right₀ hQ]

lemma stageChi_initial {q : ℝ} (hq : 0<q) (d : ℕ) (ξ : ℂ) :
    stageChi q (marks d ξ q 0)=0 := by
  rw [stageChi_eq_coord hq]
  simp [marks,coord,ratio]

lemma radius_deficit_strong {q : ℝ} (hq : 0<q) (hq1 : q≤1/3) :
    (3/2)*q≤1-radius q := by
  rw [radius_deficit hq,le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg hq.le (show 0≤1/3-q by linarith)]

/-- Exact degree-dependent Stage C controls. The principal logarithm
of the genuine final correction mark is uniformly bounded in d.
The punctures are all inside radius 1−q and every prior correction
coordinate is either 0 or in the δd/8-neighborhood of 1. -/
theorem actual_stage_C_mark_controls {d k : ℕ} (hd : 2≤d) (hk : 2≤k)
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k) {q : ℝ} (hq : 0<q)
    (hs : q*(d:ℝ)^3*(k:ℝ)^2≤1/10000) :
    0<δd d ∧ δd d≤1 ∧ q≤1/2 ∧
    (∀ j≤k,‖marks d ξ q j‖≤1-q) ∧
    (∀ j<k,stageChi q (marks d ξ q j)=0 ∨ ‖stageChi q (marks d ξ q j)-1‖≤δd d/8) ∧
    ‖stageChi q ξ⁻¹-1‖≤δd d/8 ∧
    ∃ L : ℂ,exp L=stageChi q (marks d ξ q k) ∧ L.re≤0 ∧
      δd d≤‖exp L‖ ∧ ‖exp L‖≤1-δd d ∧ |L.im|≤π/2 ∧
      ‖L‖≤-Real.log (δd d)+π/2 := by
  let D : ℝ:=d
  let K : ℝ:=k
  let t := radius q
  let δ:=δd d
  have hD : 2≤D := by dsimp [D];exact_mod_cast hd
  have hK : 2≤K := by dsimp [K];exact_mod_cast hk
  have hD0 : 0<D:=by linarith
  have hK0 : 0<K:=by linarith
  have hD1 : 1≤D:=by linarith
  have hK1 : 1≤K:=by linarith
  have hδ : 0<δ:=by dsimp [δ,δd];positivity
  have hδ1 : δ≤1:=by dsimp [δ,δd];apply (div_le_one (by positivity)).mpr;change 1≤4*(D+1);linarith
  have hDp : D≤D^3 := by
    have hP : 1≤D^2:=by nlinarith [sq_nonneg (D-1)]
    have h := mul_le_mul_of_nonneg_left hP hD0.le
    nlinarith only [h]
  have hKp : K≤K^2:=by nlinarith [mul_nonneg hK0.le (sub_nonneg.mpr hK1)]
  have hqDK : q*D*K≤1/10000 := by
    have h := mul_le_mul hDp hKp hK0.le (by positivity)
    have h' := mul_le_mul_of_nonneg_left h hq.le
    change q*D^3*K^2≤1/10000 at hs
    nlinarith only [hs,h']
  have hqK : q*K≤1/10000 := by
    have h := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hq.le hD1) hK0.le
    nlinarith only [h,hqDK]
  have hqsmall : q≤1/10000:=(le_mul_of_one_le_right hq.le hK1).trans hqK
  have hq' : q<1:=by linarith
  have hq13 : q≤1/3:=by linarith
  have ht := radius_in q hq hq'
  have htDef : t≤1-(3/2)*q := by have h:=radius_deficit_strong hq hq13;change _≤1-t at h;linarith
  have htPow : t^d≤t := by simpa using (pow_le_pow_of_le_one ht.1.le ht.2.le (show 1≤d by omega))
  obtain ⟨hEst,hPrev,hInv,hErr⟩:=orbit_marks_control hd hk hξ hq hs
  have hδ8 : 2*K*q≤δ/8 := by
    change 2*K*q≤(1/(4*(D+1)))/8
    rw [div_div]
    apply (le_div_iff₀ (by positivity : 0<4*(D+1)*8)).2
    have h := mul_le_mul_of_nonneg_left (show D+1≤2*D by linarith) (show 0≤q*K by positivity)
    nlinarith only [h,hqDK]
  have hE : 16*D^2*K^2*q≤1/(100*D) := by
    apply (le_div_iff₀ (by positivity : 0<100*D)).2
    change q*D^3*K^2≤1/10000 at hs
    nlinarith only [hs]
  have hξ1 : ‖ξ‖=1:=hξ.norm'_eq_one (by omega)
  have hb (j:ℕ) (hj:j≤k) : ‖marks d ξ q j‖≤1-q := by
    rcases eq_or_ne j 0 with rfl|hj0
    · simp [marks,norm_real,Real.norm_of_nonneg ht.1.le]
      linarith
    · have hjR : (j:ℝ)≤K:=by dsimp [K];exact_mod_cast hj
      have hj1 : 1≤(j:ℝ):=by exact_mod_cast (show 1≤j by omega)
      have hh := hEst j (by omega) hj
      have hE' : ‖marks d ξ q j-ξ^j*(t:ℂ)^d‖≤q/(100*D) := by
        refine hh.trans ?_
        change 16*D^2*K*((j:ℝ)-1)*q^2≤q/(100*D)
        calc 16*D^2*K*((j:ℝ)-1)*q^2≤16*D^2*K*K*q^2:=by gcongr <;> linarith
          _=(16*D^2*K^2*q)*q:=by ring
          _≤(1/(100*D))*q:=mul_le_mul_of_nonneg_right hE hq.le
          _=q/(100*D):=by ring
      have hTriangle:=norm_add_le (marks d ξ q j-ξ^j*(t:ℂ)^d) (ξ^j*(t:ℂ)^d)
      rw [sub_add_cancel,norm_mul,norm_pow,norm_pow,hξ1,one_pow,one_mul,norm_real,Real.norm_of_nonneg ht.1.le] at hTriangle
      have hTiny : q/(100*D)≤q/2 := by
        apply (div_le_div_iff₀ (by positivity : 0<100*D) (by norm_num : 0<(2:ℝ))).2
        nlinarith [mul_nonneg hq.le (show 0≤100*D-2 by linarith)]
      linarith
  have hGeo:=actual_negative_mark_geometry hd hk hξ hq hs
  refine ⟨hδ,hδ1,by linarith,hb,?_,?_,?_⟩
  · intro j hj
    by_cases he:j=0
    · subst j;exact Or.inl (stageChi_initial hq _ _)
    · right;rw [stageChi_eq_coord hq];exact (hPrev j (by omega) hj).trans hδ8
  · rw [stageChi_eq_coord hq];exact hInv.trans hδ8
  · let w:=stageChi q (marks d ξ q k)
    have hRe : δ≤w.re := by dsimp [w];rw [stageChi_eq_coord hq];exact hGeo.2.2.1
    have hN : ‖w‖≤1-2*δ := by
      dsimp [w];rw [stageChi_eq_coord hq]
      have he : 2*δ=1/(2*(D+1)):=by dsimp [δ,δd,D];field_simp <;> norm_num
      rw [he];exact hGeo.2.2.2.1
    have hW : δ≤‖w‖:=hRe.trans (Complex.re_le_norm _)
    have hw0 : 0<‖w‖:=hδ.trans_le hW
    let L:=Complex.log w
    have hExp : exp L=w:=Complex.exp_log (norm_pos_iff.mp hw0)
    have hLRe : L.re=Real.log ‖w‖:=Complex.log_re _
    have hLArg : |L.im|<π/2 := by
      dsimp [L];rw [Complex.log_im]
      exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hδ.trans_le hRe))
    have hLRe0 : L.re≤0 := by rw [hLRe];exact Real.log_nonpos hw0.le (by linarith)
    have hLReLower : Real.log δ≤L.re := by rw [hLRe];exact Real.log_le_log hδ hW
    have hLNorm : ‖L‖≤-Real.log δ+π/2:=by
      have h := Complex.norm_le_abs_re_add_abs_im L
      rw [abs_of_nonpos hLRe0] at h
      linarith
    exact ⟨L,hExp,hLRe0,hExp.symm ▸ hW,hExp.symm ▸ (show ‖w‖≤1-δ by linarith),hLArg.le,hLNorm⟩

end
end GeneralMultibrot.SatelliteStageCMarkControls
