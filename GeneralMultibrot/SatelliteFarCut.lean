/- SPDX-License-Identifier: Apache-2.0
Actual higher-degree negative-side logarithmic cut. A continuously
tracked genuine fixed unit mark y of ξF_t yields a preimage cut whose
critical-centered coordinate is a principal dth root near 1. This
replaces the quadratic-specific ξ⁻¹ cut, which need not work for d>2. -/
module
public import GeneralMultibrot.SatelliteMultiplierRadiusQuadratic
public import GeneralMultibrot.UnboundedSiblingCircleTracking
public import GeneralMultibrot.SatelliteStageCMarkControls

@[expose] public section
open Set Filter Topology Metric Complex Function Finset
open scoped Classical Real
open GeneralMultibrot.SatelliteDiskReturnFarAnalytic GeneralMultibrot.SatelliteActualParentReturn
open GeneralMultibrot.SatelliteComplexDiskNormalization GeneralMultibrot.SatelliteNormalizedHalfPlaneModel
open GeneralMultibrot.SatelliteFarReturnQuantitative GeneralMultibrot.SatelliteBoundaryReturn
open GeneralMultibrot.SatelliteNegativeMarkQuantitative GeneralMultibrot.SatelliteMultiplierRadiusQuadratic
open GeneralMultibrot.UnboundedSiblingCircleLift GeneralMultibrot.UnboundedSiblingCircleTracking
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
namespace GeneralMultibrot.SatelliteFarCut
noncomputable section
set_option maxHeartbeats 2300000

theorem far_return_error_unit {d k : ℕ} (hd : 0<d) (hk : 0<k) {t : ℝ} (ht : 0≤t) (ht' : t<1)
    (hD : (d:ℝ)*((k:ℝ)+1)*(1-t)≤1/2) (hsmall : (1-t)*(k:ℝ)≤1)
    {w : ℂ} (hw : ‖w‖=1) (hfar : 3/(k:ℝ)≤‖1-w‖) :
    ‖complexDiskReturn d t w-w‖≤4*(d:ℝ)^2*(k:ℝ)*(1-t)^2 := by
  let T : ℂ:=t
  let r := ratio T w
  have hWR : ‖w‖≤1 := hw.le
  have hT : ‖T‖≤1 := by dsimp [T];simpa [norm_real,Real.norm_of_nonneg ht] using ht'.le
  have hr : ‖r‖≤1 := ratio_norm_le_one ht ht'.le hWR
  have hden := far_den_lower hk ht ht'.le hsmall hWR hfar
  have hNear := ratio_near_one hk ht ht'.le hWR hden
  have hTr : ‖T*r‖≤1 := by rw [norm_mul];nlinarith [norm_nonneg T,norm_nonneg r]
  have hNear' : ‖T*r-1‖≤((k:ℝ)+1)*(1-t) := by
    have hEq : T*r-1=T*(r-1)+(T-1) := by ring
    rw [hEq]
    refine (norm_add_le _ _).trans ?_
    have hval : ‖T-1‖=1-t := by
      rw [show T-1=((t-1:ℝ):ℂ) by simp [T],norm_real,Real.norm_of_nonpos (by linarith)]
      ring
    rw [norm_mul,hval]
    have h1 := mul_le_mul hT hNear (norm_nonneg _) zero_le_one
    change ‖T‖*‖r-1‖≤1*((k:ℝ)*(1-t)) at h1
    nlinarith
  have hG := geom_near_nat hTr d
  have hG' : ‖den d T r-(d:ℂ)‖≤(d:ℝ)/2 := by
    dsimp [den]
    refine hG.trans ((mul_le_mul_of_nonneg_left hNear' (by positivity)).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_left hD (show 0≤(d:ℝ) by positivity)]
  have hL : (d:ℝ)/2≤‖den d T r‖ := by
    have h := norm_sub_norm_le (d:ℂ) (den d T r)
    rw [Complex.norm_natCast,norm_sub_rev] at h
    linarith
  have hC := coeffSum_norm_le hT hr d
  have hW : ‖1+w‖≤2 := (norm_add_le _ _).trans (by rw [norm_one];linarith)
  have hFP : ‖farCorrection d T w‖≤4*(d:ℝ)^2*(k:ℝ) := by
    unfold farCorrection
    rw [norm_div,norm_mul,norm_div,norm_mul]
    calc ‖w‖*‖1+w‖/‖1-T*w‖*‖coeffSum d T (ratio T w)‖/‖den d T (ratio T w)‖
        ≤1*2/(2/(k:ℝ))*(2*(d:ℝ)^3)/((d:ℝ)/2) := by
          gcongr
      _=4*(d:ℝ)^2*(k:ℝ) := by field_simp;ring
  rw [disk_far_exact_unit hd ht ht' hw,add_sub_cancel_left,norm_mul,norm_pow,←Complex.ofReal_one,←Complex.ofReal_sub,
    norm_real,Real.norm_of_nonneg (by linarith)]
  calc (1-t)^2*‖farCorrection d T w‖≤(1-t)^2*(4*(d:ℝ)^2*(k:ℝ)) := by gcongr
    _=4*(d:ℝ)^2*(k:ℝ)*(1-t)^2 := by ring

lemma tiny_products {d k:ℕ} (hd:2≤d) (hk:2≤k) {q:ℝ} (hq:0<q)
    (hs:q*(d:ℝ)^3*(k:ℝ)^2≤1/10000) :
    q<1 ∧ q*(d:ℝ)*(k:ℝ)≤1/10000 ∧ q*(d:ℝ)*(k:ℝ)*((d:ℝ)+1)≤1/10000 := by
  let D:ℝ:=d
  let K:ℝ:=k
  have hD:2≤D:=by dsimp [D];exact_mod_cast hd
  have hK:2≤K:=by dsimp [K];exact_mod_cast hk
  have hD0:0≤D:=by linarith
  have hK0:0≤K:=by linarith
  have hD2:D+1≤D^2:=by nlinarith [sq_nonneg (D-1)]
  have hK2:K≤K^2:=by nlinarith [mul_nonneg hK0 (show 0≤K-1 by linarith)]
  have hDK:D*K≤D^3*K^2:=by
    calc D*K≤D*(D+1)*K:=by nlinarith [mul_nonneg (show 0≤D*K by positivity) hD0]
      _=D*(D+1)*K:=rfl
      _≤D*D^2*K^2:=by gcongr
      _=_:=by ring
  have hDK1:D*K*(D+1)≤D^3*K^2:=by
    calc D*K*(D+1)=D*(D+1)*K:=by ring
      _≤D*D^2*K^2:=by gcongr
      _=_:=by ring
  have h1:=mul_le_mul_of_nonneg_left hDK hq.le
  have h2:=mul_le_mul_of_nonneg_left hDK1 hq.le
  change q*D^3*K^2≤1/10000 at hs
  have h3:q*D*K≤1/10000:=by nlinarith only [h1,hs]
  have h4:q*D*K*(D+1)≤1/10000:=by nlinarith only [h2,hs]
  have h5:q≤q*D*K:=by
    calc q=q*1*1:=by ring
      _≤q*D*K:=by gcongr <;> linarith
  exact ⟨by linarith,h3,h4⟩

theorem fixed_mark_cluster {d k : ℕ} (hd : 2≤d) (hk : 2≤k) {ξ : ℂ}
    (hξ : IsPrimitiveRoot ξ k) {q:ℝ} (hq:0<q)
    (hs:q*(d:ℝ)^3*(k:ℝ)^2≤1/10000) {y:ℂ} (hy:‖y‖=1)
    (hf:diskPhase d ξ (radius q) y=y) : ‖1-y‖<1/(k:ℝ) := by
  let D:ℝ:=d
  let K:ℝ:=k
  let t:=radius q
  have hD:2≤D:=by dsimp [D];exact_mod_cast hd
  have hK:2≤K:=by dsimp [K];exact_mod_cast hk
  have hD0:0<D:=by linarith
  have hK0:0<K:=by linarith
  obtain ⟨hq1,hqDK,_⟩:=tiny_products hd hk hq hs
  change q*D*K≤1/10000 at hqDK
  have ht:=radius_in q hq hq1
  have hdt:1-t≤2*q:=radius_deficit_le hq
  have hdt0:0≤1-t:=by dsimp [t];linarith [ht.2]
  let L:ℕ:=4*k
  have hL: (L:ℝ)=4*K:=by simp [L,K]
  have hDA:(d:ℝ)*((L:ℝ)+1)*(1-t)≤1/2:=by
    rw [hL]
    change D*(4*K+1)*(1-t)≤1/2
    calc D*(4*K+1)*(1-t)≤D*(5*K)*(2*q):=by gcongr <;> linarith
      _=10*(q*D*K):=by ring
      _≤1/2:=by linarith
  have hKT:(1-t)*(L:ℝ)≤1:=by
    rw [hL]
    have hQ:q*K≤q*D*K:=mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hq.le (by linarith)) hK0.le
    nlinarith [mul_le_mul_of_nonneg_right hdt (show 0≤4*K by positivity)]
  by_contra! hfar
  have hfar' : 3/(L:ℝ)≤‖1-y‖:=by
    rw [hL]
    refine le_trans ?_ hfar
    apply (div_le_iff₀ (show 0<4*K by positivity)).2
    rw [show 1/K*(4*K)=4 by field_simp]
    norm_num
  have hErr:=far_return_error_unit (by omega:0<d) (by dsimp [L];omega:0<L) ht.1.le ht.2 hDA hKT hy hfar'
  have hξN:‖ξ‖=1:=hξ.norm'_eq_one (by omega)
  have hEq: ‖complexDiskReturn d t y-y‖=‖1-ξ‖:=by
    calc ‖complexDiskReturn d t y-y‖=‖ξ*(complexDiskReturn d t y-y)‖:=by rw [norm_mul,hξN,one_mul]
      _=‖y-ξ*y‖:=by rw [mul_sub,show ξ*complexDiskReturn d t y=y from hf]
      _=‖(1-ξ)*y‖:=by congr 1;ring
      _=‖1-ξ‖:=by rw [norm_mul,hy,mul_one]
  have hRoot:4/K≤‖1-ξ‖:=by simpa [K] using root_dist hξ (j:=1) one_pos (by omega)
  have hE:‖1-ξ‖≤64*D^2*K*q^2:=by
    rw [hEq] at hErr
    refine hErr.trans ?_
    rw [hL]
    change 4*D^2*(4*K)*(1-t)^2≤64*D^2*K*q^2
    calc _≤4*D^2*(4*K)*(2*q)^2:=by gcongr
      _=_:=by ring
  have h1:=mul_le_mul_of_nonneg_right (hRoot.trans hE) hK0.le
  rw [div_mul_cancel₀ _ hK0.ne'] at h1
  have hSquare:(q*D*K)^2≤(1/10000:ℝ)^2:=by gcongr
  nlinarith only [h1,hSquare]

lemma ratio_involution {t:ℝ} (ht:0≤t) (ht1:t<1) {w:ℂ} (hw:‖w‖≤1):
    ratio (t:ℂ) (ratio (t:ℂ) w)=w := by
  have hT:‖(t:ℂ)‖<1:=by rw [norm_real,Real.norm_of_nonneg ht];exact ht1
  have hD:=norm_ne_prod_one hT hw
  have hD' := norm_ne_prod_one hT (ratio_norm_le_one ht ht1.le hw)
  unfold ratio at *
  exact (div_eq_iff hD').2 (ratio_cancel hD)

lemma principalUnitRoot {d:ℕ} (hd:0<d) {z:ℂ} (hz:‖z‖=1) :
    let e:=exp ((z.arg/(d:ℝ):ℝ)*I)
    ‖e‖=1 ∧ e^d=z ∧ ‖e-1‖≤‖z-1‖ := by
  dsimp only
  let a:=z.arg
  let D:ℝ:=d
  have hD1:1≤D:=by dsimp [D];exact_mod_cast hd
  have hD:0<D:=by linarith
  have hA: -π<a∧a≤π:=arg_mem_Ioc _
  have hZ: exp ((a:ℂ)*I)=z:=by simpa [hz,a] using norm_mul_exp_arg_mul_I z
  have hRoot:(exp ((a/D:ℝ)*I))^d=z:=by
    rw [←Complex.exp_nat_mul]
    convert hZ using 2
    push_cast
    change (D:ℂ)*((a:ℂ)/(D:ℂ)*I)=(a:ℂ)*I
    field_simp [show (D:ℂ)≠0 by exact_mod_cast hD.ne']
  have hNorm:‖exp ((a/D:ℝ)*I)‖=1:=by rw [norm_exp];simp
  have hS: |a|/D≤|a|:=div_le_self (abs_nonneg _) hD1
  have hAbs:|a|≤π:=abs_le.2 ⟨hA.1.le,hA.2⟩
  have hPos : 0≤|a|/D/2:=by positivity
  have hSin:Real.sin (|a|/D/2)≤Real.sin (|a|/2):=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hSgn (x:ℝ) (hx:|x|≤π):|Real.sin (x/2)|=Real.sin (|x|/2):=by
    have hB: |x/2|≤π:=by rw [abs_div,show |(2:ℝ)|=2 by norm_num];linarith [Real.pi_pos]
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi hB,abs_div,show |(2:ℝ)|=2 by norm_num]
  refine ⟨hNorm,hRoot,?_⟩
  change ‖exp ((a/D:ℝ)*I)-1‖≤‖z-1‖
  calc _=‖2*Real.sin ((a/D)/2)‖:=by rw [mul_comm];exact Complex.norm_exp_I_mul_ofReal_sub_one _
    _≤‖2*Real.sin (a/2)‖:=by
      have hAD:|a/D|≤π:=by rw [abs_div,abs_of_pos hD];exact hS.trans hAbs
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,show |(2:ℝ)|=2 by norm_num,
        hSgn _ hAD,hSgn _ hAbs,abs_div,abs_of_pos hD]
      linarith
    _=‖z-1‖:=by
      calc _=‖exp (I*(a:ℂ))-1‖:=(Complex.norm_exp_I_mul_ofReal_sub_one _).symm
        _=‖z-1‖:=by rw [mul_comm,hZ]

end
end GeneralMultibrot.SatelliteFarCut
