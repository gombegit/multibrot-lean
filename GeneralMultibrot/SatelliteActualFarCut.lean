/- SPDX-License-Identifier: Apache-2.0
Actual continuous higher-degree negative logarithmic cut through a
genuine fixed angular mark of the rotating degree-d return. -/
module
public import GeneralMultibrot.SatelliteFarCut

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Classical Real
open GeneralMultibrot.SatelliteDiskReturnFarAnalytic GeneralMultibrot.SatelliteActualParentReturn
open GeneralMultibrot.SatelliteComplexDiskNormalization GeneralMultibrot.SatelliteFarReturnQuantitative
open GeneralMultibrot.SatelliteBoundaryReturn GeneralMultibrot.SatelliteNegativeMarkQuantitative
open GeneralMultibrot.SatelliteMultiplierRadiusQuadratic GeneralMultibrot.SatelliteStageCMarkControls
open GeneralMultibrot.SatelliteFarCut
open GeneralMultibrot.UnboundedSiblingCircleLift GeneralMultibrot.UnboundedSiblingCircleTracking
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
namespace GeneralMultibrot.SatelliteActualFarCut
noncomputable section
set_option maxHeartbeats 2400000

def cutArg (d:ℕ) (ξ:ℂ) (q:ℝ) (y:ℂ):ℂ :=
  ratio (((radius q)^d:ℝ):ℂ) (ξ⁻¹*y)

def cutRoot (d:ℕ) (z:ℂ):ℂ := exp ((z.arg/(d:ℝ):ℝ)*I)

theorem actual_cut_geometry {d k:ℕ} (hd:2≤d) (hk:2≤k) {ξ:ℂ}
    (hξ:IsPrimitiveRoot ξ k) {q:ℝ} (hq:0<q) (hs:q*(d:ℝ)^3*(k:ℝ)^2≤1/10000)
    {y:ℂ} (hy:‖y‖=1) (hfy:diskPhase d ξ (radius q) y=y):
    let z:=cutArg d ξ q y
    let e:=cutRoot d z
    ‖z‖=1 ∧ ‖z-1‖≤2*(d:ℝ)*(k:ℝ)*q ∧ z∈slitPlane ∧
    ‖e‖=1 ∧ ‖e-1‖≤2*(d:ℝ)*(k:ℝ)*q ∧ ‖e-1‖≤δd d/8 ∧
    diskPhase d ξ (radius q) (stageChi q e)=y ∧
    (∀ u:ℂ,‖u‖=1→(∃ m:ℕ,0<m∧(diskPhase d ξ (radius q))^[m] u=u)→(diskPhase d ξ (radius q))^[k] u≠u→stageChi q u≠e) := by
  let D:ℝ:=d
  let K:ℝ:=k
  let t:=radius q
  let a:=ξ⁻¹*y
  let z:=cutArg d ξ q y
  let e:=cutRoot d z
  have hD:2≤D:=by dsimp [D];exact_mod_cast hd
  have hK:2≤K:=by dsimp [K];exact_mod_cast hk
  have hK0:0<K:=by linarith
  have hD0:0<D:=by linarith
  obtain ⟨hq1,hqDK,hqDK1⟩:=tiny_products hd hk hq hs
  change q*D*K≤1/10000 at hqDK
  change q*D*K*(D+1)≤1/10000 at hqDK1
  have ht:=radius_in q hq hq1
  have hξN:‖ξ‖=1:=hξ.norm'_eq_one (by omega)
  have ha:‖a‖=1:=by dsimp [a];rw [norm_mul,norm_inv,hξN,hy,inv_one,mul_one]
  have hξ0:ξ≠0:=norm_ne_zero_iff.mp (by rw [hξN];norm_num)
  have hξa:ξ*a=y:=by dsimp [a];rw [←mul_assoc,mul_inv_cancel₀ hξ0,one_mul]
  have haDist:‖a-ξ⁻¹‖=‖1-y‖:=by
    rw [show a-ξ⁻¹=ξ⁻¹*(y-1) by dsimp [a];ring,norm_mul,norm_inv,hξN,inv_one,one_mul,norm_sub_rev]
  have hyNear:=fixed_mark_cluster hd hk hξ hq hs hy hfy
  have hξInv : ξ⁻¹=ξ^(k-1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [←pow_succ',Nat.sub_add_cancel (by omega),hξ.pow_eq_one]
  have hRoot:4/K≤‖1-ξ⁻¹‖:=by
    rw [hξInv]
    exact root_dist hξ (by omega:0<k-1) (by omega:k-1<k)
  have hFar:3/K≤‖1-a‖:=by
    have h:=norm_add_le (1-a) (a-ξ⁻¹)
    rw [show 1-a+(a-ξ⁻¹)=1-ξ⁻¹ by ring,haDist] at h
    change ‖1-y‖<1/K at hyNear
    have hE:4/K=3/K+1/K:=by ring
    linarith
  have hPower:=power_deficit ht.1.le ht.2.le d
  have hDelta:1-t^d≤2*D*q:=by
    have hStep:1-t≤2*q:=radius_deficit_le hq
    have h1:1-t^d≤D*(1-t):=hPower.2
    nlinarith [mul_le_mul_of_nonneg_left hStep hD0.le]
  have hT0:0≤t^d:=pow_nonneg ht.1.le _
  have hT1:t^d<1:=pow_lt_one₀ ht.1.le ht.2 (by omega)
  have hSmall:(1-t^d)*K≤1:=by nlinarith [mul_le_mul_of_nonneg_right hDelta hK0.le]
  have hL:=far_den_lower (by omega:0<k) hT0 hT1.le hSmall ha.le hFar
  have hzNear:‖z-1‖≤2*D*K*q:=by
    have h:=ratio_near_one (by omega:0<k) hT0 hT1.le ha.le hL
    change ‖z-1‖≤K*(1-t^d) at h
    exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hDelta hK0.le])
  have hzN:‖z‖=1:=ratio_unit hT0 hT1 ha
  have hzSlit:z∈slitPlane:=by
    have h:‖z-1‖<1:=hzNear.trans_lt (by nlinarith only [hqDK])
    have h' := mem_slitPlane_of_norm_lt_one h
    simpa using h'
  obtain ⟨heN,hePow,heNear⟩:=principalUnitRoot (by omega:0<d) hzN
  change ‖e‖=1 at heN
  change e^d=z at hePow
  change ‖e-1‖≤‖z-1‖ at heNear
  have heNear':‖e-1‖≤2*D*K*q:=heNear.trans hzNear
  have heSmall:‖e-1‖≤δd d/8:=by
    unfold δd
    change ‖e-1‖≤1/(4*(D+1))/8
    refine heNear'.trans ?_
    rw [div_div]
    apply (le_div_iff₀ (show 0<4*(D+1)*8 by positivity)).2
    nlinarith only [hqDK1]
  have hCut:diskPhase d ξ t (stageChi q e)=y:=by
    rw [stageChi_eq_coord hq]
    change ξ*ratio ((t:ℂ)^d) ((ratio (t:ℂ) (ratio (t:ℂ) e))^d)=y
    rw [ratio_involution ht.1.le ht.2 heN.le,hePow]
    change ξ*ratio ((t:ℂ)^d) (ratio ((t^d:ℝ):ℂ) a)=y
    rw [←Complex.ofReal_pow,ratio_involution hT0 hT1 ha.le,hξa]
  refine ⟨hzN,hzNear,hzSlit,heN,heNear',heSmall,hCut,?_⟩
  intro u hu ⟨m,hm,hPer⟩ hNot he
  have huEq:u=stageChi q e:=by
    change stageChi q u=e at he
    rw [←he,stageChi_eq_coord hq,stageChi_eq_coord hq]
    exact (ratio_involution ht.1.le ht.2 hu.le).symm
  have hBu:diskPhase d ξ t u=y:=by rw [huEq,hCut]
  have hIt:∀ j:ℕ,(diskPhase d ξ t)^[j+1] u=y:=by
    intro j;induction j with
    | zero=>simpa using hBu
    | succ j ih=>rw [Function.iterate_succ_apply',ih];exact hfy
  have hkEq:(diskPhase d ξ t)^[k] u=y:=by simpa [show k-1+1=k by omega] using hIt (k-1)
  have hmEq:(diskPhase d ξ t)^[m] u=y:=by simpa [show m-1+1=m by omega] using hIt (m-1)
  rw [hPer] at hmEq
  exact hNot (hkEq.trans hmEq.symm)

end
end GeneralMultibrot.SatelliteActualFarCut
