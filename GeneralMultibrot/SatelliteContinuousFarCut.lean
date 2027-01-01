/- SPDX-License-Identifier: Apache-2.0
Select and track a genuine fixed mark by the checked strict angular
lift, then construct the actual continuously varying d-th-root cut. -/
module
public import GeneralMultibrot.SatelliteActualFarCut

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Classical Real
open GeneralMultibrot.SatelliteDiskReturnFarAnalytic GeneralMultibrot.SatelliteActualParentReturn
open GeneralMultibrot.SatelliteComplexDiskNormalization GeneralMultibrot.SatelliteFarReturnQuantitative
open GeneralMultibrot.SatelliteBoundaryReturn GeneralMultibrot.SatelliteNegativeMarkQuantitative
open GeneralMultibrot.SatelliteStageCMarkControls GeneralMultibrot.SatelliteFarCut
open GeneralMultibrot.SatelliteActualFarCut
open GeneralMultibrot.UnboundedSiblingCircleLift GeneralMultibrot.UnboundedSiblingCircleTracking
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
namespace GeneralMultibrot.SatelliteContinuousFarCut
noncomputable section
set_option maxHeartbeats 1800000

theorem actual_continuous_negative_cut_strong {d k:ℕ} (hd:2≤d) (hk:2≤k) {ξ:ℂ}
    (hξ:IsPrimitiveRoot ξ k) {Q:ℝ} (hQ:0<Q)
    (hSmall:Q*(d:ℝ)^3*(k:ℝ)^2≤1/10000):
    ∃ e:ℝ→ℂ,ContinuousOn e (Ioc 0 Q) ∧ Tendsto e (𝓝[>] 0) (𝓝 1) ∧
      ∀ q∈Ioc 0 Q,‖e q‖=1 ∧ ‖e q-1‖≤δd d/8 ∧ ‖e q-1‖≤2*(d:ℝ)*(k:ℝ)*q ∧
        (∀ u:ℂ,‖u‖=1→(∃ m:ℕ,0<m∧(diskPhase d ξ (radius q))^[m] u=u)→
          (diskPhase d ξ (radius q))^[k] u≠u→stageChi q u≠e q) := by
  let J:=Ioc (0:ℝ) Q
  have hξN:‖ξ‖=1:=hξ.norm'_eq_one (by omega)
  obtain ⟨θ,hθ⟩:=exists_real_angle hξN
  have hSmall' (q:ℝ) (hq:q∈J):q*(d:ℝ)^3*(k:ℝ)^2≤1/10000:=by
    calc q*(d:ℝ)^3*(k:ℝ)^2≤Q*(d:ℝ)^3*(k:ℝ)^2:=by gcongr;exact hq.2
      _≤1/10000:=hSmall
  have hRad (q:J):radius q.val∈Ioo (0:ℝ) 1:=radius_in _ q.2.1
    (tiny_products hd hk q.2.1 (hSmall' q q.2)).1
  let t:J→Ico (0:ℝ) 1:=fun q=>⟨radius q.val,⟨(hRad q).1.le,(hRad q).2⟩⟩
  have hTc:Continuous t:=by
    apply Continuous.subtype_mk
    apply Continuous.div (continuous_const.sub continuous_subtype_val) (continuous_const.add continuous_subtype_val)
    intro q
    change 1+q.val≠0
    have hP:q.val>0:=q.2.1
    linarith
  let X:J→ℝ:=fun q=>markLift hd (q:=1) one_pos θ (t q) 0
  have hX:Continuous X:=(markLift_continuous hd (q:=1) one_pos θ 0).comp hTc
  let y:J→ℂ:=fun q=>phaseAngle (X q)
  have hyC:Continuous y:=by
    apply Continuous.comp (g:=phaseAngle) _ hX
    unfold phaseAngle;fun_prop
  have hyN (q:J):‖y q‖=1:=norm_phaseAngle _
  have hyFix (q:J):diskPhase d ξ (radius q.val) (y q)=y q:=by
    have he:=markLift_eq hd (q:=1) one_pos θ (t q) 0
    rw [displacement,Function.iterate_one,Int.cast_zero,sub_eq_zero] at he
    change liftReturn d θ (t q) (X q)=X q at he
    have hh:=liftReturn_phase θ (hRad q).1.le (hRad q).2 (by omega:0<d) (X q)
    change phaseAngle (liftReturn d θ (t q) (X q))=
      phaseAngle θ*GeneralMultibrot.UnboundedComplexTransfer.complexReturn d (radius q.val:ℂ) (X q |> phaseAngle) at hh
    rw [he,hθ] at hh
    exact hh.symm
  let z:J→ℂ:=fun q=>cutArg d ξ q.val (y q)
  have hzC:Continuous z:=by
    have hA:Continuous (fun q:J=>ξ⁻¹*y q):=continuous_const.mul hyC
    have hT':Continuous (fun q:J=>((radius q.val^d:ℝ):ℂ)):=
      continuous_ofReal.comp ((continuous_subtype_val.comp hTc).pow d)
    change Continuous fun q:J=> (((radius q.val^d:ℝ):ℂ)-ξ⁻¹*y q)/
      (1-((radius q.val^d:ℝ):ℂ)*(ξ⁻¹*y q))
    apply (hT'.sub hA).div (continuous_const.sub (hT'.mul hA))
    intro q
    have hT : ‖((radius q.val^d:ℝ):ℂ)‖<1:=by
      rw [norm_real,Real.norm_of_nonneg (pow_nonneg (hRad q).1.le _)]
      exact pow_lt_one₀ (hRad q).1.le (hRad q).2 (by omega)
    apply norm_ne_prod_one hT
    rw [norm_mul,norm_inv,hξN,inv_one,hyN,one_mul]
  let el:J→ℂ:=fun q=>cutRoot d (z q)
  have hGeo (q:J):=
    actual_cut_geometry hd hk hξ q.2.1 (hSmall' _ q.2) (hyN q) (hyFix q)
  have hSlit (q:J):z q∈slitPlane:=(hGeo q).2.2.1
  have helC:Continuous el:=by
    apply continuous_iff_continuousAt.2
    intro q
    have ha:= (continuousAt_arg (hSlit q)).comp hzC.continuousAt
    have hC:ContinuousAt (fun q:J=>(Complex.arg (z q)/(d:ℝ):ℝ)) q:=ha.div_const _
    exact Complex.continuous_exp.continuousAt.comp ((continuous_ofReal.continuousAt.comp hC).mul continuousAt_const)
  let e:ℝ→ℂ:=fun q=>if h:q∈J then el ⟨q,h⟩ else 1
  have heq(q:ℝ)(hq:q∈J):e q=el ⟨q,hq⟩:=by simp [e,hq]
  have heC:ContinuousOn e J:=by
    apply continuousOn_iff_continuous_restrict.2
    exact helC.congr (fun q=>by simp [e,q.2])
  have hq0:J∈𝓝[>] (0:ℝ):=Ioc_mem_nhdsGT hQ
  have heLim:Tendsto e (𝓝[>] (0:ℝ)) (𝓝 (1:ℂ)):=by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hQ0 : (0:ℝ)<2*(d:ℝ)*(k:ℝ):=by positivity
    have hsmall:∀ᶠ q:ℝ in 𝓝[>] (0:ℝ),q∈Ioo 0 (ε/(2*(d:ℝ)*(k:ℝ))):=Ioo_mem_nhdsGT (div_pos hε hQ0)
    filter_upwards [hq0,hsmall] with q hq hq'
    rw [dist_eq_norm,heq q hq]
    have hBound : ‖el ⟨q,hq⟩-1‖≤2*(d:ℝ)*(k:ℝ)*q:=(hGeo ⟨q,hq⟩).2.2.2.2.1
    exact hBound.trans_lt (by rw [mul_comm];exact (lt_div_iff₀ hQ0).1 hq'.2)
  refine ⟨e,heC,heLim,?_⟩
  intro q hq
  rw [heq q hq]
  exact ⟨(hGeo ⟨q,hq⟩).2.2.2.1,(hGeo ⟨q,hq⟩).2.2.2.2.2.1,
    (hGeo ⟨q,hq⟩).2.2.2.2.1,(hGeo ⟨q,hq⟩).2.2.2.2.2.2.2⟩

theorem actual_continuous_negative_cut {d k:ℕ} (hd:2≤d) (hk:2≤k) {ξ:ℂ}
    (hξ:IsPrimitiveRoot ξ k) {Q:ℝ} (hQ:0<Q)
    (hSmall:Q*(d:ℝ)^3*(k:ℝ)^2≤1/10000):
    ∃ e:ℝ→ℂ,ContinuousOn e (Ioc 0 Q) ∧ Tendsto e (𝓝[>] 0) (𝓝 1) ∧
      ∀ q∈Ioc 0 Q,‖e q‖=1 ∧ ‖e q-1‖≤δd d/8 ∧
        (∀ u:ℂ,‖u‖=1→(∃ m:ℕ,0<m∧(diskPhase d ξ (radius q))^[m] u=u)→
          (diskPhase d ξ (radius q))^[k] u≠u→stageChi q u≠e q) := by
  obtain ⟨e,hC,hL,h⟩:=actual_continuous_negative_cut_strong hd hk hξ hQ hSmall
  exact ⟨e,hC,hL,fun q hq=>⟨(h q hq).1,(h q hq).2.1,(h q hq).2.2.2⟩⟩

end
end GeneralMultibrot.SatelliteContinuousFarCut
