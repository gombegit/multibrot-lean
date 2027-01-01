/- SPDX-License-Identifier: Apache-2.0
Actual finite-real local access closure agrees with the moving
physical closed-disk boundary mark, by unique physical limit. The
root itself never requires a Jordan boundary chart. -/
module
public import GeneralMultibrot.SatelliteFixedClosedChart
public import GeneralMultibrot.SatelliteActualPairRayFollow
public import GeneralMultibrot.ActualRootArmMix

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.SatelliteTwoCoords GeneralMultibrot.SatelliteNormalizedHalfPlaneModel
open GeneralMultibrot.SatelliteNegativeMarkQuantitative GeneralMultibrot.SatelliteStageCMarkControls
open GeneralMultibrot.SatelliteBoundaryReturn GeneralMultibrot.SatelliteFixedClosedChart GeneralMultibrot.SatelliteHalfPlaneAccessDistinct
namespace GeneralMultibrot.SatelliteLocalEndpointChart
noncomputable section
set_option maxHeartbeats 1800000

theorem actual_local_endpoint_coordinate {q:ℝ}(hq:0<q)(hQ:q<1)
    {Φ Ψ:ℂ→ℂ}
    (hJ:GeneralMultibrot.ActualMotionQuasisymmetry.JordanChart Ψ)
    (hEq:EqOn Ψ (Φ∘toHalfPlane (radius q)) (ball 0 1))
    {x u:ℂ}(hu:‖u‖=1)(hux:x=Ψ u)
    {a:ℝ→ℂ}(ha:ContinuousOn a (Icc (0:ℝ) 1))
    (hA:∀ t∈Ico (0:ℝ) 1,a t∈Hp)(hR:(a 1).im=0)
    (hPhys:ContinuousOn (fun t=>if t<1 then Φ (a t) else x) (Icc (0:ℝ) 1)):
    u=fromHalfPlane (radius q) (a 1) ∧
      stageChi q u=SatelliteTwoCoords.chi (a 1) := by
  have ht:=radius_in q hq hQ
  let v:=a 1
  let w:=fromHalfPlane (radius q) v
  have hw:‖w‖=1:=fromHP_real_sphere _ hR
  have hwC:w∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.2 hw.le
  have hE:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),t∈Ico (0:ℝ) 1:=Ico_mem_nhdsLT zero_lt_one
  have haL:Tendsto a (𝓝[<] (1:ℝ)) (𝓝 v):=by
    have h:=(ha 1 (by norm_num)).mono Ioo_subset_Icc_self
    rwa [ContinuousWithinAt,nhdsWithin_Ioo_eq_nhdsLT zero_lt_one] at h
  have hFrom:ContinuousAt (fromHalfPlane (radius q)) v:=by
    have hDen:=fromHP_real_den (t:=radius q) hR
    unfold fromHalfPlane SatelliteTwoCoords.chi
    fun_prop (disch := exact hDen)
  have hT:Tendsto (fun t:ℝ=>fromHalfPlane (radius q) (a t)) (𝓝[<] (1:ℝ)) (𝓝 w):=hFrom.tendsto.comp haL
  have hWithin:Tendsto (fun t:ℝ=>fromHalfPlane (radius q) (a t)) (𝓝[<] (1:ℝ)) (𝓝[closedBall (0:ℂ) 1] w):=
    tendsto_nhdsWithin_iff.2 ⟨hT,hE.mono fun t ht' =>ball_subset_closedBall (width_from_half_maps ht.1.le ht.2 (hA t ht'))⟩
  have h1:Tendsto (fun t:ℝ=>Ψ (fromHalfPlane (radius q) (a t))) (𝓝[<] (1:ℝ)) (𝓝 (Ψ w)):=
    (hJ.cont w hwC).tendsto.comp hWithin
  have h2:Tendsto (fun t:ℝ=>Φ (a t)) (𝓝[<] (1:ℝ)) (𝓝 x):=by
    have h:=(hPhys 1 (by norm_num)).mono Ioo_subset_Icc_self
    rw [ContinuousWithinAt,nhdsWithin_Ioo_eq_nhdsLT zero_lt_one,if_neg (lt_irrefl _)] at h
    exact h.congr' (hE.mono fun t ht'=>by simp [ht'.2])
  have he:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),Ψ (fromHalfPlane (radius q) (a t))=Φ (a t):=by
    filter_upwards [hE] with t ht'
    have hv:=hA t ht'
    have hW:=width_from_half_maps ht.1.le ht.2 hv
    rw [hEq hW]
    change Φ (toHalfPlane (radius q) (fromHalfPlane (radius q) (a t)))=Φ (a t)
    rw [width_to_from ht.1.le ht.2 hv]
  have hEq':Ψ w=x:=tendsto_nhds_unique (h1.congr' he) h2
  have hUW:u=w:=hJ.inj (mem_closedBall_zero_iff.2 hu.le) hwC (hux.symm.trans hEq'.symm)
  refine ⟨hUW,?_⟩
  rw [hUW,stageChi_eq_coord hq]
  exact critical_ratio_fromHalfPlane ht.1.le ht.2 (real_add_I_ne hR) (fromHP_real_den hR)

/-- Exact endpoint field needed by the checked Side/Tail gluing. -/
theorem actual_local_endpoint_stop {q:ℝ}(hq:0<q)(hQ:q<1)
    {Φ Ψ:ℂ→ℂ}
    (hJ:GeneralMultibrot.ActualMotionQuasisymmetry.JordanChart Ψ)
    (hEq:EqOn Ψ (Φ∘toHalfPlane (radius q)) (ball 0 1))
    {x u:ℂ}(hu:‖u‖=1)(hux:x=Ψ u)
    {a:ℝ→ℂ}(ha:ContinuousOn a (Icc (0:ℝ) 1))
    (hA:∀ t∈Ico (0:ℝ) 1,a t∈Hp)(hR:(a 1).im=0)
    (hPhys:ContinuousOn (fun t=>if t<1 then Φ (a t) else x) (Icc (0:ℝ) 1)):
    Ψ (GeneralMultibrot.ActualMotionQuasisymmetry.chi q
      (GeneralMultibrot.ActualMotionQuasisymmetry.RootArmMix.cay (a 1)))=x := by
  have he:=(actual_local_endpoint_coordinate hq hQ hJ hEq hu hux ha hA hR hPhys).2
  change GeneralMultibrot.ActualMotionQuasisymmetry.chi q u=SatelliteTwoCoords.chi (a 1) at he
  change Ψ (GeneralMultibrot.ActualMotionQuasisymmetry.chi q (SatelliteTwoCoords.chi (a 1)))=x
  rw [←he,GeneralMultibrot.ActualMotionQuasisymmetry.chi_chi hq hQ.le hu.le,←hux]

lemma finite_real_slit {v:ℂ}(hv:v.im=0):
    -SatelliteTwoCoords.chi v∈slitPlane := by
  have hN:‖SatelliteTwoCoords.chi v‖=1:=mem_sphere_zero_iff_norm.1 (chi_real_sphere hv)
  rw [mem_slitPlane_iff]
  by_contra! he
  have hi:(SatelliteTwoCoords.chi v).im=0:=by simpa using he.2
  have hr:0≤(SatelliteTwoCoords.chi v).re:=by simpa using he.1
  have hs : normSq (SatelliteTwoCoords.chi v)=1:=by rw [normSq_eq_norm_sq,hN];norm_num
  rw [normSq_apply,hi,mul_zero,add_zero] at hs
  have hRe:(SatelliteTwoCoords.chi v).re=1:=by nlinarith
  have hEq:SatelliteTwoCoords.chi v=1:=by apply Complex.ext <;> simp [hRe,hi]
  exact chi_nonone (real_add_I_ne hv) hEq

lemma finite_real_slit_neighborhood {v:ℂ}(hv:v.im=0):
    ∃ ε>0,∀ z∈ball v ε,-SatelliteTwoCoords.chi z∈slitPlane := by
  have hC:ContinuousAt (fun z:ℂ=>-SatelliteTwoCoords.chi z) v:=by
    have hD:=real_add_I_ne hv
    unfold SatelliteTwoCoords.chi
    fun_prop (disch := exact hD)
  exact Metric.eventually_nhds_iff_ball.1 (hC.eventually (isOpen_slitPlane.mem_nhds (finite_real_slit hv)))

end
end GeneralMultibrot.SatelliteLocalEndpointChart
