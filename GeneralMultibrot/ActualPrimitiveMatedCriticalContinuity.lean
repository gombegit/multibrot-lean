/- Locate the actual transported critical point using the recovered
holomorphic return, not parameter holomorphy of the interior MRMT
solution. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveInteriorCriticalAnchor
public import GeneralMultibrot.ActualPrimitiveMatedJetNormalization
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Rouche
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.LocalDegree
public import GeneralMultibrot.RigidityGlobalTransfer
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open TauCeti GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveInteriorCriticalAnchor
open GeneralMultibrot.ActualPrimitiveMatedJetNormalization
namespace GeneralMultibrot.ActualPrimitiveMatedCriticalContinuity
set_option autoImplicit false
set_option maxHeartbeats 6000000
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]

theorem actual_conjugate_unique_critical {d:ℕ}(hd:2≤d)(c:ℂ)(H:ℂ≃ₜℂ)
    {z:ℂ}(hA:AnalyticAt ℂ (conjugateIter d c H) z)
    (hz:deriv (conjugateIter d c H) z=0):z=H 0:=by
  by_contra hne
  have hw:H.symm z≠0:=fun he=>hne (by rw[←he,H.apply_symm_apply])
  have hp:AnalyticAt ℂ (criticalIter d c) (H.symm z):=by
    exact (analyticAt_id.pow d).add analyticAt_const
  have hpd:deriv (criticalIter d c) (H.symm z)≠0:=by
    have h:=((hasDerivAt_id (H.symm z)).pow d).add_const c
    rw[show deriv (criticalIter d c) (H.symm z)=(d:ℂ)*(H.symm z)^(d-1) by
      simpa only [id_eq, mul_one] using! h.deriv]
    exact mul_ne_zero (by exact_mod_cast (by omega: d≠0)) (pow_ne_zero _ hw)
  obtain ⟨V,hV,hI⟩:=(TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hp).2 hpd
  have hN:H.symm ⁻¹' V∈𝓝 z:=H.symm.continuous.continuousAt.preimage_mem_nhds hV
  have hJ:InjOn (conjugateIter d c H) (H.symm ⁻¹' V):=by
    intro x hx y hy he
    apply H.symm.injective
    exact hI hx hy (H.injective he)
  exact ((TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hA).1 ⟨_,hN,hJ⟩) hz


/-- Exact degree-d jet at an unnormalized actual transported point.
Translation is by the actual H 0, not an independently chosen mark. -/
theorem actual_conjugate_marked_derivatives {d:ℕ}(hd:2≤d)(c:ℂ)(H:ℂ≃ₜℂ)
    (hA:AnalyticAt ℂ (conjugateIter d c H) (H 0)):
    (∀i:ℕ,0 < i → i<d→iteratedDeriv i (conjugateIter d c H) (H 0)=0)∧
      iteratedDeriv d (conjugateIter d c H) (H 0)≠0:=by
  let F:=conjugateIter d c H
  let T:=H.trans (Homeomorph.addRight (-H 0))
  have hT:T 0=0:=by simp[T]
  have hTapp(w:ℂ):T w=H w-H 0:=by simp[T,sub_eq_add_neg]
  have hTinv(z:ℂ):T.symm z=H.symm (H 0+z):=by
    apply T.injective
    rw[T.apply_symm_apply,hTapp,H.apply_symm_apply]
    ring
  have hEq:conjugateIter d c T=(fun z=>-H 0+F (H 0+z)):=by
    funext z
    simp only[conjugateIter,hTapp,hTinv,F]
    ring
  have hS:AnalyticAt ℂ (fun z:ℂ=>H 0+z) 0:=analyticAt_const.add analyticAt_id
  have hFA:AnalyticAt ℂ F (H 0+0):=by simpa using hA
  have hTA:AnalyticAt ℂ (conjugateIter d c T) 0:=by
    rw[hEq]
    exact analyticAt_const.add (hFA.comp hS)
  obtain ⟨hL,hH⟩:=actual_mated_critical_derivatives hd T hT hTA
  have hD(i:ℕ)(hi:0 < i):iteratedDeriv i (conjugateIter d c T) 0=iteratedDeriv i F (H 0):=by
    rw[hEq,iteratedDeriv_const_add hi,iteratedDeriv_comp_const_add]
    simp only [add_zero]
  exact ⟨fun i hi hid=>(hD i hi).symm.trans (hL i hi hid),
    fun hz=>hH ((hD d (by omega)).trans hz)⟩

/-- A unique actual critical point cannot escape the recovered
inner disk: Rouché on every smaller test circle locates it there.
This yields continuity of the real marked anchor without assuming
continuity or analyticity of any interior principal value. -/
theorem actual_critical_continuity_from_recovered_joint
    {P:Set E} {W:Set ℂ}(hP:IsOpen P)(hW:IsOpen W)
    {F:E × ℂ→ℂ}(hF:AnalyticOnNhd ℂ F (P×ˢW))
    {p₀:E}(hp₀:p₀∈P){z₀:ℂ}(hz₀:z₀∈W)
    (a:E→ℂ)(ha₀:a p₀=z₀)
    (hZ:deriv (fun z=>F (p₀,z)) z₀=0)
    (hUnique:∀p∈P,∀z∈W,deriv (fun z=>F (p,z)) z=0→z=a p):
    ContinuousAt a p₀:=by
  let J:=spatialJet F 1
  have hJ:=actual_spatial_jet_analytic hF 1
  have hEq(p:E)(hp:p∈P)(z:ℂ)(hz:z∈W):J (p,z)=deriv (fun z=>F (p,z)) z:=by
    simpa[iteratedDeriv_one] using actual_spatial_jet_eq hW hF hp 1 z hz
  change Tendsto a (𝓝 p₀) (𝓝 (a p₀))
  rw[ha₀]
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨r₀,hr₀,hball⟩:=Metric.mem_nhds_iff.1 (hW.mem_nhds hz₀)
  let r:=min (ε/2) (r₀/2)
  have hr:0<r:=lt_min (half_pos hε) (half_pos hr₀)
  have hrε:r<ε:=(min_le_left _ _).trans_lt (by linarith)
  have hr₀':r<r₀:=(min_le_right _ _).trans_lt (by linarith)
  have hRW:closedBall z₀ r⊆W:=closedBall_subset_ball hr₀' |>.trans hball
  have hF0:AnalyticOnNhd ℂ (fun z=>J (p₀,z)) (closedBall z₀ r):=
    fun z hz=>(hJ (p₀,z) ⟨hp₀,hRW hz⟩).comp (analyticAt_const.prod analyticAt_id)
  have hNon:∀z∈sphere z₀ r,J (p₀,z)≠0:=by
    intro z hz hzero
    have he:=hUnique p₀ hp₀ z (hRW (sphere_subset_closedBall hz))
      ((hEq p₀ hp₀ z (hRW (sphere_subset_closedBall hz))).symm.trans hzero)
    exact ne_of_mem_sphere hz hr.ne' (he.trans ha₀)
  obtain ⟨δ,hδ,hBound⟩:=TauCeti.exists_pos_le_norm_of_mem_sphere
    (hF0.continuousOn.mono sphere_subset_closedBall) hNon
  have hNear:∀ᶠ p in 𝓝 p₀,∀z∈sphere z₀ r,‖J (p₀,z)-J (p,z)‖<δ:=by
    apply (isCompact_sphere z₀ r).eventually_forall_of_forall_eventually
    intro z hz
    have hC:ContinuousAt (fun q:E × ℂ=>J (p₀,q.2)-J q) (p₀,z):=
      ((hJ (p₀,z) ⟨hp₀,hRW (sphere_subset_closedBall hz)⟩).continuousAt.comp_of_eq
        (continuousAt_const.prodMk continuous_snd.continuousAt) rfl).sub
      (hJ (p₀,z) ⟨hp₀,hRW (sphere_subset_closedBall hz)⟩).continuousAt
    exact hC.norm.tendsto.eventually_mem (Iio_mem_nhds (by simpa using hδ))
  filter_upwards [hP.mem_nhds hp₀, hNear] with p hpP hpN
  have hp := And.intro hpP hpN
  have hFp:AnalyticOnNhd ℂ (fun z=>J (p,z)) (closedBall z₀ r):=
    fun z hz=>(hJ (p,z) ⟨hp.1,hRW hz⟩).comp (analyticAt_const.prod analyticAt_id)
  have hR:∀z∈sphere z₀ r,‖J (p₀,z)-J (p,z)‖<‖J (p₀,z)‖:=
    fun z hz=>(hp.2 z hz).trans_le (hBound z hz)
  obtain ⟨z,hz,hzero⟩:=(TauCeti.rouche_exists_eq_zero_iff hF0 hFp hR).1
    ⟨z₀,mem_ball_self hr,(hEq p₀ hp₀ z₀ hz₀).trans hZ⟩
  have he:=hUnique p hp.1 z (hRW (ball_subset_closedBall hz))
    ((hEq p hp.1 z (hRW (ball_subset_closedBall hz))).symm.trans hzero)
  rw[←he]
  exact hz.trans hrε
end GeneralMultibrot.ActualPrimitiveMatedCriticalContinuity
