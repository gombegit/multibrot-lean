/- Actual smooth physical interpolation of the common matching
H, with a fixed scalar cutoff and exact holomorphic L∞ seed
coefficient on its compact collar. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveJointCompactHolomorphic
public import GeneralMultibrot.ActualPrimitivePowerCutoff
public import GeneralMultibrot.SmoothLocalPatch
public import GeneralMultibrot.TauCeti.Analysis.Complex.Wirtinger.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function TauCeti
open GeneralMultibrot.ActualPrimitiveAnalyticBeltramiInterpolation
open GeneralMultibrot.ActualPrimitiveJointCompactHolomorphic
open GeneralMultibrot.ActualPrimitivePowerCutoff
namespace GeneralMultibrot.ActualPrimitiveAnalyticPhysicalInterpolation
set_option autoImplicit false
set_option maxHeartbeats 5000000
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]

/-- Nonrotational compact cutoff: degree one of the already proved
power-cutoff theorem, with the actual physical coordinate left fixed. -/
theorem actual_identity_cutoff {K V W:Set ℂ}
    (hK:IsCompact K)(hV:IsOpen V)(hW:IsOpen W)(hKV:K⊆V)
    (hVC:IsCompact (closure V))(hVW:closure V⊆W):
    ∃χ:ℂ→ℝ,∃B:ℝ,1≤B∧ContDiff ℝ 1 χ∧
     (∀z,χ z∈Icc (0:ℝ) 1)∧(∀z∈K,χ z=1)∧(∀z∉closure V,χ z=0)∧
     (∀h:ℂ→ℂ,DifferentiableOn ℂ h W→ContDiff ℝ 1 (fun z=>χ z • h z)∧
         (∀z∈K,χ z • h z=h z)∧(∀z∉closure V,χ z • h z=0)∧
         ∀{ε:ℝ},0≤ε→
          (∀z∈closure V,‖h z‖≤ε∧‖fderiv ℝ h z‖≤ε)→
          ∀z,‖fderiv ℝ (fun w=>χ w • h w) z‖≤B*ε):=by
  have h:=actual_power_cutoff (d:=1) (by norm_num) hK hV hW
    (by simpa only[pow_one,image_id'] using hKV) hVC hVW
  dsimp only at h
  simp only[pow_one,preimage_id'] at h
  obtain ⟨_,χ,B,hB,hχ,hχI,hχK,hχ0,hχR,hCut⟩:=h
  exact ⟨χ,B,hB,hχ,hχI,hχK,hχ0,hCut⟩

theorem actual_analytic_physical_interpolation
    {P:Set E}{p₀:E}(hP:IsOpen P)(hp₀:p₀∈P)
    {K V W:Set ℂ}(hK:IsCompact K)(hV:IsOpen V)(hW:IsOpen W)
    (hKV:K⊆V)(hVC:IsCompact (closure V))(hVW:closure V⊆W)
    {H:E × ℂ→ℂ}(hH:AnalyticOnNhd ℂ H (P×ˢW))
    (hId:∀z∈W,H (p₀,z)=z):
    letI:CompactSpace (closure V):=isCompact_iff_compactSpace.1 hVC
    ∃ε>0,∃χ:ℂ→ℝ,∃Φ:E→ℂ→ℂ,∃μ:E→C(closure V,ℂ),
      ball p₀ ε⊆P ∧ ContDiff ℝ 1 χ ∧
      DifferentiableOn ℂ μ (ball p₀ ε) ∧
      ∀p∈ball p₀ ε,‖μ p‖≤1/3 ∧
        ContDiff ℝ 1 (Φ p) ∧ IsHomeomorph (Φ p) ∧
        (∀z:ℂ,Φ p z=z+χ z •(H (p,z)-z))∧
        (∀z∈K,Φ p z=H (p,z))∧
        (∀z∉closure V,Φ p z=z)∧
        (∀z:closure V,μ p z=conjWirtingerDeriv (Φ p) z 1 /
          wirtingerDeriv (Φ p) z 1)∧
        (∀z∉closure V,conjWirtingerDeriv (Φ p) z 1=0):=by
  letI:CompactSpace (closure V):=isCompact_iff_compactSpace.1 hVC
  obtain ⟨χ,B,hB,hχ,hχI,hχK,hχ0,hCut⟩:=actual_identity_cutoff hK hV hW hKV hVC hVW
  let D(q:E × ℂ):ℂ:=H q-q.2
  have hD:AnalyticOnNhd ℂ D (P×ˢW):=fun q hq=>
    (hH q hq).sub analyticAt_snd
  obtain ⟨u,hu,huEq⟩:=actual_joint_holomorphic_compact_family hP hW hVC hVW hD
  obtain ⟨uz,huz,huzEq⟩:=actual_joint_holomorphic_compact_spatial_derivative hP hW hVC hVW hD
  have hu0:u p₀=0:=by ext z;rw[huEq p₀ hp₀ z];simp[D,hId _ (hVW z.2)]
  have huz0:uz p₀=0:=by
    ext z
    rw[huzEq p₀ hp₀ z]
    have he:(fun w:ℂ=>D (p₀,w))=ᶠ[𝓝 (z:ℂ)] (fun _=>0):=by
      filter_upwards[hW.mem_nhds (hVW z.2)] with w hw
      simp[D,hId w hw]
    rw[he.deriv_eq,deriv_const];rfl
  let c(z:ℂ):ℂ:=↑(χ z)
  have hc:ContDiff ℝ 1 c:=Complex.ofRealCLM.contDiff.comp hχ
  let η:C(closure V,ℂ):=⟨fun z=>c z,hc.continuous.comp continuous_subtypeVal⟩
  let ηz:C(closure V,ℂ):=⟨fun z=>wirtingerDeriv c z 1,by
    apply continuous_iff_continuousAt.2
    intro z
    exact (hc.contDiffAt.wirtingerDeriv_apply (m:=0) (by simp) (1:ℂ)).continuousAt.comp continuous_subtypeVal.continuousAt⟩
  let ηbar:C(closure V,ℂ):=⟨fun z=>conjWirtingerDeriv c z 1,
    (hc.continuous_conjWirtingerDeriv_apply (1:ℂ)).comp continuous_subtypeVal⟩
  let M:ℝ:=B+‖η‖+‖ηz‖+‖ηbar‖+1
  have hM:0<M:=by dsimp[M];linarith[norm_nonneg η,norm_nonneg ηz,norm_nonneg ηbar]
  let t:ℝ:=1/(8*M)
  have ht:0<t:=by dsimp[t];positivity
  have hMt:M*t=1/8:=by dsimp[t];field_simp
  have huEv:∀ᶠ p in 𝓝 p₀,‖u p‖<t:=
    ((hu.differentiableAt (hP.mem_nhds hp₀)).continuousAt.norm.tendsto.eventually_mem
      (Iio_mem_nhds (by rwa[hu0,norm_zero])))
  have huzEv:∀ᶠ p in 𝓝 p₀,‖uz p‖<t:=
    ((huz.differentiableAt (hP.mem_nhds hp₀)).continuousAt.norm.tendsto.eventually_mem
      (Iio_mem_nhds (by rwa[huz0,norm_zero])))
  obtain ⟨ε,hε,hεP⟩:=Metric.mem_nhds_iff.1
    (inter_mem (hP.mem_nhds hp₀) (inter_mem huEv huzEv))
  have hPP:ball p₀ ε⊆P:=fun p hp=>(hεP hp).1
  have hsmall:∀p∈ball p₀ ε,‖u p‖≤t∧‖uz p‖≤t:=
    fun p hp=>⟨(hεP hp).2.1.le,(hεP hp).2.2.le⟩
  obtain ⟨μ,hμ,hμB⟩:=actual_holomorphic_collar_interpolation_coeff η ηz ηbar u uz
    (hu.mono hPP) (huz.mono hPP) (s:=1/4) (t:=1/4)
    (by norm_num) (by norm_num) (by norm_num)
    (fun p hp=>by
      have h1:=norm_add_le (ηz*u p) (η*uz p)
      have h2:=norm_mul_le ηz (u p)
      have h3:=norm_mul_le η (uz p)
      have h4:=mul_le_mul_of_nonneg_left (hsmall p hp).1 (norm_nonneg ηz)
      have h5:=mul_le_mul_of_nonneg_left (hsmall p hp).2 (norm_nonneg η)
      have h6:‖ηz‖+‖η‖≤M:=by dsimp[M];linarith[norm_nonneg ηbar]
      have h7:=mul_le_mul_of_nonneg_right h6 ht.le
      rw[add_mul,hMt] at h7;linarith)
    (fun p hp=>by
      have h1:=norm_mul_le ηbar (u p)
      have h2:=mul_le_mul_of_nonneg_left (hsmall p hp).1 (norm_nonneg ηbar)
      have h3:‖ηbar‖≤M:=by dsimp[M];linarith[norm_nonneg η,norm_nonneg ηz]
      have h4:=mul_le_mul_of_nonneg_right h3 ht.le
      rw[hMt] at h4;linarith)
  let Φ(p:E)(z:ℂ):ℂ:=z+χ z • D (p,z)
  refine ⟨ε,hε,χ,Φ,μ,hPP,hχ,hμ,?_⟩
  intro p hp
  have hpP:=hPP hp
  let g(z:ℂ):ℂ:=D (p,z)
  have hg:DifferentiableOn ℂ g W:=by
    intro z hz
    exact ((hD (p,z) ⟨hpP,hz⟩).comp (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt
  obtain ⟨hqC,hqK,hq0,hqB⟩:=hCut g hg
  have hVal:∀z∈closure V,‖g z‖≤t∧‖fderiv ℝ g z‖≤t:=by
    intro z hz
    have h1:‖g z‖≤‖u p‖:=by
      have hu' : u p ⟨z,hz⟩ = g z := huEq p hpP ⟨z,hz⟩
      rw [←hu']
      exact (u p).norm_coe_le_norm _
    have h2:‖fderiv ℝ g z‖≤‖uz p‖:=by
      have hgD:HasDerivAt g (deriv g z) z:=
        (hg.differentiableAt (hW.mem_nhds (hVW hz))).hasDerivAt
      rw[(hgD.hasFDerivAt.restrictScalars ℝ).fderiv,ContinuousLinearMap.norm_restrictScalars,
        ←hgD.hasFDerivAt.fderiv,←norm_deriv_eq_norm_fderiv,←huzEq p hpP ⟨z,hz⟩]
      exact (uz p).norm_coe_le_norm _
    exact ⟨h1.trans (hsmall p hp).1,h2.trans (hsmall p hp).2⟩
  have hQ:∀z,‖fderiv ℝ (fun w=>χ w • g w) z‖≤1/4:=by
    intro z
    have hBM:B≤M:=by dsimp[M];linarith[norm_nonneg η,norm_nonneg ηz,norm_nonneg ηbar]
    have hBt:=mul_le_mul_of_nonneg_right hBM ht.le
    exact (hqB ht.le hVal z).trans (by rw[hMt] at hBt;linarith)
  have hΦC:ContDiff ℝ 1 (Φ p):=contDiff_id.add hqC
  have hΦH:IsHomeomorph (Φ p):=
    GeneralMultibrot.SmoothLocalPatch.smallPerturbation_isHomeomorph hqC hQ
  have hμn:‖μ p‖≤1/3:=(hμB p hp).1.trans (by norm_num)
  refine ⟨hμn,hΦC,hΦH,fun z=>rfl,?_,?_,?_,?_⟩
  · intro z hz;change z+χ z • g z=H (p,z);rw[hqK z hz];dsimp[g,D];ring
  · intro z hz;change z+χ z • g z=z;rw[hq0 z hz,add_zero]
  · intro z
    have hzW:=hVW z.2
    have hgD:=hg.differentiableAt (hW.mem_nhds hzW)
    have hcD:=hc.differentiable (by norm_num) z
    have hcDg : DifferentiableAt ℝ (fun w => c w • g w) (z:ℂ) := hcD.smul (hgD.restrictScalars ℝ)
    have hΦEq:Φ p=(id:ℂ→ℂ)+(fun w=>c w • g w):=by ext w; simp[Φ,c,g,Complex.real_smul,smul_eq_mul]
    have hcz:wirtingerDeriv g z 1=deriv g z:=by rw [hgD.wirtingerDeriv_eq_fderiv]; rfl
    have hcb:conjWirtingerDeriv g z 1=0:=by rw[hgD.conjWirtingerDeriv_eq_zero];rfl
    have hdW:wirtingerDeriv (Φ p) z 1=1+ηz z*u p z+η z*uz p z:=by
      rw[hΦEq,wirtingerDeriv_add differentiableAt_id hcDg]
      rw[_root_.add_apply,wirtingerDeriv_id,ContinuousLinearMap.id_apply,
        wirtingerDeriv_smul_apply hcD (hgD.restrictScalars ℝ),hcz,huEq p hpP z,huzEq p hpP z]
      simp[η,ηz,g,smul_eq_mul];ring
    have hdB:conjWirtingerDeriv (Φ p) z 1=ηbar z*u p z:=by
      rw[hΦEq,conjWirtingerDeriv_add differentiableAt_id hcDg]
      rw[_root_.add_apply,conjWirtingerDeriv_id,zero_apply,zero_add,
        conjWirtingerDeriv_smul_apply hcD (hgD.restrictScalars ℝ),hcb,huEq p hpP z]
      simp[ηbar,g,smul_eq_mul]
    rw[hdW,hdB]
    exact (hμB p hp).2.2 z
  · intro z hz
    have he:Φ p=ᶠ[𝓝 z] id:=by
      filter_upwards[hVC.isClosed.isOpen_compl.mem_nhds hz] with w hw
      change w+χ w • g w=w;rw[hq0 w hw,add_zero]
    rw[he.conjWirtingerDeriv_eq,conjWirtingerDeriv_id];rfl

end GeneralMultibrot.ActualPrimitiveAnalyticPhysicalInterpolation
