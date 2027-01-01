/- The actual physical interpolation tends uniformly to identity
on the entire plane, including the inverse joint convergence.
Its compact supported displacement is analytic in the Banach
input; outside the literal support it is identity. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveJointCompactHolomorphic
public import GeneralMultibrot.ActualPrimitiveStrongPrincipalJoint
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.ActualPrimitiveJointCompactHolomorphic
open GeneralMultibrot.ActualPrimitiveStrongPrincipalJoint
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
namespace GeneralMultibrot.ActualPrimitivePhysicalInterpolationJoint
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]

theorem actual_physical_interpolation_joint
    {P:Set E}{p₀:E}(hP:IsOpen P)(hp₀:p₀∈P)
    {C W:Set ℂ}(hC:IsCompact C)(hW:IsOpen W)(hCW:C⊆W)
    {M:E × ℂ→ℂ}(hM:AnalyticOnNhd ℂ M (P×ˢW))
    (hId:∀z∈W,M (p₀,z)=z)
    {χ:ℂ→ℝ}(hχ:∀z,χ z∈Icc (0:ℝ) 1)(hχ0:∀z∉C,χ z=0)
    {p:ℕ→E}(hp:∀j,p j∈P)(hLim:Tendsto p atTop (𝓝 p₀))
    {Φ:ℕ→ℂ≃ₜℂ}(hΦ:∀j z,Φ j z=z+χ z • (M (p j,z)-z)):
    TendstoUniformly (fun j=>⇑(Φ j)) id atTop∧
      (∀z,Joint (fun j=>⇑(Φ j)) id z)∧
      ∀z,Joint (fun j=>⇑(Φ j).symm) id z:=by
  letI:CompactSpace C:=isCompact_iff_compactSpace.1 hC
  let M₀(q:E × ℂ):ℂ:=M q-q.2
  have hM₀:AnalyticOnNhd ℂ M₀ (P×ˢW):=fun q hq=>(hM q hq).sub analyticAt_snd
  obtain ⟨v,hv,hvEq⟩:=actual_joint_holomorphic_compact_family hP hW hC hCW hM₀
  have hv0:v p₀=0:=by
    ext z
    rw[hvEq p₀ hp₀ z]
    simp[M₀,hId _ (hCW z.2)]
  have hV:Tendsto (fun j=>‖v (p j)‖) atTop (𝓝 0):=by
    simpa [hv0] using (((hv.differentiableAt (hP.mem_nhds hp₀)).continuousAt.tendsto.comp hLim).norm)
  have hBound:∀j z,‖Φ j z-z‖≤‖v (p j)‖:=by
    intro j z
    by_cases hz:z∈C
    · have hzEq:Φ j z-z=χ z • (M (p j,z)-z):=by rw[hΦ];abel
      rw[hzEq,norm_smul]
      have hχn:‖χ z‖≤1:=by rw[Real.norm_eq_abs,abs_of_nonneg (hχ z).1];exact (hχ z).2
      have hvz:‖M (p j,z)-z‖≤‖v (p j)‖:=by
        rw[←show v (p j) ⟨z,hz⟩=M (p j,z)-z from hvEq (p j) (hp j) ⟨z,hz⟩]
        exact (v (p j)).norm_coe_le_norm _
      simpa using mul_le_mul hχn hvz (norm_nonneg _) (by norm_num:0≤(1:ℝ))
    · rw[hΦ,hχ0 z hz,zero_smul,add_zero,sub_self,norm_zero]
      exact norm_nonneg _
  have hUniform:TendstoUniformly (fun j=>⇑(Φ j)) id atTop:=by
    apply Metric.tendstoUniformly_iff.2
    intro ε hε
    filter_upwards[hV.eventually_mem (Iio_mem_nhds hε)] with j hj
    intro z
    rw[dist_comm,dist_eq_norm]
    exact (hBound j z).trans_lt hj
  exact ⟨hUniform,actual_uniform_homeomorph_joint_inverse
    (E₀:=Homeomorph.refl ℂ) hUniform⟩

end GeneralMultibrot.ActualPrimitivePhysicalInterpolationJoint
