/- Exact Ahlfors--Bers stability already proved in the ported library.
Both forward and inverse principal homeomorphisms converge jointly at
every point, not only on the exterior of the coefficient support.
SOURCE ONLY adapter; no new analytic stability hypothesis. -/
module
public import NoWanderingDomains.QC.MRMT.SmoothCase.Stability
public import GeneralMultibrot.ActualPrimitiveMatingJointLimits
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
namespace GeneralMultibrot.ActualPrimitiveStrongPrincipalJoint

theorem actual_uniform_homeomorph_joint_inverse
    {E:ℕ→ℂ≃ₜℂ}{E₀:ℂ≃ₜℂ}
    (hE:TendstoUniformly (fun j=>⇑(E j)) (⇑E₀) atTop):
    (∀z,Joint (fun j=>⇑(E j)) (⇑E₀) z)∧
      ∀z,Joint (fun j=>⇑(E j).symm) (⇑E₀.symm) z:=by
  constructor
  · intro z
    exact (actual_joint_iff_local E₀.continuous).1 hE.tendstoLocallyUniformly z
  · intro z
    let F (q : ℕ × ℂ) : ℂ :=E₀ ((E q.1).symm q.2)
    have hDist:Tendsto (fun q : ℕ × ℂ =>dist (F q) q.2) (atTop ×ˢ 𝓝 z) (𝓝 0):=by
      apply Metric.tendsto_nhds.2
      intro ε hε
      have hU:=Metric.tendstoUniformly_iff.1 hE ε hε
      filter_upwards[tendsto_fst.eventually hU] with q hq
      rw[Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
      have he:=hq ((E q.1).symm q.2)
      change dist (E₀ ((E q.1).symm q.2)) (E q.1 ((E q.1).symm q.2))<ε at he
      rwa[(E q.1).apply_symm_apply] at he
    have hF:Tendsto F (atTop ×ˢ 𝓝 z) (𝓝 z):=by
      apply Metric.tendsto_nhds.2
      intro ε hε
      filter_upwards[Metric.tendsto_nhds.1 hDist (ε/2) (half_pos hε),
        Metric.tendsto_nhds.1 (show Tendsto Prod.snd (atTop ×ˢ 𝓝 z) (𝓝 z) from tendsto_snd)
          (ε/2) (half_pos hε)] with q h1 h2
      rw[Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg] at h1
      exact (dist_triangle (F q) q.2 z).trans_lt (by linarith)
    have hFi:Tendsto (fun q : ℕ × ℂ =>E₀.symm (F q)) (atTop ×ˢ 𝓝 z) (𝓝 (E₀.symm z)):=
      E₀.symm.continuous.continuousAt.tendsto.comp hF
    exact hFi.congr fun q=>E₀.symm_apply_apply ((E q.1).symm q.2)

theorem actual_strong_principal_joint
    {E:ℕ→ℂ≃ₜℂ}{E₀:ℂ≃ₜℂ}{b:ℕ→BeltramiCoeff}{b₀:BeltramiCoeff}
    {R k:ℝ}(hk:0≤k)(hk1:k<1)(hB:∀j,(b j).normInf≤k)(hB₀:b₀.normInf≤k)
    (hSupp:∀j z,R<‖z‖→(b j).μ z=0)(hSupp₀:∀z,R<‖z‖→b₀.μ z=0)
    (hAE:∀ᵐ z:ℂ,Tendsto (fun j=>(b j).μ z) atTop (𝓝 (b₀.μ z)))
    (hE:∀j,IsPrincipalSolution (b j) (E j))(hE₀:IsPrincipalSolution b₀ E₀):
    TendstoUniformly (fun j=>⇑(E j)) (⇑E₀) atTop∧
      (∀z,Joint (fun j=>⇑(E j)) (⇑E₀) z)∧
      ∀z,Joint (fun j=>⇑(E j).symm) (⇑E₀.symm) z:=by
  have hBound (b':BeltramiCoeff)(hb:b'.normInf≤k):
      eLpNormEssSup b'.μ volume≤ENNReal.ofReal k:=by
    rw[←ENNReal.ofReal_toReal (ne_top_of_lt b'.bound)]
    exact ENNReal.ofReal_le_ofReal hb
  have hU:=isPrincipalSolution_tendstoUniformly_of_ae_tendsto hk hk1
    (fun j=>hBound (b j) (hB j)) (hBound b₀ hB₀) hSupp hSupp₀ hAE hE hE₀
  exact ⟨hU,actual_uniform_homeomorph_joint_inverse hU⟩
end GeneralMultibrot.ActualPrimitiveStrongPrincipalJoint
