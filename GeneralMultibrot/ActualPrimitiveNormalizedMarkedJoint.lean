/- Forward and inverse joint limits of the literal critical-anchored
d-jet normalized chart: principal joint convergence and analytic
scale convergence suffice. No compactness beyond the already
constructed same family. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMatingJointLimits
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
namespace GeneralMultibrot.ActualPrimitiveNormalizedMarkedJoint
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem actual_normalized_marked_joint
    {H:ℂ≃ₜℂ}(hH0:H 0=0){D J:ℕ→ℂ≃ₜℂ}{u:ℕ→ℂ}
    (hD:∀z,Joint (fun j=>⇑(D j)) id z)
    (hDi:∀z,Joint (fun j=>⇑(D j).symm) id z)
    (hu:Tendsto u atTop (𝓝 1))(hUn:∀j,u j≠0)
    (hJ:∀j z,J j z=u j*(D j (H z)-D j (H 0))):
    (∀z,Joint (fun j=>⇑(J j)) H z)∧
      ∀z,Joint (fun j=>⇑(J j).symm) H.symm z:=by
  have hAnchor:Tendsto (fun j=>D j (H 0)) atTop (𝓝 0):=by
    simpa [hH0] using (hD (H 0)).pt
  constructor
  · intro z
    have hInput:Tendsto (fun q:ℕ × ℂ=>H q.2) (atTop×ˢ𝓝 z) (𝓝 (H z)):=
      H.continuous.continuousAt.tendsto.comp tendsto_snd
    have hd:=(hD (H z)).at tendsto_fst hInput
    have he:=((hu.comp tendsto_fst).mul (hd.sub (hAnchor.comp tendsto_fst)))
    have he':Tendsto (fun q:ℕ × ℂ=>u q.1*(D q.1 (H q.2)-D q.1 (H 0)))
        (atTop×ˢ𝓝 z) (𝓝 (H z)):=by simpa using he
    exact he'.congr fun q=>(hJ q.1 q.2).symm
  · intro z
    have hEq:∀j w,(J j).symm w=H.symm ((D j).symm (D j (H 0)+(u j)⁻¹*w)):=by
      intro j w
      apply (J j).injective
      rw[(J j).apply_symm_apply,hJ,H.apply_symm_apply,(D j).apply_symm_apply,
        add_sub_cancel_left,←mul_assoc,mul_inv_cancel₀ (hUn j),one_mul]
    have hUi:Tendsto (fun j=>(u j)⁻¹) atTop (𝓝 1):=by
      simpa using hu.inv₀ (by norm_num: (1:ℂ)≠0)
    have hInput:Tendsto (fun q:ℕ × ℂ=>D q.1 (H 0)+(u q.1)⁻¹*q.2)
        (atTop×ˢ𝓝 z) (𝓝 z):=by
      simpa using (hAnchor.comp tendsto_fst).add ((hUi.comp tendsto_fst).mul
        (show Tendsto Prod.snd (atTop×ˢ𝓝 z) (𝓝 z) from tendsto_snd))
    have h:=H.symm.continuous.continuousAt.tendsto.comp ((hDi z).at tendsto_fst hInput)
    exact h.congr fun q=>(hEq q.1 q.2).symm
end GeneralMultibrot.ActualPrimitiveNormalizedMarkedJoint
