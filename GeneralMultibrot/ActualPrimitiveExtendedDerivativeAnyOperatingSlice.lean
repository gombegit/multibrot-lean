/- A scalar derivative factoring through the next smaller Green
cap is detected on every bounded common physical operating slice
containing the middle cap. This follows only from the actual
extended direction approximation, not density of arbitrary Tan.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMatedCapExtendedDirection
@[expose] public section
noncomputable section
open Set Filter Topology Complex
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatedCapExtendedDirection
namespace GeneralMultibrot.ActualPrimitiveExtendedDerivativeAnyOperatingSlice
set_option autoImplicit false

theorem actual_extended_derivative_any_operating_slice
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    (H:ℂ≃ₜℂ)(hH0:H 0=0){e t:ℝ}(he:0<e)(het:e<t)
    {L:Tan d (cap d y H t)→L[ℂ]ℂ}(hL:L≠0)
    (hFactor:∃α:Tan d (cap d y H e)→L[ℂ]ℂ,
      L=α.comp (tanRestrict (fun z hz=>hz.trans het))):
    ∀{Z:Set ℂ},Bornology.IsBounded Z→∀hTZ:cap d y H t⊆Z,L.comp (tanRestrict hTZ)≠0:=by
  intro Z hZ hTZ hz
  obtain ⟨α,hα⟩:=hFactor
  have hET:cap d y H e ⊆ cap d y H t:=fun z hz=>(show matedGreen d y H z < e from hz).trans het
  let ρ:=tanRestrict (d:=d) hET
  let i:=tanRestrict (d:=d) hTZ
  let r:=tanRestrict (d:=d) (hET.trans hTZ)
  have hComp:ρ.comp i=r:=tanRestrict_comp hET hTZ
  have hZero:closure (range r)⊆{z|α z=0}:=by
    apply closure_minimal
    · rintro _ ⟨u,rfl⟩
      have h:=congrFun (congrArg DFunLike.coe hz) u
      have he:r u=ρ (i u):=congrFun (congrArg DFunLike.coe hComp.symm) u
      rw[hα] at h
      rw[he]
      exact h
    · exact isClosed_eq α.continuous continuous_const
  apply hL
  ext v
  rw[hα]
  exact hZero (actual_mated_cap_restricted_direction hd hy H hH0 he het hZ
    (fun z hz=>hTZ (hz.trans het)) v)

end GeneralMultibrot.ActualPrimitiveExtendedDerivativeAnyOperatingSlice
