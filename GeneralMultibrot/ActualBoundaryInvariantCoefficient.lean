/-
Private all-degree Multibrot primitive transverse theory: exact
boundary no-deformation for an arbitrary invariant coefficient on
the actual filled Julia set. Adapted from Kaarel Kurik,
mandelbrot-mlc, MLC/LyA.lean theorem rigid, fixed commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0.
Uses the existing genuine all-degree principal MRMT and normalized
polynomialization; no no-invariant-line-fields premise.
-/
module
public import GeneralMultibrot.RigidityNoWandering
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ComplexConjugate
open GeneralMultibrot.RigidityCoefficientSpread GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.RigidityGlobalTransfer GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.RigidityNoWandering GeneralMultibrot.RigidityBeltrami
namespace GeneralMultibrot.ActualBoundaryInvariantCoefficient
set_option maxHeartbeats 2300000

/-- Every actual invariant Beltrami coefficient supported on the
filled Julia set of a boundary unicritical parameter has principal
solution exactly the identity on the closed exterior. The conclusion
does NOT assert that the coefficient vanishes on the filled set. -/
theorem actual_boundary_invariant_coefficient_exterior_identity {d:ℕ}(hd:2≤d){c:ℂ}
    (hc:c∈frontier (multibrotSet d))(b:NoWanderingDomains.BeltramiCoeff)
    (hoff:∀z∉filledJuliaSet d c,b.μ z=0)
    (hinv:∀ᵐ z∂volume,b.μ (criticalIter d c z)*conj (dd d z)=b.μ z*dd d z):
    ∃E:ℂ≃ₜℂ,NoWanderingDomains.IsQCAnalytic E b∧
      (∀z∈closure ((filledJuliaSet d c)ᶜ),E z=z)∧E 0=0∧
      E '' filledJuliaSet d c=filledJuliaSet d c∧
      (∀z:ℂ,E (criticalIter d c z)=criticalIter d c (E z)):=by
  have hsupp:∀z:ℂ,1+‖c‖<‖z‖→b.μ z=0:=by
    intro z hz
    apply hoff
    intro h
    have hh:=filledJuliaSet_subset_closedBall hd c h
    rw[mem_closedBall,dist_zero_right] at hh
    linarith
  obtain ⟨r,F,hr,hinit,hinf,hparam,hprincipal,_,_⟩:=RigidityMRMT.exists_principal_QC_family b hsupp
  have hConjhol:∀t∈ball (0:ℂ) r,∀w:ℂ,w≠F t 0→DifferentiableAt ℂ (conjugateIter d c (F t)) w:=by
    intro t ht w hw
    obtain ⟨ht',hsol⟩:=hprincipal t ht
    have hInv:∀ᵐ z∂volume,(b.scale t ht').μ (criticalIter d c z)*conj ((d:ℂ)*z^(d-1))=
      (b.scale t ht').μ z*((d:ℂ)*z^(d-1)):=by
      filter_upwards [hinv] with z hz
      change (t*b.μ (criticalIter d c z))* conj (dd d z)=(t*b.μ z)*dd d z
      linear_combination t*hz
    exact (qc_invariant_conjugate_holomorphic hd hsol.isQCAnalytic hInv).differentiableAt
      (isClosed_singleton.isOpen_compl.mem_nhds hw)
  have h1r:(1:ℂ)∈ball 0 r:=by simpa using hr
  have hmotion:=principal_deformation_boundary_no_motion d hd hc (by linarith:0<r)
    F hinit hinf hConjhol hparam 1 h1r
  let E:=F 1
  have hEprincipal:NoWanderingDomains.IsQCAnalytic E b:=by
    obtain ⟨ht',hsol⟩:=hprincipal 1 h1r
    have he:b.scale 1 ht'=b:=by cases b;simp[NoWanderingDomains.BeltramiCoeff.scale]
    exact he ▸ hsol.isQCAnalytic
  let H:=centerHomeomorph E
  have hHhol:∀w:ℂ,w≠0→DifferentiableAt ℂ (conjugateIter d c H) w:=by
    intro w hw
    have hw':w+E 0≠E 0:=by intro he;exact hw (by linear_combination he)
    have hD:=hConjhol 1 h1r (w+E 0) hw'
    have hT:DifferentiableAt ℂ (fun u:ℂ=>u+E 0) w:=differentiableAt_id.add_const _
    have hC:=(hD.comp w hT).sub_const (E 0)
    have heq:conjugateIter d c H=(fun u=>conjugateIter d c E (u+E 0)-E 0):=
      funext (conjugateIter_centerHomeomorph d c E)
    rwa[heq]
  have hHnorm:=center_ratio_tendsto_one E (hinf 1 h1r)
  have hHself:∀z,H (criticalIter d c z)=criticalIter d c (H z):=by
    have h:=normalized_conjugacy d hd c H (centerHomeomorph_zero E) hHnorm hHhol
    have hHc:H c=c:=hmotion
    simpa only [hHc] using h
  have hEhol:DifferentiableOn ℂ E (filledJuliaSet d c)ᶜ:=
    qc_holomorphic_of_zero_coeff hEprincipal (isClosed_filledJuliaSet hd c).isOpen_compl
      (Filter.Eventually.of_forall hoff)
  have hHhol':DifferentiableOn ℂ H (filledJuliaSet d c)ᶜ:=hEhol.sub_const _
  have hHid:=exterior_self_conjugacy_identity d hd ((isClosed_multibrotSet d).frontier_subset hc)
    hHself hHhol' hHnorm
  have hFar:∀ᶠ z:ℂ in Bornology.cobounded ℂ,z∉filledJuliaSet d c:=
    Bornology.isBounded_def.mp (isCompact_filledJuliaSet hd c).isBounded
  have hE0:E 0=0:=by
    have hlim:Tendsto (fun _:ℂ=>E 0) (Bornology.cobounded ℂ) (nhds 0):=by
      refine (hinf 1 h1r).congr' ?_
      filter_upwards [hFar] with z hz
      have he:=hHid (subset_closure hz)
      change E z-E 0=z at he
      change E z-z=E 0
      linear_combination he
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  have hHE:∀z:ℂ,H z=E z:=fun z=>by change E z-E 0=E z;rw[hE0,sub_zero]
  have hEid:∀z∈closure ((filledJuliaSet d c)ᶜ),E z=z:=fun z hz=>by rw[←hHE];exact hHid hz
  have hImg:E '' filledJuliaSet d c=filledJuliaSet d c:=by
    ext z;constructor
    · rintro ⟨w,hw,rfl⟩
      by_contra hz
      exact hz ((E.injective (hEid _ (subset_closure hz))).symm ▸ hw)
    · intro hz
      obtain ⟨w,rfl⟩:=E.surjective z
      refine mem_image_of_mem E ?_
      by_contra hw
      exact hw ((hEid w (subset_closure hw)) ▸ hz)
  exact ⟨E,hEprincipal,hEid,hE0,hImg,fun z=>by simpa only[hHE] using hHself z⟩

end GeneralMultibrot.ActualBoundaryInvariantCoefficient
