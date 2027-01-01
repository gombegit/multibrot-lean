/- Degree-only numerical census from affine center rigidity, and
simplicity from a true local nonvanishing chart-factor identity.
The geometric rigidity and the chart-factor identity are separate
input theorems, not supplied by this arithmetic adapter. -/
module
public import GeneralMultibrot.CenterTransversality
public import GeneralMultibrot.PowerCovering

@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.PowerCovering GeneralMultibrot.CenterTransversality
namespace GeneralMultibrot.ActualPrimitiveCenterRotationCensus
set_option autoImplicit false

theorem actual_center_rotation_finite_census {d:ℕ}(hd:2≤d){a:ℂ}{C:Set ℂ}
    (hRig:∀c∈C,∃ζ:ℂ,ζ^(d-1)=1∧c=ζ*a):
    C.Finite∧C.ncard≤d-1:=by
  let R:Set ℂ:={ζ|ζ^(d-1)=1}
  have hp:0<d-1:=by omega
  have hRf:R.Finite:=powerFiber_finite (d-1) hp 1 one_ne_zero
  let S: Set ℂ := (fun ζ:ℂ=>ζ*a) '' R
  have hSf:S.Finite:=hRf.image _
  have hSub:C⊆S:=by
    intro c hc
    obtain ⟨ζ,hζ,he⟩:=hRig c hc
    exact ⟨ζ,hζ,he.symm⟩
  have hCard:R.ncard=d-1:=powerFiber_natCard (d-1) hp 1 one_ne_zero
  exact ⟨hSf.subset hSub,(Set.ncard_le_ncard hSub hSf).trans
    ((Set.ncard_image_le hRf).trans hCard.le)⟩

theorem actual_center_residual_simple_of_unit_factor {d p:ℕ}(hd:2≤d)(hp:0<p)
    {a:ℂ}(ha:criticalOrbit d a p=0){f A:ℂ→ℂ}
    (hA:DifferentiableAt ℂ A a)(hA0:A a≠0)
    (hEq:f=ᶠ[𝓝 a] fun c=>A c*criticalOrbit d c p):
    deriv f a≠0:=by
  have hD:DifferentiableAt ℂ (fun c:ℂ=>criticalOrbit d c p) a:=by
    have he:(fun c:ℂ=>criticalOrbit d c p)=(fun c:ℂ=>(parameterPolynomial ℂ d p).eval c):=
      funext fun c=>(eval_parameterPolynomial d p c).symm
    rw[he]
    exact ((parameterPolynomial ℂ d p).hasDerivAt a).differentiableAt
  have hDer:=hA.hasDerivAt.mul hD.hasDerivAt
  have hDer' := hDer.congr_of_eventuallyEq hEq
  rw[hDer'.deriv,ha,mul_zero,zero_add]
  exact mul_ne_zero hA0 (deriv_criticalOrbit_ne_zero_of_center hd hp a ha)

end GeneralMultibrot.ActualPrimitiveCenterRotationCensus
