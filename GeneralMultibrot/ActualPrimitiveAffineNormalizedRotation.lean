/- A global affine equivalence of normalized degree-d analytic germs
fixing their critical origin is one of only the (d-1) rotations.
No claim that an arbitrary nonlinear local conjugacy is identity.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveHybridExteriorAffine
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex Asymptotics
open GeneralMultibrot.ActualPrimitiveBanachSlice
namespace GeneralMultibrot.ActualPrimitiveAffineNormalizedRotation
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- Direct normalized jet comparison, valid without derivatives
of the conjugating map beyond its known global affine form. -/
theorem actual_normalized_affine_rotation {d:ℕ}(hd:0<d)
    {f g:ℂ→ℂ}(hf:Nrm d f)(hg:Nrm d g)
    {«λ»:ℂ}(hLam:«λ»≠0)
    (hEq:(fun z=>g («λ»*z))=ᶠ[𝓝 0](fun z=>«λ»*f z)):
    «λ»^(d-1)=1:=by
  change (fun z=>f z-f 0-z^d)=O[𝓝 0](fun z:ℂ=>z^(d+1)) at hf
  change (fun z=>g z-g 0-z^d)=O[𝓝 0](fun z:ℂ=>z^(d+1)) at hg
  have hAt:g 0=«λ»*f 0:=by
    have he:=hEq.self_of_nhds
    simpa using he
  have ht:Tendsto (fun z:ℂ=>«λ»*z) (𝓝 0) (𝓝 0):=by
    simpa using (show Continuous (fun z:ℂ=>«λ»*z) from continuous_const.mul continuous_id).tendsto (0:ℂ)
  have h1:(fun z:ℂ=>g («λ»*z)-g 0-(«λ»*z)^d)=O[𝓝 0](fun z:ℂ=>z^(d+1)):=by
    have he:=hg.comp_tendsto ht
    have hR:(fun z:ℂ=>(«λ»*z)^(d+1))=O[𝓝 0](fun z:ℂ=>z^(d+1)):=by
      simp only[mul_pow]
      exact isBigO_const_mul_self («λ»^(d+1)) _ _
    exact he.trans hR
  have h2:(fun z:ℂ=>«λ»*(f z-f 0-z^d))=O[𝓝 0](fun z:ℂ=>z^(d+1)):=hf.const_mul_left «λ»
  have h3:(fun z:ℂ=>(«λ»-«λ»^d)*z^d)=O[𝓝 0](fun z:ℂ=>z^(d+1)):=by
    refine (h1.sub h2).congr' ?_ (EventuallyEq.rfl)
    filter_upwards[hEq] with z hz
    change (g («λ»*z)-g 0-(«λ»*z)^d)-«λ»*(f z-f 0-z^d)=(«λ»-«λ»^d)*z^d
    rw[hz,hAt,mul_pow];ring
  have hCoeff:«λ»-«λ»^d=0:=by
    by_contra hn
    have h4:(fun z:ℂ=>z^d)=O[𝓝 0](fun z:ℂ=>(«λ»-«λ»^d)*z^d):=
      isBigO_self_const_mul hn _ _
    have h5:(fun z:ℂ=>z^d)=o[𝓝 0](fun z:ℂ=>z^d):=
      (h4.trans h3).trans_isLittleO (isLittleO_pow_pow (Nat.lt_succ_self d))
    have hne:∃ᶠ z:ℂ in 𝓝[≠] 0,z^d≠0:=
      (show ∀ᶠ z:ℂ in 𝓝[≠] 0,z^d≠0 from eventually_of_mem self_mem_nhdsWithin (fun _ hz=>pow_ne_zero _ hz)).frequently
    exact isLittleO_irrefl hne (h5.mono nhdsWithin_le_nhds)
  have he:«λ»^d=«λ»:=(sub_eq_zero.1 hCoeff).symm
  have hP:«λ»^d=«λ»^(d-1)*«λ»:=by rw[←pow_succ,Nat.sub_add_cancel (by omega:1≤d)]
  rw[hP] at he
  apply mul_right_cancel₀ hLam
  simpa using he

/-- A fixed nonzero marked point kills the finite normalized
rotation ambiguity, yielding literal normalized germ equality. -/
theorem actual_marked_normalized_affine_germ_identity
    {d:ℕ}{f g:ℂ→ℂ}(hd:0<d)(hf:Nrm d f)(hg:Nrm d g)
    {«λ» m:ℂ}(hLam:«λ»≠0)(hm:m≠0)(hMark:«λ»*m=m)
    (hEq:(fun z=>g («λ»*z))=ᶠ[𝓝 0](fun z=>«λ»*f z)):
    f=ᶠ[𝓝 0]g:=by
  have hOne:«λ»=1:=mul_right_cancel₀ hm (by simpa using hMark)
  simpa[hOne] using hEq.symm

end GeneralMultibrot.ActualPrimitiveAffineNormalizedRotation
