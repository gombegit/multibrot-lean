/- Transfer of an actual physical collar Beltrami seed through the
same fixed conformal external identification I_y to its literal
compact image. Complex-linear isometric norm bound, exact derivative
rotation. This is not a new arbitrary external parameter. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
public import GeneralMultibrot.ActualPrimitiveNormalizedMating
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open scoped ComplexConjugate
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveExteriorMating
namespace GeneralMultibrot.ActualPrimitiveFixedConformalSeedTransfer
set_option autoImplicit false
set_option maxHeartbeats 3500000

/-- The transported compact is exactly I '' K, and each transported
seed is the old physical seed evaluated at the unique original
point, multiplied by the actual derivative rotation. -/
theorem actual_fixed_conformal_seed_transfer {K U:Set ℂ}(hK:IsCompact K)
    (hU:IsOpen U)(hKU:K⊆U){I:ℂ→ℂ}(hI:DifferentiableOn ℂ I U)(hII:InjOn I U):
    letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
    letI:CompactSpace (I '' K):=isCompact_iff_compactSpace.1
      (hK.image_of_continuousOn (hI.continuousOn.mono hKU))
    ∃T:C(K,ℂ)→L[ℂ]C(I '' K,ℂ),
      (∀g,‖T g‖≤‖g‖)∧
      (∀g:C(K,ℂ),∀z:K,T g ⟨I z,mem_image_of_mem I z.2⟩=
        (deriv I z/conj (deriv I z))*g z):=by
  letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
  letI:CompactSpace (I '' K):=isCompact_iff_compactSpace.1
    (hK.image_of_continuousOn (hI.continuousOn.mono hKU))
  let f:K→I '' K:=fun z=>⟨I z,mem_image_of_mem I z.2⟩
  have hfc:Continuous f:=((hI.continuousOn.mono hKU).restrict).subtype_mk _
  have hfi:Injective f:=fun z w h=>Subtype.ext (hII (hKU z.2) (hKU w.2) (congrArg Subtype.val h))
  have hfs:Surjective f:=by
    intro w;obtain ⟨z,hz,he⟩:=w.2
    exact ⟨⟨z,hz⟩,Subtype.ext he⟩
  let e:K≃ₜI '' K:=Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f ⟨hfi,hfs⟩) hfc
  have he(z:K):e z=f z:=rfl
  have hD:Continuous (fun z:K=>deriv I z):=
    (((hI.analyticOnNhd hU).deriv.continuousOn).mono hKU).restrict
  have hDer(z:K):deriv I z≠0:=ProperExterior.deriv_ne_zero_of_injOn hU hI hII (hKU z.2)
  let α(z:K):ℂ:=deriv I z/conj (deriv I z)
  have hα:Continuous α:=hD.div (Complex.continuous_conj.comp hD)
    (fun z he=>hDer z (by simpa using congrArg conj he))
  have hαB(z:K):‖α z‖=1:=by
    unfold α; rw[norm_div,Complex.norm_conj,div_self (norm_ne_zero_iff.2 (hDer z))]
  let Q(g:C(K,ℂ)):C(I '' K,ℂ):=
    ⟨fun w=>α (e.symm w)*g (e.symm w),
      (hα.comp e.symm.continuous).mul (g.continuous.comp e.symm.continuous)⟩
  let L:C(K,ℂ)→ₗ[ℂ]C(I '' K,ℂ):=
    {toFun:=Q
     map_add':=by intro g h;ext w;simp[Q,mul_add]
     map_smul':=by intro c g;ext w;simp[Q,smul_eq_mul,mul_left_comm]}
  have hL(g:C(K,ℂ)):‖L g‖≤‖g‖:=by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
    intro w
    change ‖α (e.symm w)*g (e.symm w)‖≤‖g‖
    rw[norm_mul,hαB,one_mul]
    exact g.norm_coe_le_norm _
  let T:C(K,ℂ)→L[ℂ]C(I '' K,ℂ):=L.mkContinuous 1 (by intro g;rw[one_mul];exact hL g)
  refine ⟨T,hL,?_⟩
  intro g z
  change α (e.symm (f z))*g (e.symm (f z))=α z*g z
  rw[←he,e.symm_apply_apply]

/-- Transport is holomorphic as a map into the true target collar
Banach space. The whole collar and I are fixed before parameters. -/
theorem actual_holomorphic_conformal_seed_transfer
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
    {K U:Set ℂ}(hK:IsCompact K)(hU:IsOpen U)(hKU:K⊆U)
    {I:ℂ→ℂ}(hI:DifferentiableOn ℂ I U)(hII:InjOn I U){P:Set E}:
    letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
    letI:CompactSpace (I '' K):=isCompact_iff_compactSpace.1
      (hK.image_of_continuousOn (hI.continuousOn.mono hKU))
    ∀{μ:E→C(K,ℂ)},DifferentiableOn ℂ μ P→
      ∃ν:E→C(I '' K,ℂ),DifferentiableOn ℂ ν P∧
      (∀p,‖ν p‖≤‖μ p‖)∧
      (∀p,∀z:K,ν p ⟨I z,mem_image_of_mem I z.2⟩=
        (deriv I z/conj (deriv I z))*μ p z):=by
  letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
  letI:CompactSpace (I '' K):=isCompact_iff_compactSpace.1
    (hK.image_of_continuousOn (hI.continuousOn.mono hKU))
  intro μ hμ
  obtain ⟨T,hT,hEq⟩:=actual_fixed_conformal_seed_transfer hK hU hKU hI hII
  exact ⟨fun p=>T (μ p),T.differentiable.comp_differentiableOn hμ,
    fun p=>hT (μ p),fun p z=>hEq (μ p) z⟩

/-- For the exact exterior identification returned by actual normalized
mating, not any arbitrary I, the transported Green height is literally
the base physical Green height. -/
theorem actual_mating_seed_height {d:ℕ}(hd:2≤d){a y:ℂ}
    (ha:a∈multibrotSet d)(hy:y∈multibrotSet d)
    (H R:ℂ≃ₜℂ){K:Set ℂ}
    (hK:∀z∈K,H z∉filledJuliaSet d a)
    {b c:ℝ}(hBand:∀z∈K,greenPotential d a (H z)∈Icc b c):
    (R∘cross d hd a y∘H) '' K ⊆
      {z:ℂ|matedGreen d y R z∈Icc b c}:=by
  rintro _ ⟨z,hz,rfl⟩
  have he:=cross_green_inverse hd ha hy (H z) (hK z hz)
  simpa[matedGreen,Function.comp_apply,R.symm_apply_apply,he.2.1] using hBand z hz

end GeneralMultibrot.ActualPrimitiveFixedConformalSeedTransfer
