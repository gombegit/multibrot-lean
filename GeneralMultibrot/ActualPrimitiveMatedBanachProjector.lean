/- Actual degree-d holomorphic Banach family at the SAME fixed
mated reference. The principal first-exit solution, actual
critical anchor, analytic d-jet scale, and Tan output all share
one β,F,D. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFull
public import GeneralMultibrot.ActualPrimitiveMatedCompactPhysicalRecovery
public import GeneralMultibrot.ActualPrimitiveNormalizedCompactTan
public import GeneralMultibrot.ActualPrimitiveMatedCriticalContinuity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFull
open GeneralMultibrot.ActualPrimitiveMatedCompactPhysicalRecovery
open GeneralMultibrot.ActualPrimitiveNormalizedCompactTan
open GeneralMultibrot.ActualPrimitiveMatedCriticalContinuity
open GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveFixedReferencePrincipal (refRotation)
namespace GeneralMultibrot.ActualPrimitiveMatedBanachProjector
set_option autoImplicit false
set_option maxHeartbeats 7000000
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E]

theorem actual_fixed_mated_banach_projector
    {d:ℕ}(hd:2≤d){a:ℂ}(ha:a∈multibrotSet d)
    {R:ℂ≃ₜℂ}{γ:BeltramiCoeff}(hR:IsQCAnalytic R γ)
    {b c h l:ℝ}(hh:0<h)(hhb:h<b)(hbc:b≤c)(hcl:c/(d:ℝ)<l)(hlh:l<h)
    (hQ:DifferentiableOn ℂ (conjugateIter d a R) {z|matedGreen d a R z<h})
    {K:Set ℂ}(hK:IsCompact K)
    (hKB:K⊆{z|matedGreen d a R z∈Icc b c})
    {P:Set E}(hP:IsOpen P){p₀:E}(hp₀:p₀∈P)
    {U W Wplus:Set ℂ}(hU:IsOpen U)(hUK:IsCompact (closure U))
    (hU0:R 0∈U)(hUL:closure U⊆{z|matedGreen d a R z≤l})
    (hW:IsOpen W)(hWb:Bornology.IsBounded W)(hW0:(0:ℂ)∈W)
    (hWplus:IsOpen Wplus)(hWplusK:IsCompact (closure Wplus))
    (hWW:closure W⊆Wplus)
    {u₀:ℂ}(hu₀:u₀≠0)
    (hScale:u₀^(d-1)=iteratedDeriv d (conjugateIter d a R) (R 0)/(d.factorial:ℂ))
    (hRoom:∀z∈closure Wplus,R 0+u₀⁻¹*z∈U):
    letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
    ∀{μ:E→C(K,ℂ)},DifferentiableOn ℂ μ P→
      (∀p∈P,‖μ p‖<1)→μ p₀=0→
    ∃β:E→BeltramiCoeff,∃F:E→ℂ→ℂ,∃D:E→ℂ≃ₜℂ,
    ∃ε>0,∃u:E→ℂ,∃g:E→Tan d W,
      ball p₀ ε⊆P∧u p₀=u₀∧D p₀=Homeomorph.refl ℂ∧
      (∀p∈ball p₀ ε,IsPrincipalSolution (β p) (F p)∧(⇑(D p):ℂ→ℂ)=F p)∧
      (∀p∈ball p₀ ε,Tower (conjugateIter d a R) {z|matedGreen d a R z<h}
        (refRotation (conjugateIter d a R)) (seedExt (μ p)) (β p).μ)∧
      (∀p∈ball p₀ ε,∀z∉{z|matedGreen d a R z∈Icc 0 (c/(d:ℝ))∪Icc b c},(β p).μ z=0)∧
      AnalyticOnNhd ℂ (fun q:E × ℂ=>F q.1 q.2)
        (ball p₀ ε×ˢ {z|matedGreen d a R z∈Icc 0 (c/(d:ℝ))∪Icc b c}ᶜ)∧
      (∀p∈ball p₀ ε,DifferentiableOn ℂ ((D p)∘conjugateIter d a R∘(D p).symm)
        ((D p) '' {z|matedGreen d a R z<h}))∧
      AnalyticOnNhd ℂ (fun p=>D p (R 0)) (ball p₀ ε)∧
      AnalyticOnNhd ℂ u (ball p₀ ε)∧
      (∀p∈ball p₀ ε,u p≠0)∧
      DifferentiableOn ℂ g (ball p₀ ε)∧
      (∀p∈ball p₀ ε,∀z∈closure W,
        fn (g p) z=u p*(D p (conjugateIter d a R ((D p).symm (D p (R 0)+(u p)⁻¹*z)))-D p (R 0))) := by
  letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
  intro μ hμ hSmall hZero
  have hdR:0<(d:ℝ):=by positivity
  have hcd:c<(d:ℝ)*h:=by rw [mul_comm]; exact (div_lt_iff₀ hdR).1 (hcl.trans hlh)
  obtain ⟨β,F,D,hPrincipal,hG,hTower,hSupp,hZeroF,hF⟩:=
    actual_fixed_mated_green_reference_full hd a hR hh hhb hbc hcd hQ hK hKB hP hμ hSmall
  have hBase:∀z,F p₀ z=z:=fun z=>congrFun (hZeroF p₀ hp₀ hZero) z
  have hDE:∀p∈P,(⇑(D p):ℂ→ℂ)=F p:=fun p hp=>(hPrincipal p hp).2
  have hD0:D p₀=Homeomorph.refl ℂ:=Homeomorph.ext fun z=>by rw[hDE _ hp₀];exact hBase z
  obtain ⟨η,hη,hηP,hJ⟩:=actual_mated_compact_physical_recovery
    hd ha R hh hhb hbc hcl hlh hP hp₀ hU hUK ⟨_,hU0⟩ hUL
    F D hQ hF hDE hBase hG
  let J(q:E × ℂ):ℂ:=D q.1 (conjugateIter d a R ((D q.1).symm q.2))
  let A(p:E):ℂ:=D p (R 0)
  have hA0:A p₀=R 0:=by simp[A,hD0]
  have hEq(p:E):(fun z=>J (p,z))=conjugateIter d a (R.trans (D p)):=by
    funext z
    rfl
  have hpη:p₀∈ball p₀ η:=mem_ball_self hη
  have hSlice(p:E)(hp:p∈ball p₀ η)(z:ℂ)(hz:z∈U):AnalyticAt ℂ (fun z=>J (p,z)) z:=
    (hJ (p,z) ⟨hp,hz⟩).comp (analyticAt_const.prod analyticAt_id)
  have hBaseQ: (fun z=>J (p₀,z))=conjugateIter d a R:=by
    funext z;simp[J,hD0]
  have hDBase:deriv (fun z=>J (p₀,z)) (R 0)=0:=by
    have hA:AnalyticAt ℂ (conjugateIter d a R) (R 0):=hBaseQ ▸ hSlice p₀ hpη (R 0) hU0
    have hD:=actual_conjugate_marked_derivatives hd a R hA
    rw[hBaseQ]
    simpa only[iteratedDeriv_one] using hD.1 1 (by omega) (by omega)
  have hUnique:∀p∈ball p₀ η,∀z∈U,deriv (fun z=>J (p,z)) z=0→z=A p:=by
    intro p hp z hz hD
    rw[hEq] at hD
    exact actual_conjugate_unique_critical hd a (R.trans (D p)) (hEq p ▸ hSlice p hp z hz) hD
  have hAcont:=actual_critical_continuity_from_recovered_joint isOpen_ball hU hJ hpη hU0 A hA0 hDBase hUnique
  have hNear:∀ᶠ p in 𝓝 p₀,p∈ball p₀ η∧A p∈U:=
    Filter.Eventually.and (isOpen_ball.eventually_mem (mem_ball_self hη)) (hAcont.tendsto.eventually_mem (hU.mem_nhds (hA0.symm ▸ hU0)))
  have hOrder:∀ᶠ p in 𝓝 p₀,A p∈U∧
      (∀i:ℕ,0 < i → i<d→iteratedDeriv i (fun z=>J (p,z)) (A p)=0)∧
      iteratedDeriv d (fun z=>J (p,z)) (A p)≠0:=by
    filter_upwards[hNear] with p hp
    have hS:=hSlice p hp.1 (A p) hp.2
    rw[hEq p] at hS
    have hD:=actual_conjugate_marked_derivatives hd a (R.trans (D p)) hS
    exact ⟨hp.2,by rw[hEq];exact hD⟩
  have hScaleJ:u₀^(d-1)=iteratedDeriv d (fun z=>J (p₀,z)) (R 0)/(d.factorial:ℂ):=by
    rw[hBaseQ];exact hScale
  obtain ⟨ε,hε,u,g,hεη,huBase,hAA,hUU,hNon,hJoint,hg,hgE⟩:=
    actual_normalized_compact_tan isOpen_ball hU hJ hpη hU0 hd A hAcont hA0 hOrder
      hu₀ hScaleJ hW hWb hW0 hWplus hWplusK hWW hRoom
  have hεP:=hεη.trans hηP
  refine ⟨β,F,D,ε,hε,u,g,hεP,huBase,hD0,
    fun p hp=>hPrincipal p (hεP hp),fun p hp=>hTower p (hεP hp),
    (fun p hp=>hSupp p (hεP hp)),hF.mono (prod_mono hεP subset_rfl),
    (fun p hp=>hG p (hεP hp)),hAA,hUU,hNon,hg,?_⟩
  intro p hp z hz
  exact hgE p hp z hz
end GeneralMultibrot.ActualPrimitiveMatedBanachProjector
