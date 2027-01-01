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
namespace GeneralMultibrot.ActualPrimitiveGivenPrincipalBanachProjector
set_option autoImplicit false
set_option maxHeartbeats 7000000
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E]

theorem actual_given_principal_banach_projector
    {d:ℕ}(hd:2≤d){a:ℂ}(ha:a∈multibrotSet d)
    {R:ℂ≃ₜℂ}{γ:BeltramiCoeff}(hR:IsQCAnalytic R γ)
    {b c h l:ℝ}(hh:0<h)(hhb:h<b)(hbc:b≤c)(hcl:c/(d:ℝ)<l)(hlh:l<h)
    (hQ:DifferentiableOn ℂ (conjugateIter d a R) {z|matedGreen d a R z<h})
    {P:Set E}(hP:IsOpen P){p₀:E}(hp₀:p₀∈P)
    {U W Wplus:Set ℂ}(hU:IsOpen U)(hUK:IsCompact (closure U))
    (hU0:R 0∈U)(hUL:closure U⊆{z|matedGreen d a R z≤l})
    (hW:IsOpen W)(hWb:Bornology.IsBounded W)(hW0:(0:ℂ)∈W)
    (hWplus:IsOpen Wplus)(hWplusK:IsCompact (closure Wplus))
    (hWW:closure W⊆Wplus)
    {u₀:ℂ}(hu₀:u₀≠0)
    (hScale:u₀^(d-1)=iteratedDeriv d (conjugateIter d a R) (R 0)/(d.factorial:ℂ))
    (hRoom:∀z∈closure Wplus,R 0+u₀⁻¹*z∈U)
    (β:E→BeltramiCoeff)(F:E→ℂ→ℂ)(D:E→ℂ≃ₜℂ)
    (hPrincipal:∀p∈P,IsPrincipalSolution (β p) (F p)∧(⇑(D p):ℂ→ℂ)=F p)
    (hG:∀p∈P,DifferentiableOn ℂ ((D p)∘conjugateIter d a R∘(D p).symm)
      ((D p) '' {z|matedGreen d a R z<h}))
    (hD0:D p₀=Homeomorph.refl ℂ)
    (hF:AnalyticOnNhd ℂ (fun q:E × ℂ=>F q.1 q.2)
      (P×ˢ {z|matedGreen d a R z∈Icc 0 (c/(d:ℝ))∪Icc b c}ᶜ)):
    ∃ε>0,∃u:E→ℂ,∃g:E→Tan d W,
      ball p₀ ε⊆P∧u p₀=u₀∧
      AnalyticOnNhd ℂ (fun p=>D p (R 0)) (ball p₀ ε)∧
      AnalyticOnNhd ℂ u (ball p₀ ε)∧
      (∀p∈ball p₀ ε,u p≠0)∧
      DifferentiableOn ℂ g (ball p₀ ε)∧
      (∀p∈ball p₀ ε,∀z∈closure W,
        fn (g p) z=u p*(D p (conjugateIter d a R ((D p).symm (D p (R 0)+(u p)⁻¹*z)))-D p (R 0))) := by
  have hDE:∀p∈P,(⇑(D p):ℂ→ℂ)=F p:=fun p hp=>(hPrincipal p hp).2
  have hBase:∀z,F p₀ z=z:=by
    intro z
    rw[←congrFun (hDE p₀ hp₀) z,hD0]
    rfl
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
  refine ⟨ε,hε,u,g,hεP,huBase,hAA,hUU,hNon,hg,?_⟩
  intro p hp z hz
  exact hgE p hp z hz
end GeneralMultibrot.ActualPrimitiveGivenPrincipalBanachProjector
