/- Actual fixed reference polynomial-like inverse tower through
the literal conjugate derivative rotation. Holomorphic input seed
gives actual compactly supported invariant Beltrami coefficients
and the principal MRMT family on separated compact collars.
No assumption of holomorphic parameter dependence on the fill
or at the critical point. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
public import GeneralMultibrot.ActualMRMTCompactHolomorphicCollar
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open scoped ENNReal NNReal ComplexConjugate
open NoWanderingDomains GeneralMultibrot.ActualMRMTL2Operators
open GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
open GeneralMultibrot.ActualMRMTCompactHolomorphicCollar
namespace GeneralMultibrot.ActualPrimitiveFixedReferencePrincipal
set_option autoImplicit false
set_option maxHeartbeats 4500000

def refRotation (Q:ℂ→ℂ)(z:ℂ):ℂ:=conj (deriv Q z)/deriv Q z

theorem refRotation_measurable (Q:ℂ→ℂ):Measurable (refRotation Q):=
  (Complex.continuous_conj.measurable.comp (measurable_deriv Q)).div (measurable_deriv Q)

theorem refRotation_bound (Q:ℂ→ℂ)(z:ℂ):‖refRotation Q z‖≤1:=by
  by_cases hz:deriv Q z=0
  · simp[refRotation,hz]
  · rw[refRotation,norm_div,Complex.norm_conj,div_self (norm_ne_zero_iff.2 hz)]

/-- The actual fixed-reference MRMT principal family: invariant
coefficient obtained from the first-exit of the SAME reference
map Q, supported in L, zero on nonescaping orbits. The only
parameter-dependent input is the analytic physical seed. -/
theorem actual_fixed_reference_principal
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
    {Q:ℂ→ℂ}{A K L:Set ℂ}(hQ:Measurable Q)(hA:MeasurableSet A)
    (hK:IsCompact K)(hL:IsCompact L)(hAL:A⊆L)(hKL:K⊆L)
    {P:Set E}:
    letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
    ∀{μ:E→C(K,ℂ)},DifferentiableOn ℂ μ P→(∀p∈P,‖μ p‖<1)→
    ∃b:E→BeltramiCoeff,∃F:E→ℂ→ℂ,
      DifferentiableOn ℂ (fun p=>coeffInf (b p)) P∧
      (∀p∈P,IsPrincipalSolution (b p) (F p))∧
      (∀p∈P,Tower Q A (refRotation Q) (seedExt (μ p)) (b p).μ)∧
      (∀p∈P,∀z∉L,(b p).μ z=0):=by
  classical
  letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
  intro μ hμ hsmall
  obtain ⟨ν,β,hν,hβ⟩:=actual_holomorphic_fixed_first_exit hK hQ hA
    (refRotation_measurable Q) (refRotation_bound Q) hAL hKL hμ
  have hB(p:E)(hp:p∈P):eLpNormEssSup (β p) volume<1:=
    (eLpNormEssSup_le_of_ae_bound (.of_forall (hβ p hp).2.1)).trans_lt
      (ENNReal.ofReal_lt_one.mpr (hsmall p hp))
  let b(p:E):BeltramiCoeff:=if hp:p∈P then
    ⟨β p,(hβ p hp).1,hB p hp⟩ else
    ⟨(0 : ℂ → ℂ),measurable_const,by rw [eLpNormEssSup_zero]; exact zero_lt_one⟩
  have hb(p:E)(hp:p∈P):(b p).μ=β p:=by simp[b,hp]
  have hCoeff:∀p∈P,coeffInf (b p)=ν p:=by
    intro p hp
    apply Lp.ext
    exact ((coeffInf_ae (b p)).trans (.of_forall (congrFun (hb p hp)))).trans
      (hβ p hp).2.2.2.2.symm
  have hCoeffD:DifferentiableOn ℂ (fun p=>coeffInf (b p)) P:=
    hν.congr (fun p hp=>hCoeff p hp)
  have hSupp:∀p∈P,∀z∉L,(b p).μ z=0:=by
    intro p hp z hz;rw[hb p hp];exact (hβ p hp).2.2.2.1 z hz
  obtain ⟨R,hR⟩:=hL.isBounded.exists_norm_le
  have hPrin:∀p∈P,∃F:ℂ→ℂ,IsPrincipalSolution (b p) F:=by
    intro p hp
    exact exists_isPrincipalSolution (b p) (fun z hz=>hSupp p hp z (fun hzL=>hz.not_ge (hR z hzL)))
  let F(p:E):ℂ→ℂ:=if hp:p∈P then (hPrin p hp).choose else id
  have hF:∀p∈P,IsPrincipalSolution (b p) (F p):=by
    intro p hp;dsimp[F];rw[dif_pos hp];exact (hPrin p hp).choose_spec
  refine ⟨b,F,hCoeffD,hF,?_,hSupp⟩
  intro p hp;rw[hb p hp];exact (hβ p hp).2.2.1

/-- On a fixed separated compact contour the actual principal maps
of that SAME invariant family are uniform-norm holomorphic. This is
the precise input for moving contour Cauchy reconstruction. -/
theorem actual_fixed_reference_principal_collar
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
    {Q:ℂ→ℂ}{A K L C:Set ℂ}(hQ:Measurable Q)(hA:MeasurableSet A)
    (hK:IsCompact K)(hL:IsCompact L)(hAL:A⊆L)(hKL:K⊆L)
    (hC:IsCompact C)(hOut:∀z∈C,z∉L){r:ℝ}(hr:0<r)
    (hSep:∀z∈C,∀w∈L,r≤‖w-z‖){P:Set E}:
    letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
    letI:CompactSpace C:=isCompact_iff_compactSpace.1 hC
    ∀{μ:E→C(K,ℂ)},DifferentiableOn ℂ μ P→(∀p∈P,‖μ p‖<1)→
    ∃b:E→BeltramiCoeff,∃F:E→ℂ→ℂ,∃J:E→C(C,ℂ),
      (∀p∈P,IsPrincipalSolution (b p) (F p))∧
      (∀p∈P,Tower Q A (refRotation Q) (seedExt (μ p)) (b p).μ)∧
      (∀p∈P,∀z∉L,(b p).μ z=0)∧
      DifferentiableOn ℂ J P∧(∀p∈P,∀z:C,J p z=F p z):=by
  letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
  letI:CompactSpace C:=isCompact_iff_compactSpace.1 hC
  intro μ hμ hsmall
  obtain ⟨b,F,hb,hF,hTower,hSupp⟩:=actual_fixed_reference_principal hQ hA hK hL hAL hKL hμ hsmall
  obtain ⟨J,hJ,hEq⟩:=actual_principal_family_holomorphic_compact_collar b F hF hb hL hC hSupp hOut hr hSep
  exact ⟨b,F,J,hF,hTower,hSupp,hJ,hEq⟩

end GeneralMultibrot.ActualPrimitiveFixedReferencePrincipal
