/- A prescribed actual fixed-label scalar detects incoming eligible
sequences. Choose a second corrected-limit-compatible chart only after
the incoming branch; its zeros transfer by a genuine analytic unit. -/
module
public import GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartUnit
public import GeneralMultibrot.ActualPrimitiveFixedLabelRecenterOwnClass
public import GeneralMultibrot.ActualPrimitiveFiniteIncomingBranchExtraction
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Function
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveFiniteIncomingRecenterBranches
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData (cap)
open GeneralMultibrot.ActualPrimitiveFiniteIncomingBranchExtraction
open GeneralMultibrot.ActualPrimitiveRestrictIncomingBranch
open GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartAfterFiniteLimits
open GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartUnit
open GeneralMultibrot.ActualPrimitiveFixedLabelRecenterOwnClass
namespace GeneralMultibrot.ActualPrimitiveCanonicalBoundaryIncomingZeros
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem actual_canonical_boundary_incoming_zeros
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈frontier (multibrotSet d))
    {H:ℂ≃ₜℂ}{β:BeltramiCoeff}(hH:IsQCAnalytic H β)(hH0:H 0=0)
    (hAE:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z)
    {X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)(hXb:Bornology.IsBounded X)
    (hKX:H ''filledJuliaSet d y⊆X)
    {q₀:Tan d X}(hBase:EqOn (fn q₀) (conjugateIter d y H) X)
    (hJet:iteratedDeriv d (conjugateIter d y H) (H 0)=(d.factorial:ℂ))
    (S:CanonicalBoundaryChart d y H X q₀)
    {q:ℕ→Tan d X}(hq:Tendsto q atTop (𝓝 q₀))
    (T:IncomingBranch d hd y (fun _:ℕ=>y) H X q):
    ∃φ:ℕ→ℕ,StrictMono φ∧∀ᶠ j in atTop,
      S.Ψ (tanRestrict S.sub (q (φ j)))=0:=by
  have hyM:y∈multibrotSet d:=(isClosed_multibrotSet d).frontier_subset hy
  obtain ⟨A,hRoom⟩:=actual_canonical_boundary_chart_after_finite_limits hd hy hH hH0 hAE
    hX hX0 hXb hBase hJet hKX (I:=Unit) (fun _=>T)
  let r:ℕ→Tan d (cap d y H A.s):=fun j=>tanRestrict A.sub (q j)
  have hr:Tendsto r atTop (𝓝 (tanRestrict A.sub q₀)):=
    ((tanRestrict A.sub).continuous.continuousAt.tendsto.comp hq)
  have hSmall:∀ᶠ j in atTop,r j∈ball (tanRestrict A.sub q₀) A.P.ε:=
    hr.eventually_mem (ball_mem_nhds _ A.P.εpos)
  obtain ⟨N,hN⟩:=eventually_atTop.1 hSmall
  let τ:ℕ→ℕ:=fun j=>j+N
  have hτ:StrictMono τ:=fun i j hij=>Nat.add_lt_add_right hij _
  let T' := reindex_incoming_branch (restrict_incoming_branch A.sub T) τ hτ
  obtain ⟨ψ,hψ,hFixed⟩:=actual_fixed_label_recenter_own_class hd hyM hH hH0
    (fun z hz=>A.base (subset_closure hz)) A.aPos A.lower A.aH A.hB A.bC A.aCd A.cde A.eh
    A.low A.plateau A.high A.P (fun j=>hN (τ j) (by dsimp[τ];omega))
    (hr.comp hτ.tendsto_atTop) T' (hRoom ())
  let φ:=τ∘ψ
  have hφ:StrictMono φ:=hτ.comp hψ
  have hqφ:=hq.comp hφ.tendsto_atTop
  have hrφ:=hr.comp hφ.tendsto_atTop
  obtain ⟨u,hu,hu0,hUnit⟩:=actual_canonical_boundary_chart_unit hd hy hH hH0 hAE
    hX hX0 hXb hKX hJet S A
  have huNZ:∀ᶠ v in 𝓝 q₀,u v≠0:=hu.continuousAt.eventually_ne hu0
  refine ⟨φ,hφ,?_⟩
  filter_upwards[hFixed,hrφ.eventually A.fixed,hqφ.eventually hUnit,hqφ.eventually huNZ] with j hj hClass hEq hU
  have hZero:A.Ψ (tanRestrict A.sub (q (φ j)))=0:=hClass.2 hj
  rw[Function.comp_apply] at hEq
  rw[hEq,mul_eq_zero] at hZero
  exact hZero.resolve_left hU
end GeneralMultibrot.ActualPrimitiveCanonicalBoundaryIncomingZeros
