/- Data retained from a true local boundary residual, including its
physical filled core and a genuine open conjugacy neighborhood. -/
module
public import GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartAfterFiniteLimits
public import GeneralMultibrot.ActualPrimitiveTwoExistingScalarUnitViaTiny
public import GeneralMultibrot.ActualPrimitiveRawResidualMultiplicity
public import GeneralMultibrot.ActualPrimitiveFixedMovedBoundarySeedFamilyCanonicalRoom
public import GeneralMultibrot.ActualPrimitiveBoundaryNormalizedJet
@[expose] public section
noncomputable section
open GeneralMultibrot.ActualPrimitiveBoundaryNormalizedJet
open Set Filter Topology Metric Complex MeasureTheory Function
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartAfterFiniteLimits
open GeneralMultibrot.ActualPrimitiveTwoExistingScalarUnitViaTiny
open GeneralMultibrot.ActualPrimitiveRawResidualMultiplicity
open GeneralMultibrot.ActualPrimitiveSharedCoreNestedCap
namespace GeneralMultibrot.ActualPrimitiveBoundaryScalarWithCore
set_option autoImplicit false
set_option maxHeartbeats 6000000

structure BoundaryScalar (d:ℕ)(y:ℂ)(X:Set ℂ)(q₀:Tan d X) where
  H:ℂ≃ₜℂ
  β:BeltramiCoeff
  qc:IsQCAnalytic H β
  zero:H 0=0
  ae:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z
  O:Set ℂ
  Oopen:IsOpen O
  Osub:O⊆X
  core:H ''filledJuliaSet d y⊆O
  conj:EqOn (fn q₀) (conjugateIter d y H) O
  s:ℝ
  e:ℝ
  a':ℝ
  a:ℝ
  h:ℝ
  b:ℝ
  c:ℝ
  epos:0<e
  χ:ℂ→ℝ
  sub:cap d y H s⊆X
  P:Projection d y H (cap d y H s) (tanRestrict sub q₀) a' a h b c e χ
  Ψ:Tan d (cap d y H s)→ℂ
  ana:AnalyticAt ℂ Ψ (tanRestrict sub q₀)
  atZero:Ψ (tanRestrict sub q₀)=0
  transv:∀{Z:Set ℂ},Bornology.IsBounded Z→∀hVZ:cap d y H s⊆Z,
    (fderiv ℂ Ψ (tanRestrict sub q₀)).comp (tanRestrict hVZ)≠0
  fixed:∀ᶠ q in 𝓝 (tanRestrict sub q₀),Ψ q=0↔P.proj q=tanRestrict P.sub q

def BoundaryScalar.eval {d:ℕ}{y:ℂ}{X:Set ℂ}{q₀:Tan d X}
    (S:BoundaryScalar d y X q₀)(q:Tan d X):ℂ:=S.Ψ (tanRestrict S.sub q)

def canonical_boundary_scalar
    {d:ℕ}(hd:2≤d){y:ℂ}{H:ℂ≃ₜℂ}{β:BeltramiCoeff}
    (hH:IsQCAnalytic H β)(hH0:H 0=0)
    (hAE:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z)
    {X:Set ℂ}(hX:IsOpen X)(hKX:H ''filledJuliaSet d y⊆X)
    {q₀:Tan d X}(hBase:EqOn (fn q₀) (conjugateIter d y H) X)
    (S:CanonicalBoundaryChart d y H X q₀):BoundaryScalar d y X q₀:={
  H:=H,β:=β,qc:=hH,zero:=hH0,ae:=hAE,O:=X,Oopen:=hX,Osub:=Subset.rfl,
  core:=hKX,conj:=hBase,s:=S.s,e:=S.e,a':=S.a',a:=S.a,h:=S.h,b:=S.b,c:=S.c,
  epos:=by
    have hc:0<S.c:=S.aPos.trans (S.lower.trans (S.aH.trans (S.hB.trans S.bC)))
    exact (div_pos hc (by positivity)).trans S.cde,
  χ:=S.χ,sub:=S.sub,P:=S.P,Ψ:=S.Ψ,ana:=S.scalar,atZero:=S.scalar0,
  transv:=S.transvCommon,fixed:=S.fixed}

theorem actual_boundary_scalars_same_core_unit
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈frontier (multibrotSet d))
    {X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)(hXb:Bornology.IsBounded X)
    {q₀:Tan d X}(S T:BoundaryScalar d y X q₀)
    (hCore:S.H ''filledJuliaSet d y=T.H ''filledJuliaSet d y):
    ∃u:Tan d X→ℂ,AnalyticAt ℂ u q₀∧u q₀≠0∧
      ∀ᶠ q in 𝓝 q₀,T.eval q=u q*S.eval q:=by
  have hyM:y∈multibrotSet d:=(isClosed_multibrotSet d).frontier_subset hy
  let O:=S.O∩T.O
  have hO:IsOpen O:=S.Oopen.inter T.Oopen
  have hKO:S.H ''filledJuliaSet d y⊆O:=subset_inter S.core (hCore.symm ▸ T.core)
  have hOX:O⊆X:=inter_subset_left.trans S.Osub
  obtain ⟨t,ht,_,hCap⟩:=actual_positive_mated_cap_inside_core_neighborhood hd hyM S.H hO hKO
    (E:=1) zero_lt_one
  let X₀:=cap d y S.H (t/2)
  obtain ⟨hX₀,_,_,_,hXcl,hXz⟩:=actual_mated_open_cap hd hyM S.H (half_pos ht)
  have hX₀0:(0:ℂ)∈X₀:=S.zero ▸ hXz
  have hRoom:closure X₀⊆cap d y S.H (3*t/4):=fun z hz=>(hXcl hz).trans_lt (show t/2<3*t/4 by linarith only [ht])
  have hExtO:cap d y S.H (3*t/4)⊆O:=fun z hz=>hCap (subset_closure
    (show z∈cap d y S.H t from hz.trans (show 3*t/4<t by linarith only [ht])))
  have hX₀X:X₀⊆X:=subset_closure.trans (hRoom.trans (hExtO.trans hOX))
  have hBase:EqOn (conjugateIter d y S.H) (conjugateIter d y T.H) O:=
    fun z hz=>(S.conj hz.1).symm.trans (T.conj hz.2)
  have hBase₀:EqOn (fn (tanRestrict hX₀X q₀)) (conjugateIter d y S.H) (closure X₀):=by
    intro z hz
    rw[fn_tanRestrict_eq hX₀X q₀ hz]
    exact S.conj (hExtO (hRoom hz)).1
  have hHol:DifferentiableOn ℂ (conjugateIter d y S.H) (cap d y S.H (3*t/4)):=
    ((fn_diff q₀).1.mono (hExtO.trans hOX)).congr (fun z hz=>(S.conj (hExtO hz).1).symm)
  have hJet:iteratedDeriv d (conjugateIter d y S.H) (S.H 0)=(d.factorial:ℂ):=by
    rw[S.zero]
    have hEq:(fn q₀)=ᶠ[𝓝 (0:ℂ)]conjugateIter d y S.H:=
      Filter.eventually_of_mem (hX₀.mem_nhds hX₀0) fun z hz=>S.conj (hExtO (hRoom (subset_closure hz))).1
    rw[←hEq.iteratedDeriv_eq d]
    exact actual_boundary_normalized_jet (by omega) ((fn_diff q₀).1.analyticAt (hX.mem_nhds hX0))
      (fn_nrm (by omega) hX hX0 q₀)
  have hSmall:cap d y S.H (t/4)⊆X₀:=fun z hz=>hz.trans (show t/4<t/2 by linarith only [ht])
  exact actual_two_existing_scalar_unit_via_tiny hd hy S.qc T.qc S.zero T.zero S.ae T.ae hCore
    S.sub T.sub hX₀X hX hX0 hXb hX₀ hX₀0 hO hKO q₀ hBase hBase₀
    (by positivity:0<t/4) (by linarith:t/4<3*t/4) hSmall hRoom hHol hJet
    S.epos T.epos S.P T.P S.ana T.ana S.atZero T.atZero
    (S.transv hXb S.sub) (T.transv hXb T.sub) S.fixed T.fixed

theorem actual_boundary_scalar_same_core_order
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈frontier (multibrotSet d))
    {X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)(hXb:Bornology.IsBounded X)
    {c:ℂ}{q:ℂ→Tan d X}(hq:AnalyticAt ℂ q c)
    (S T:BoundaryScalar d y X (q c))
    (hCore:S.H ''filledJuliaSet d y=T.H ''filledJuliaSet d y):
    analyticOrderNatAt (T.eval∘q) c=analyticOrderNatAt (S.eval∘q) c:=by
  obtain ⟨u,hu,hu0,hUnit⟩:=actual_boundary_scalars_same_core_unit hd hy hX hX0 hXb S T hCore
  have hS:AnalyticAt ℂ (S.eval∘q) c:=(S.ana.comp ((tanRestrict (d:=d) S.sub).analyticAt (q c))).comp hq
  exact actual_overlap_unit_order hS (hu.comp hq) hu0 (hq.continuousAt.tendsto.eventually hUnit)
end GeneralMultibrot.ActualPrimitiveBoundaryScalarWithCore
