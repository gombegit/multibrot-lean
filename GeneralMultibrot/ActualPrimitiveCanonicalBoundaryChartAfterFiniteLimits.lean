/- Select the actual fixed-label rank scalar only AFTER all finitely
many true incoming corrected limits and centralizer collars are
available. The scalar retains its literal functional α and its
actual middle projector, ready for one common moved family. -/
module
public import GeneralMultibrot.ActualPrimitiveFiniteCorrectedRecenterRoom
public import GeneralMultibrot.ActualPrimitiveBoundaryNondegenerateAnyCommonScalarLiteral
public import GeneralMultibrot.ActualPrimitiveRestrictIncomingBranch
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Function
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveFiniteCorrectedRecenterRoom
open GeneralMultibrot.ActualPrimitiveBoundaryNondegenerateAnyCommonScalarLiteral
open GeneralMultibrot.ActualPrimitiveFiniteIncomingRecenterBranches
namespace GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartAfterFiniteLimits
set_option autoImplicit false
set_option maxHeartbeats 7000000

structure CanonicalBoundaryChart (d:ℕ)(y:ℂ)(H:ℂ≃ₜℂ)(X:Set ℂ)(q₀:Tan d X) where
  s:ℝ
  ξ:ℝ
  ξext:ℝ
  a':ℝ
  a:ℝ
  h:ℝ
  b:ℝ
  c:ℝ
  e:ℝ
  sPos:0<s
  aPos:0<a'
  lower:a'<a
  aH:a<h
  hB:h<b
  bC:b<c
  cξ:c<ξ
  aCd:a<c/(d:ℝ)
  cde:c/(d:ℝ)<e
  eh:e<h
  ξs:ξ<s
  sExt:s<ξext
  sub:cap d y H s⊆X
  closureSub:closure (cap d y H s)⊆X
  base:EqOn (fn (tanRestrict sub q₀)) (conjugateIter d y H) (closure (cap d y H s))
  HolExt:DifferentiableOn ℂ (conjugateIter d y H) (cap d y H ξext)
  χ:ℂ→ℝ
  χDiff:ContDiff ℝ 1 χ
  χRange:∀z,χ z∈Icc (0:ℝ) 1
  low:∀z,matedGreen d y H z≤a'→χ z=0
  plateau:∀z,matedGreen d y H z∈Icc a b→χ z=1
  high:∀z,c≤matedGreen d y H z→χ z=0
  P:Projection d y H (cap d y H s) (tanRestrict sub q₀) a' a h b c e χ
  α:Tan d (cap d y H e)→L[ℂ]ℂ
  Ψ:Tan d (cap d y H s)→ℂ
  literal:∀q,Ψ q=α (tanRestrict P.sub q-P.proj q)
  scalar:AnalyticAt ℂ Ψ (tanRestrict sub q₀)
  scalar0:Ψ (tanRestrict sub q₀)=0
  transv:fderiv ℂ Ψ (tanRestrict sub q₀)≠0
  transvCommon:∀{Z:Set ℂ},Bornology.IsBounded Z→∀hVZ:cap d y H s⊆Z,
    (fderiv ℂ Ψ (tanRestrict sub q₀)).comp (tanRestrict hVZ)≠0
  fixed:∀ᶠ q in 𝓝 (tanRestrict sub q₀),Ψ q=0↔P.proj q=tanRestrict P.sub q

theorem actual_canonical_boundary_chart_after_finite_limits
    {I:Type*}[Finite I]{d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈frontier (multibrotSet d))
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    (hHybrid:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z)
    {X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)(hXb:Bornology.IsBounded X)
    {q₀:Tan d X}(hBase:EqOn (fn q₀) (conjugateIter d y H) X)
    (hJet:iteratedDeriv d (conjugateIter d y H) (H 0)=(d.factorial:ℂ))
    (hKX:H ''filledJuliaSet d y⊆X)
    {labels:ℕ→ℂ}{q:I→ℕ→Tan d X}(T:∀i,IncomingBranch d hd y labels H X (q i)):
    ∃S:CanonicalBoundaryChart d y H X q₀,
      ∀i w,w∈closure (cap d y H S.e)→
        Real.exp (matedGreen d y (T i).H₁ w)<Real.exp ((T i).ξ)∧
        Real.exp (matedGreen d y H w)<(T i).t:=by
  have hyM:y∈multibrotSet d:=(isClosed_multibrotSet d).frontier_subset hy
  have hSame(i:I):(T i).H₁ ''filledJuliaSet d y=H ''filledJuliaSet d y:=by
    calc (T i).H₁ ''filledJuliaSet d y=(T i).H₁ ''((T i).C ''filledJuliaSet d y):=
      congrArg (fun K:Set ℂ=>(T i).H₁ ''K) (T i).core.symm
      _=H ''filledJuliaSet d y:=by
        rw[image_image]
        exact image_congr (fun z _=>(T i).align z)
  obtain ⟨δ,hδ,hFit⟩:=actual_finite_corrected_recenter_room hd hyM H
    (fun i=>(T i).H₁) hSame hX hKX (fun i=>(T i).ξ) (fun i=>(T i).t)
    (fun i=>(T i).ξpos) (fun i=>(T i).tpos)
  let s₀:=δ/2
  let ξ₀:=δ/4
  let ξext:=3*δ/4
  have hs₀:0<s₀:=by dsimp[s₀];positivity
  have hξ₀:0<ξ₀:=by dsimp[ξ₀];positivity
  have hξs:ξ₀<s₀:=by dsimp[ξ₀,s₀];linarith
  have hsExt:s₀<ξext:=by dsimp[s₀,ξext];linarith
  have hsδ:s₀<δ:=by dsimp[s₀];linarith
  have heδ:ξext<δ:=by dsimp[ξext];linarith
  let X₀:=cap d y H s₀
  obtain ⟨hXo,_,hXb',_,hXcl,hXz⟩:=actual_mated_open_cap hd hyM H hs₀
  have hXz':(0:ℂ)∈X₀:=hH0 ▸ hXz
  have hXclX:closure X₀⊆X:=(hFit s₀ hs₀ hsδ).1
  have hSub:X₀⊆X:=subset_closure.trans hXclX
  let p₀:=tanRestrict hSub q₀
  have hpBase:EqOn (fn p₀) (conjugateIter d y H) (closure X₀):=by
    intro z hz
    rw[fn_tanRestrict_eq hSub _ hz]
    exact hBase (hXclX hz)
  have hCap:cap d y H ξ₀⊆X₀:=fun z hz=>hz.trans hξs
  have hRoom:closure X₀⊆cap d y H ξext:=fun z hz=>(hXcl hz).trans_lt hsExt
  have hExtX:cap d y H ξext⊆X:=subset_closure.trans ((hFit ξext (hs₀.trans hsExt) heδ).1)
  have hExt:DifferentiableOn ℂ (conjugateIter d y H) (cap d y H ξext):=
    ((fn_diff q₀).1.mono hExtX).congr (fun z hz=>(hBase (hExtX hz)).symm)
  obtain ⟨E,Ht,Bnd,Cnd,A',A,Ch,hEp,hE21,hE10,hE0,hA',hA,hOrd,hC0,hC1,hC2,hCh,
    A0,B0,C0,Γ,hComp₀,hRet₀,hComp₁,hRet₁,Ψ,hΨ,hΨ0,hDΨ,hDΨV,hLiteral,hDΨAll,hΨClass⟩:=
    actual_boundary_nondegenerate_any_common_scalar_literal hd hy hH hH0 hHybrid
      hXo hXb' hXz' hξ₀ (hξs.trans hsExt) hCap hRoom hExt p₀ hpBase hJet
  obtain ⟨α,hLit,hFac⟩:=hLiteral
  let s:=E 0
  let ξ:ℝ:=(Cnd 1+E 0)/2
  have hCξ:Cnd 1<ξ:=by dsimp[ξ];linarith
  have hξs':ξ<s:=by dsimp[ξ,s];linarith
  have hsExt':s<ξext:=hE0.trans (hξs.trans hsExt)
  let V:=cap d y H s
  have hVcl:closure V⊆X₀:=fun z hz=>
    ((actual_mated_open_cap hd hyM H (hEp 0)).2.2.2.2.1 hz).trans_lt (hE0.trans hξs)
  let hV:V⊆X:=A0.sub.trans hSub
  have hVbase:tanRestrict hV q₀=tanRestrict A0.sub p₀:=by
    apply Subtype.ext
    ext z
    rfl
  let P:Projection d y H V (tanRestrict hV q₀) A' A (Ht 1) (Bnd 1) (Cnd 1) (E 1) (Ch 1):=
    B0
  have hVclX:closure V⊆X:=hVcl.trans hSub
  have hPV:EqOn (fn (tanRestrict hV q₀)) (conjugateIter d y H) (closure V):=by
    intro z hz
    rw[fn_tanRestrict_eq hV _ hz]
    exact hBase (hVclX hz)
  let S:CanonicalBoundaryChart d y H X q₀:={
    s:=s,ξ:=ξ,ξext:=ξext,a':=A',a:=A,h:=Ht 1,b:=Bnd 1,c:=Cnd 1,e:=E 1,
    sPos:=hEp 0,aPos:=hA',lower:=hA,aH:=(hOrd 1).1,hB:=(hOrd 1).2.2.1,bC:=(hOrd 1).2.2.2.1,
    cξ:=hCξ,aCd:=(hOrd 1).2.2.2.2.1,cde:=(hOrd 1).2.2.2.2.2,eh:=(hOrd 1).2.1,
    ξs:=hξs',sExt:=hsExt',sub:=hV,closureSub:=hVclX,base:=hPV,HolExt:=hExt,
    χ:=Ch 1,χDiff:=(hCh 1).1,χRange:=(hCh 1).2.1,low:=(hCh 1).2.2.1,
    plateau:=(hCh 1).2.2.2.1,high:=(hCh 1).2.2.2.2,P:=P,α:=α,Ψ:=Ψ,
    literal:=hLit,
    scalar:=hΨ,scalar0:=hΨ0,
    transv:=hDΨ,
    transvCommon:=by intro Z hZ hVZ;exact hDΨAll hZ hVZ,
    fixed:=hΨClass}
  refine ⟨S,?_⟩
  exact (hFit (E 1) (hEp 1) (hE10.trans (hE0.trans (hξs.trans hsδ)))).2
end GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartAfterFiniteLimits
