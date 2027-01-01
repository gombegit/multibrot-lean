/- Extract the actual small canonical scalar witnesses from each
selected incoming boundary diagonal of the same moved family, and
compare their physical orders by the supplied actual same-core
canonical-weight theorem. -/
module
public import GeneralMultibrot.ActualPrimitiveFiniteMovedCanonicalWeights
public import GeneralMultibrot.ActualPrimitiveFixedMovedBoundarySeedFamilyCanonicalRoom
public import GeneralMultibrot.ActualPrimitiveDiagonalMovingProjectorJoint
public import GeneralMultibrot.ActualPrimitiveBoundaryScalarWithCore
@[expose] public section
noncomputable section
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open Set Filter Topology Metric Complex MeasureTheory Function
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveExteriorMating
open GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartAfterFiniteLimits
open GeneralMultibrot.ActualPrimitiveCommonMovedBoundaryFamily
open GeneralMultibrot.ActualPrimitiveCommonMovedScalarData
open GeneralMultibrot.ActualPrimitiveFixedMovedBoundarySeedFamilyCanonicalRoom
open GeneralMultibrot.ActualPrimitiveDiagonalMovingProjectorJoint
open GeneralMultibrot.ActualPrimitiveFiniteMovedCanonicalWeights
open GeneralMultibrot.ActualPrimitiveBoundaryScalarWithCore
namespace GeneralMultibrot.ActualPrimitiveFiniteBoundaryCoreSeedWeights
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem actual_finite_boundary_core_seed_weights
    {I:Type*}[Finite I]{d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    {X:Set ℂ}{q₀:Tan d X}
    {S:CanonicalBoundaryChart d y H X q₀}{labels:ℕ→ℂ}
    (hl:∀j,labels j∈frontier (multibrotSet d))(hll:Tendsto labels atTop (𝓝 y))
    (M:CommonMovedFamily hd S labels)
    {c₀:ℂ}{q:ℂ→Tan d (cap d y H S.s)}
    (hq:AnalyticAt ℂ q c₀)(hq₀:q c₀=tanRestrict S.sub q₀)
    {c:I→ℕ→ℂ}(hc:∀i,Tendsto (c i) atTop (𝓝 c₀))
    {m:I→ℕ→ℕ}
    (hDiag:∀ᶠ j in atTop,∀i:I,
      M.g j (q (c i j))=tanRestrict S.P.sub (q (c i j))∧
      ∀z,S.c/(d:ℝ)<greenPotential d (labels j) z→
        S.P.Φ (q (c i j)) (H (cross d hd (labels j) y z))=
          M.u (j,q (c i j))*(M.D (j,q (c i j)) (M.R j z)-M.D (j,q (c i j)) (M.R j 0)))
    (hCompare:∀ᶠ j in atTop,∀i (B:BoundaryScalar d (labels j) (cap d y H S.s) (q (c i j))),
        B.O=cap d y H S.e→analyticOrderNatAt (B.eval∘q) (c i j)=m i j):
    ∀ᶠ j in atTop,∀i:I,analyticOrderNatAt (fun z=>moved_scalar M j (q z)) (c i j)=m i j:=by
  classical
  letI:Fintype I:=Fintype.ofFinite I
  obtain ⟨hVo,_,hVb,_,_,hV0⟩:=actual_mated_open_cap hd hy H S.sPos
  let p₀:=tanRestrict S.sub q₀
  have hqLim(i:I):Tendsto (fun j=>q (c i j)) atTop (𝓝 p₀):=by
    dsimp only [p₀]
    rw[←hq₀];exact hq.continuousAt.tendsto.comp (hc i)
  have hSeed(i:I):∀ᶠ j in atTop,∃Fj:Tan d (cap d y H S.s)→ℂ,
      AnalyticAt ℂ Fj (q (c i j))∧Fj (q (c i j))=0∧fderiv ℂ Fj (q (c i j))≠0∧
      (∀ᶠ p in 𝓝 (q (c i j)),Fj p=0→M.g j p=tanRestrict S.P.sub p)∧
      analyticOrderNatAt (Fj∘q) (c i j)=m i j:=by
    have hFormulaJoint:∀z,Joint (fun j w=>M.u (j,q (c i j))*(M.D (j,q (c i j)) (M.R j w)-M.D (j,q (c i j)) (M.R j 0))) M.G z:=by
      intro z
      let l:Filter (ℕ × ℂ):=atTop×ˢ𝓝 z
      have hIdx:Tendsto (fun p:ℕ × ℂ=>(p.1,q (c i p.1))) l (atTop×ˢ𝓝 p₀):=
        tendsto_fst.prodMk ((hqLim i).comp tendsto_fst)
      have hU:Tendsto (fun p:ℕ × ℂ=>M.u (p.1,q (c i p.1))) l (𝓝 1):=M.uLim.comp hIdx
      have hPert {w:ℂ}{Z:ℕ × ℂ→ℂ}(hZ:Tendsto Z l (𝓝 w)):
          Tendsto (fun p=>M.D (p.1,q (c i p.1)) (Z p)) l (𝓝 w):=by
        let E:ℕ × ℂ→ℂ:=fun p=>M.D (p.1,q (c i p.1)) (Z p)-Z p
        have hE:Tendsto E l (𝓝 0):=by
          rw[Metric.tendsto_nhds]
          intro ε hε
          filter_upwards[hIdx.eventually (M.Dsmall ε hε)] with p hp
          simpa[E,dist_zero_right,dist_eq_norm] using hp (Z p)
        simpa[E,sub_add_cancel,zero_add] using hE.add hZ
      have h1:=hPert (M.RJ z)
      have h0:=hPert ((M.RJ 0).at (show Tendsto Prod.fst l atTop from tendsto_fst)
        (show Tendsto (fun _:ℕ × ℂ=>0) l (𝓝 0) from tendsto_const_nhds))
      simpa only [Joint,M.G0,sub_zero,one_mul] using! hU.mul (h1.sub h0)
    have hDi:=hDiag.mono (fun _ h=>h i)
    have hCanon:=actual_boundary_seed_family_from_diagonal_data_canonical_room hd hy hl hll hH hH0
      hVo (hH0 ▸ hV0) hVb (S.base.mono subset_closure)
      S.aPos S.lower S.aH S.hB S.bC S.aCd S.cde S.eh S.low S.plateau S.high S.P
      isOpen_ball (mem_ball_self M.rPos) M.room (hqLim i) M.g M.data M.joint M.GExt hFormulaJoint hDi
    filter_upwards[hCanon,hCompare] with j hj hCmp
    obtain ⟨Hstar,βstar,hStar,hStar0,hStarHy,hStarConj,hStarCore,Fj,hFj,hFj0,hFjD,hFjClass,
      s,E₁,A',A,H₁,B₁,C₁,Ch,hE₁,hE₁H₁,hH₁B₁,hB₁C₁,hC₁s,hA',hA'A,hAC,hCE,
      hChDiff,hChRange,hChLow,hChPlat,hChHigh,hU,B0,Ψ,hΨ,hΨ0,hD,hClass,hLit⟩:=hj
    have he:0<S.e:=by
      have hc:0<S.c:=S.aPos.trans (S.lower.trans (S.aH.trans (S.hB.trans S.bC)))
      exact (div_pos hc (by positivity)).trans S.cde
    let B:BoundaryScalar d (labels j) (cap d y H S.s) (q (c i j)):={
      H:=Hstar,β:=βstar,qc:=hStar,zero:=hStar0,ae:=hStarHy,
      O:=cap d y H S.e,Oopen:=(actual_mated_open_cap hd hy H he).1,
      Osub:=S.P.sub,core:=hStarCore,conj:=hStarConj,
      s:=s,e:=E₁,a':=A',a:=A,h:=H₁,b:=B₁,c:=C₁,epos:=hE₁,
      χ:=Ch,sub:=hU,P:=B0,Ψ:=Ψ,ana:=hΨ,atZero:=hΨ0,transv:=hD,fixed:=hClass}
    have hEq:Fj=B.eval:=funext hLit
    exact ⟨Fj,hFj,hFj0,hFjD,hFjClass,hEq.symm ▸ hCmp i B rfl⟩
  exact actual_finite_moved_canonical_weights hd hy hH0 M hq hq₀ hc (eventually_all.2 hSeed)
end GeneralMultibrot.ActualPrimitiveFiniteBoundaryCoreSeedWeights
