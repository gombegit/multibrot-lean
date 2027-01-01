/- Extract the actual small canonical scalar witnesses from each
selected incoming boundary diagonal of the same moved family, and
compare their physical orders by the supplied actual same-core
canonical-weight theorem. -/
module
public import GeneralMultibrot.ActualPrimitiveFiniteMovedCanonicalWeights
public import GeneralMultibrot.ActualPrimitiveFixedMovedAttractingSeedFamily
public import GeneralMultibrot.ActualPrimitiveDiagonalMovingProjectorJoint
@[expose] public section
noncomputable section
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
open GeneralMultibrot.ActualPrimitiveFixedMovedAttractingSeedFamily
open GeneralMultibrot.ActualPrimitiveDiagonalMovingProjectorJoint
open GeneralMultibrot.ActualPrimitiveFiniteMovedCanonicalWeights
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
namespace GeneralMultibrot.ActualPrimitiveFiniteAttractingCanonicalSeedWeights
set_option autoImplicit false
set_option maxHeartbeats 6000000

def AttractingSeedWitness {d:ℕ}{V O:Set ℂ}(y w:ℂ)(q:Tan d V)(F:Tan d V→ℂ):Prop:=
    ∃Hstar:ℂ≃ₜℂ,∃βstar:BeltramiCoeff,
      IsQCAnalytic Hstar βstar∧Hstar 0=0∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ Hstar z)∧
      EqOn (fn q) (conjugateIter d y Hstar) O∧
      ∃s>0,∃hV:cap d y Hstar s⊆V,
      ∃ξfix μ:Tan d (cap d y Hstar s)→ℂ,
        AnalyticAt ℂ ξfix (tanRestrict hV q)∧ξfix (tanRestrict hV q)=Hstar w∧
        (∀ᶠ p in 𝓝 (tanRestrict hV q),fn p (ξfix p)=ξfix p∧ξfix p∈cap d y Hstar s)∧
        (∀p,μ p=deriv (fn p) (ξfix p))∧
        AnalyticAt ℂ μ (tanRestrict hV q)∧μ (tanRestrict hV q)=(d:ℂ)*w^(d-1)∧
        (∀p,F p=μ (tanRestrict hV p)-(d:ℂ)*w^(d-1))

theorem actual_finite_attracting_canonical_seed_weights
    {I:Type*}[Finite I]{d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    {X:Set ℂ}{q₀:Tan d X}
    {S:CanonicalBoundaryChart d y H X q₀}{labels:ℕ→ℂ}
    (hl:∀j,labels j∈multibrotSet d)(hl0:∀j,labels j≠0)
    {w:ℕ→ℂ}(hw:∀j,criticalIter d (labels j) (w j)=w j)(hw0:∀j,w j≠0)
    (hwAtt:∀j,‖(d:ℂ)*(w j)^(d-1)‖<1)(hll:Tendsto labels atTop (𝓝 y))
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
    (hCompare:∀j i Fj,AttractingSeedWitness (O:=cap d y H S.e) (labels j) (w j) (q (c i j)) Fj→
        analyticOrderNatAt (Fj∘q) (c i j)=m i j):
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
    have hCanon:=actual_attracting_seed_family_from_diagonal_data hd hy hl hl0 hw hw0 hwAtt hll hH hH0
      hVo (hH0 ▸ hV0) hVb (S.base.mono subset_closure)
      S.aPos S.lower S.aH S.hB S.bC S.aCd S.cde S.eh S.low S.plateau S.high S.P
      isOpen_ball (mem_ball_self M.rPos) M.room (hqLim i) M.g M.data M.joint M.GExt hFormulaJoint hDi
    filter_upwards[hCanon] with j hj
    obtain ⟨Hstar,βstar,hStar,hStar0,hStarHy,hStarConj,Fj,hFj,hFj0,hFjD,hFjClass,hWitness⟩:=hj
    exact ⟨Fj,hFj,hFj0,hFjD,hFjClass,hCompare j i Fj
      ⟨Hstar,βstar,hStar,hStar0,hStarHy,hStarConj,hWitness⟩⟩
  exact actual_finite_moved_canonical_weights hd hy hH0 M hq hq₀ hc (eventually_all.2 hSeed)
end GeneralMultibrot.ActualPrimitiveFiniteAttractingCanonicalSeedWeights
