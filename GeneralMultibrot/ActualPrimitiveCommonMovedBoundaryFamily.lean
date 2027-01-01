/- One genuine moved boundary projector family, retaining all fields
needed for true scalar-vector graph and canonical local weight
comparisons, chosen after the common finite corrected collar. -/
module
public import GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartAfterFiniteLimits
public import GeneralMultibrot.ActualPrimitiveBoundaryProjectionMovingFamilyJointData
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Function
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveExteriorMating
open GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartAfterFiniteLimits
open GeneralMultibrot.ActualPrimitiveBoundaryProjectionMovingFamilyJointData
namespace GeneralMultibrot.ActualPrimitiveCommonMovedBoundaryFamily
set_option autoImplicit false
set_option maxHeartbeats 7000000

structure CommonMovedFamily {d:ℕ}(hd:2≤d){y:ℂ}{H:ℂ≃ₜℂ}{X:Set ℂ}{q₀:Tan d X}
    (S:CanonicalBoundaryChart d y H X q₀)(labels:ℕ→ℂ) where
  pbase:ℕ→Tan d (cap d y H S.s)
  R:ℕ→ℂ≃ₜℂ
  βR:ℕ→BeltramiCoeff
  G:ℂ≃ₜℂ
  D:ℕ×Tan d (cap d y H S.s)→ℂ≃ₜℂ
  u:ℕ×Tan d (cap d y H S.s)→ℂ
  baseLim:Tendsto pbase atTop (𝓝 (tanRestrict S.sub q₀))
  RJ:∀z,Joint (fun j=>⇑(R j)) G z
  RI:∀z,Joint (fun j=>⇑((R j).symm)) G.symm z
  G0:G 0=0
  GExt:∀z∉filledJuliaSet d y,G z=H z
  baseData:∀j,IsQCAnalytic (R j) (βR j)∧R j 0=0∧
    (∀ᵐ z:ℂ,z∈filledJuliaSet d (labels j)→DifferentiableAt ℂ (R j) z)∧
    EqOn (fn (pbase j)) (conjugateIter d (labels j) (R j)) (closure (cap d y H S.s))
  Dsmall:∀ε>0,∀ᶠ i in atTop×ˢ𝓝 (tanRestrict S.sub q₀),∀z,dist (D i z) z<ε
  uLim:Tendsto u (atTop×ˢ𝓝 (tanRestrict S.sub q₀)) (𝓝 1)
  r:ℝ
  Bound:ℝ
  rPos:0<r
  BoundPos:0<Bound
  room:ball (tanRestrict S.sub q₀) r⊆ball (tanRestrict S.sub q₀) S.P.ε
  g:ℕ→Tan d (cap d y H S.s)→Tan d (cap d y H S.e)
  ana:∀j,DifferentiableOn ℂ (g j) (ball (tanRestrict S.sub q₀) r)
  bounded:∀j q,q∈ball (tanRestrict S.sub q₀) r→‖g j q‖≤Bound
  pointwise:∀q∈ball (tanRestrict S.sub q₀) r,Tendsto (fun j=>g j q) atTop (𝓝 (S.P.proj q))
  joint:∀j,∀q∈ball (tanRestrict S.sub q₀) r,∀v:ℕ→Tan d (cap d y H S.s),
    (∀n,v n∈ball (tanRestrict S.sub q₀) r)→Tendsto v atTop (𝓝 q)→
      (∀z,Joint (fun n w=>S.P.Φ (v n) w) (S.P.Φ q) z)∧
      ∀z,Joint (fun n w=>u (j,v n)*(D (j,v n) (R j w)-D (j,v n) (R j 0)))
        (fun w=>u (j,q)*(D (j,q) (R j w)-D (j,q) (R j 0))) z
  data:∀j q,q∈ball (tanRestrict S.sub q₀) r→∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,∃L:ℂ→ℂ,
    IsQCAnalytic J β∧J 0=0∧
    (∀z,J z=u (j,q)*(D (j,q) (R j z)-D (j,q) (R j 0)))∧
    (∀ᵐ z:ℂ,z∈filledJuliaSet d (labels j)→DifferentiableAt ℂ J z)∧
    EqOn (fn (g j q)) (conjugateIter d (labels j) J) (closure (cap d y H S.e))∧
    (∀z,S.c/(d:ℝ)<greenPotential d (labels j) z→L (J z)=S.P.Φ q (H (cross d hd (labels j) y z)))∧
    DifferentiableOn ℂ L (J ''{z|S.c/(d:ℝ)<greenPotential d (labels j) z})

theorem actual_common_moved_boundary_family
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈frontier (multibrotSet d))
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    (hHybrid:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z)
    {X:Set ℂ}{q₀:Tan d X}(S:CanonicalBoundaryChart d y H X q₀)
    (hJet:iteratedDeriv d (conjugateIter d y H) (H 0)=(d.factorial:ℂ))
    {labels:ℕ→ℂ}(hl:∀j,labels j∈multibrotSet d)(hlNe:∀j,labels j≠y)
    (hll:Tendsto labels atTop (𝓝 y)):
    ∃φ:ℕ→ℕ,StrictMono φ∧Nonempty (CommonMovedFamily hd S (labels∘φ)):=by
  have hyM:y∈multibrotSet d:=(isClosed_multibrotSet d).frontier_subset hy
  obtain ⟨hVo,_,hVb,_,hCl,hV0⟩:=actual_mated_open_cap hd hyM H S.sPos
  obtain ⟨φ,hφ,pbase,R,βR,G,D,u,hBaseLim,hRJ,hRI,hG0,hGExt,hBaseData,hDsmall,hU,r,hr,B,hB,hRoom,
    g,hAna,hBound,hJoint,hPt,hData⟩:=
    actual_boundary_projection_common_moving_family_joint_data hd hy hH hH0 hHybrid
      hVo (hH0 ▸ hV0) hVb (S.base.mono subset_closure) hJet
      S.aPos S.lower S.aH S.hB S.bC S.cξ S.aCd S.cde S.eh
      (fun z hz=>hz.trans S.ξs) (S.ξs.trans S.sExt)
      (fun z hz=>(hCl hz).trans_lt S.sExt) S.HolExt
      S.χDiff S.χRange S.low S.plateau S.high S.P hl hlNe hll
  refine ⟨φ,hφ,⟨{
    pbase:=pbase,R:=R,βR:=βR,G:=G,D:=D,u:=u,baseLim:=hBaseLim,RJ:=hRJ,RI:=hRI,
    G0:=hG0,GExt:=hGExt,baseData:=fun j=>⟨(hBaseData j).1,(hBaseData j).2.1,(hBaseData j).2.2.1,(hBaseData j).2.2.2.2⟩,
    Dsmall:=hDsmall,uLim:=hU,r:=r,Bound:=B,rPos:=hr,BoundPos:=hB,room:=hRoom,
    g:=g,ana:=hAna,bounded:=hBound,pointwise:=hPt,
    joint:=fun j q hq v hv ht=>⟨(hJoint j q hq v hv ht).1,(hJoint j q hq v hv ht).2.1⟩,
    data:=?_}⟩⟩
  intro j q hq
  obtain ⟨J,β,L,hQ,h0,hF,hHy,hHol,hNorm,hEq,hL,hLhol,hLI⟩:=hData j q hq
  exact ⟨J,β,L,hQ,h0,hF,hHy,hEq,hL,hLhol⟩
end GeneralMultibrot.ActualPrimitiveCommonMovedBoundaryFamily
