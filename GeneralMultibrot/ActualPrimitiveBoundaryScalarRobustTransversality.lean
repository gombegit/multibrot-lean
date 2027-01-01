/- A fixed polynomial high-jet direction gives transversality
throughout a smaller operating ball, after restriction from EVERY
bounded actual common source. The direction is chosen before the
second chart. This repairs the distinction between the chart base
p₀ and an arbitrary weak limit p in its operating ball. Source only. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryScalarChartPacket
public import GeneralMultibrot.ActualPrimitiveMatedCapExtendedDirection
public import GeneralMultibrot.ActualPrimitiveRungeExactJetDirection
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Asymptotics Polynomial
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveMatedCapRungeTransversality
open GeneralMultibrot.ActualPrimitiveMatedCapExtendedDirection
open GeneralMultibrot.ActualPrimitiveRungeExactJetDirection
open GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
open GeneralMultibrot.ActualPrimitiveBoundaryScalarChartPacket
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetRadiusShrink
open GeneralMultibrot.ActualReturnDiskNormalForm
namespace GeneralMultibrot.ActualPrimitiveBoundaryScalarRobustTransversality
set_option maxHeartbeats 6000000

theorem actual_common_polynomial_transverse_cap_direction
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    (H:ℂ≃ₜℂ)(hH0:H 0=0){e t:ℝ}(he:0<e)(het:e<t)
    (L:Tan d (cap d y H e)→L[ℂ]ℂ)
    (hL:L.comp (tanRestrict (show cap d y H e⊆cap d y H t from fun z hz=>hz.trans het))≠0):
    ∃a:ℂ,∃P:ℂ[X],∃v:Tan d (cap d y H e),
      (∀z:closure (cap d y H e),v.1 z=a+(z:ℂ)^(d+1)*P.eval (z:ℂ))∧L v≠0:=by
  let U:=cap d y H t
  let V:=cap d y H e
  let ρ:=tanRestrict (d:=d) (show V⊆U from fun z hz=>hz.trans het)
  have hDir:∃q:Tan d U,L (ρ q)≠0:=by
    by_contra! h
    apply hL
    ext q
    exact h q
  obtain ⟨q,hq⟩:=hDir
  obtain ⟨F,hF,hFq,hJet⟩:=q.2
  obtain ⟨hUo,hUs,hUb,hUk,hUcl,hUzero⟩:=actual_mated_open_cap hd hy H (he.trans het)
  obtain ⟨hVo,hVs,hVb,hVk,hVcl,hVzero⟩:=actual_mated_open_cap hd hy H he
  have h0U:(0:ℂ)∈U:=hH0 ▸ hUzero
  have h0V:(0:ℂ)∈V:=hH0 ▸ hVzero
  have hCl:closure V⊆U:=fun z hz=>(hVcl hz).trans_lt het
  obtain ⟨C⟩:=actual_disk_coordinates hUo hUs hUb h0U
  obtain ⟨w,hw,hMax⟩:=hVk.exists_isMaxOn ⟨0,subset_closure h0V⟩
    (C.ψd.continuousOn.norm.mono hCl)
  let r:ℝ:=(‖C.ψ w‖+1)/2
  have hρ1:‖C.ψ w‖<1:=mem_ball_zero_iff.1 (C.ψb.mapsTo (hCl hw))
  have hr:0<r:=by dsimp[r];positivity
  have hr1:r<1:=by dsimp[r];linarith
  have hRoom:closure V⊆C.φ ''ball 0 r:=by
    intro z hz
    have hb:‖C.ψ z‖≤‖C.ψ w‖:=hMax hz
    exact ⟨C.ψ z,mem_ball_zero_iff.2 (hb.trans_lt (show ‖C.ψ w‖<r by dsimp[r];linarith only [hρ1])),C.left z (hCl hz)⟩
  have hFull:IsPreconnected (closure V)ᶜ:=(actual_mated_green_closed_cap_full hd hy H he).2
  obtain ⟨ε,hε,hBall⟩:=Metric.eventually_nhds_iff_ball.1 (L.continuous.continuousAt.eventually_ne hq)
  letI:CompactSpace (closure V):=isCompact_iff_compactSpace.1 hVk
  obtain ⟨P,hP⟩:=actual_exact_jet_polynomial_approximation (K:=closure V)
    isClosed_closure hFull C.φd C.φb.injOn hUo h0U hF.differentiableOn C.φb.mapsTo
    hr hr1 hRoom (Nat.zero_lt_succ d) hJet hε
  obtain ⟨v,hv⟩:=actual_polynomial_direction (d:=d) (X:=V) hVb (F 0) P
  have hNorm:‖v-ρ q‖≤ε/2:=by
    change ‖(v-ρ q).1‖≤ε/2
    apply (BoundedContinuousFunction.norm_le (half_pos hε).le).2
    intro z
    change ‖v.1 z-(ρ q).1 z‖≤ε/2
    rw[hv,tanRestrict_apply,hFq]
    exact hP z z.2
  have hNear:v∈ball (ρ q) ε:=mem_ball.2 (by rw[dist_eq_norm];exact hNorm.trans_lt (half_lt_self hε))
  exact ⟨F 0,P,v,hv,hBall v hNear⟩

theorem actual_boundary_scalar_robust_restricted_derivative
    {d:ℕ}(hd:2≤d)(X:CopyCorridorRoomChart d hd)(D:BoundaryScalarDatum X):
    ∃r:ℝ,0<r∧r≤D.r∧
      ∀p∈ball D.p₀ r,∀{Z:Set ℂ},Bornology.IsBounded Z→
        ∀hV:cap d X.a X.J.symm D.e⊆Z,
          (fderiv ℂ D.Ψ p).comp (tanRestrict hV)≠0:=by
  let V:=cap d X.a X.J.symm D.e
  let U:=cap d X.a X.J.symm D.ξext
  have he:0<D.e:=D.Epos.trans (D.Eh.trans (D.hb.trans (D.bc.trans D.ce)))
  have hU:Bornology.IsBounded U:=(actual_mated_open_cap hd X.connectedLabel X.J.symm (he.trans D.eξ)).2.2.1
  have hL: (fderiv ℂ D.Ψ D.p₀).comp
      (tanRestrict (show V⊆U from fun z hz=>hz.trans D.eξ))≠0:=
    D.transverse hU _
  obtain ⟨a,P,v,hv,hv0⟩:=actual_common_polynomial_transverse_cap_direction hd X.connectedLabel
    X.J.symm D.H0 he D.eξ (fderiv ℂ D.Ψ D.p₀) hL
  have hDiff:ContinuousAt (fun p=>fderiv ℂ D.Ψ p v) D.p₀:=
    ((D.analytic D.p₀ (mem_ball_self D.rpos)).fderiv.continuousAt.clm_apply continuousAt_const)
  obtain ⟨s,hs,hNear⟩:=Metric.eventually_nhds_iff_ball.1 (hDiff.eventually_ne hv0)
  let r:=min D.r s
  refine ⟨r,lt_min D.rpos hs,min_le_left _ _,?_⟩
  intro p hp Z hZ hV
  have hp':p∈ball D.p₀ s:=ball_subset_ball (min_le_right _ _) hp
  obtain ⟨w,hw⟩:=actual_polynomial_direction (d:=d) hZ a P
  have heq:tanRestrict hV w=v:=by
    apply Subtype.ext
    ext z
    rw[tanRestrict_apply,hw,hv]
  intro he0
  have hv':fderiv ℂ D.Ψ p v=0:=by
    rw[←heq]
    exact congrFun (congrArg DFunLike.coe he0) w
  exact hNear p hp' hv'

structure RobustBoundaryScalarDatum {d:ℕ}{hd:2≤d}(X:CopyCorridorRoomChart d hd) where
  datum:BoundaryScalarDatum X
  rOp:ℝ
  radiusOp:X.model.R<rOp
  rOpLe:rOp≤datum.r
  transverseAll:∀p∈ball datum.p₀ rOp,∀{Z:Set ℂ},Bornology.IsBounded Z→
    ∀hV:cap d X.a X.J.symm datum.e⊆Z,
      (fderiv ℂ datum.Ψ p).comp (tanRestrict hV)≠0

theorem actual_robust_boundary_scalar_good_radius_at_height {d:ℕ}(hd:2≤d)
    (X:CopyCorridorRoomChart d hd)(hy:X.a∈frontier (multibrotSet d))
    (hJet:(deriv X.frame.source.φ 0)^d=X.frame.ω*deriv X.frame.target.φ 0)
    {height:ℝ}(hHeight:0<height):
    ∃τ:ℝ,∃hτ:0<τ,∃hle:τ≤X.model.R,
      ∃D:RobustBoundaryScalarDatum (shrinkCopyCorridorChart X τ hτ hle),D.datum.height=height:=by
  obtain ⟨r,hr,hle,D,hDHeight⟩:=actual_boundary_scalar_good_radius_at_height hd X hy hJet hHeight
  obtain ⟨s,hs,hsD,hS⟩:=actual_boundary_scalar_robust_restricted_derivative hd
    (shrinkCopyCorridorChart X r hr hle) D
  let τ:=min r (s/2)
  have hτ:0<τ:=lt_min hr (half_pos hs)
  have hτR:τ≤X.model.R:=(min_le_left _ _).trans hle
  have hτs:τ<s:=(min_le_right _ _).trans_lt (half_lt_self hs)
  have hτD:τ<D.r:=hτs.trans_le hsD
  let E:BoundaryScalarDatum (shrinkCopyCorridorChart X τ hτ hτR):=
    ⟨D.boundary,D.jet,D.β,D.Hqc,D.H0,D.HAE,D.e,D.h,D.b,D.c,D.a',D.a,D.E,D.r,D.ξext,D.height,D.χ,
      D.Epos,D.Eh,D.hb,D.bc,D.ce,D.apos,D.aa,D.cad,D.cEd,D.χsmooth,D.χrange,D.χlow,D.χmid,D.χhigh,
      D.rpos,hτD,D.eξ,D.ξheight,D.room,D.extRoom,D.hol,D.conjugateJet,D.p₀,D.base,D.conjugateBase,D.P,D.Ψ,D.α,D.analytic,D.zero,D.literal,
      D.transverse,D.fixed,D.rP⟩
  exact ⟨τ,hτ,hτR,⟨E,s,hτs,hsD,hS⟩,hDHeight⟩

theorem actual_robust_boundary_scalar_good_radius {d:ℕ}(hd:2≤d)
    (X:CopyCorridorRoomChart d hd)(hy:X.a∈frontier (multibrotSet d))
    (hJet:(deriv X.frame.source.φ 0)^d=X.frame.ω*deriv X.frame.target.φ 0):
    ∃τ:ℝ,∃hτ:0<τ,∃hle:τ≤X.model.R,
      Nonempty (RobustBoundaryScalarDatum (shrinkCopyCorridorChart X τ hτ hle)):=by
  obtain ⟨τ,hτ,hle,D,_⟩:=actual_robust_boundary_scalar_good_radius_at_height hd X hy hJet (height:=1) zero_lt_one
  exact ⟨τ,hτ,hle,⟨D⟩⟩

end GeneralMultibrot.ActualPrimitiveBoundaryScalarRobustTransversality
