/- The literal scalar of the common moved family, with one fixed
linear functional α, is analytic, uniformly bounded, and pointwise
converges to the SAME canonical base scalar Ψ. Its fixed direction
of transversality is selected from the actual base derivative. -/
module
public import GeneralMultibrot.BanachAnalytic
public import GeneralMultibrot.ActualPrimitiveCommonMovedBoundaryFamily
public import GeneralMultibrot.ActualPrimitiveMovingScalarUniformTransverse
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartAfterFiniteLimits
open GeneralMultibrot.ActualPrimitiveCommonMovedBoundaryFamily
open GeneralMultibrot.ActualPrimitiveMovingScalarUniformTransverse
namespace GeneralMultibrot.ActualPrimitiveCommonMovedScalarData
set_option autoImplicit false
set_option maxHeartbeats 4000000

def moved_residual {d:ℕ}{hd:2≤d}{y:ℂ}{H:ℂ≃ₜℂ}{X:Set ℂ}{q₀:Tan d X}
    {S:CanonicalBoundaryChart d y H X q₀}{labels:ℕ→ℂ}(M:CommonMovedFamily hd S labels)
    (j:ℕ)(q:Tan d (cap d y H S.s)):Tan d (cap d y H S.e):=
  tanRestrict S.P.sub q-M.g j q

def moved_scalar {d:ℕ}{hd:2≤d}{y:ℂ}{H:ℂ≃ₜℂ}{X:Set ℂ}{q₀:Tan d X}
    {S:CanonicalBoundaryChart d y H X q₀}{labels:ℕ→ℂ}(M:CommonMovedFamily hd S labels)
    (j:ℕ)(q:Tan d (cap d y H S.s)):ℂ:=S.α (moved_residual M j q)

theorem actual_common_moved_scalar_data
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}(hH0:H 0=0){X:Set ℂ}{q₀:Tan d X}
    {S:CanonicalBoundaryChart d y H X q₀}{labels:ℕ→ℂ}(M:CommonMovedFamily hd S labels):
    ∃B:ℝ,0≤B∧
      (AnalyticOnNhd ℂ S.Ψ (ball (tanRestrict S.sub q₀) M.r))∧
      (∀j,AnalyticOnNhd ℂ (moved_residual M j) (ball (tanRestrict S.sub q₀) M.r))∧
      (∀j,AnalyticOnNhd ℂ (moved_scalar M j) (ball (tanRestrict S.sub q₀) M.r))∧
      (∀j q,q∈ball (tanRestrict S.sub q₀) M.r→‖moved_scalar M j q‖≤B)∧
      (∀q∈ball (tanRestrict S.sub q₀) M.r,Tendsto (fun j=>moved_scalar M j q) atTop (𝓝 (S.Ψ q)))∧
      ∃v:Tan d (cap d y H S.s),fderiv ℂ S.Ψ (tanRestrict S.sub q₀) v≠0:=by
  let p₀:=tanRestrict S.sub q₀
  let V:=cap d y H S.s
  let W:=cap d y H S.e
  have he:0<S.e:=by
    have hc:0<S.c:=S.aPos.trans (S.lower.trans (S.aH.trans (S.hB.trans S.bC)))
    exact (div_pos hc (by positivity)).trans S.cde
  obtain ⟨hWo,_,_,_,_,hW0⟩:=actual_mated_open_cap hd hy H he
  letI:CompleteSpace (Tan d W):=complete (by omega) hWo (hH0 ▸ hW0)
  let ρ:=tanRestrict (d:=d) S.P.sub
  let B:ℝ:=‖S.α‖*(‖ρ‖*(‖p₀‖+M.r)+M.Bound)
  have hB:0≤B:=by
    have hr:=M.rPos
    have hM:=M.BoundPos
    dsimp[B]
    positivity
  have hBase:AnalyticOnNhd ℂ S.Ψ (ball p₀ M.r):=by
    intro q hq
    have hP:=GeneralMultibrot.BanachAnalytic.analytic_of_diff isOpen_ball S.P.projDiff q (M.room hq)
    have hα:AnalyticAt ℂ (fun q:Tan d V=>S.α (ρ q-S.P.proj q)) q:=
      (S.α.analyticAt _).comp ((ρ.analyticAt _).sub hP)
    exact hα.congr (Eventually.of_forall (fun q=>(S.literal q).symm))
  have hR(j:ℕ):AnalyticOnNhd ℂ (moved_residual M j) (ball p₀ M.r):=by
    intro q hq
    exact (ρ.analyticAt _).sub (GeneralMultibrot.BanachAnalytic.analytic_of_diff isOpen_ball (M.ana j) q hq)
  have hF(j:ℕ):AnalyticOnNhd ℂ (moved_scalar M j) (ball p₀ M.r):=
    fun q hq=>(S.α.analyticAt _).comp (hR j q hq)
  have hBound(j:ℕ)(q:Tan d V)(hq:q∈ball p₀ M.r):‖moved_scalar M j q‖≤B:=by
    have hqn:‖q‖≤‖p₀‖+M.r:=by
      have ht:=norm_add_le (q-p₀) p₀
      rw[sub_add_cancel] at ht
      have he:‖q-p₀‖<M.r:=by simpa[dist_eq_norm] using mem_ball.1 hq
      linarith
    have hρ:‖ρ q‖≤‖ρ‖*(‖p₀‖+M.r):=
      (ρ.le_opNorm q).trans (mul_le_mul_of_nonneg_left hqn (norm_nonneg _))
    have hR':‖ρ q-M.g j q‖≤‖ρ‖*(‖p₀‖+M.r)+M.Bound:=
      (norm_sub_le _ _).trans (add_le_add hρ (M.bounded j q hq))
    exact (S.α.le_opNorm _).trans (mul_le_mul_of_nonneg_left hR' (norm_nonneg _))
  have hPt(q:Tan d V)(hq:q∈ball p₀ M.r):Tendsto (fun j=>moved_scalar M j q) atTop (𝓝 (S.Ψ q)):=by
    rw[S.literal]
    exact S.α.continuous.continuousAt.tendsto.comp (tendsto_const_nhds.sub (M.pointwise q hq))
  obtain ⟨v,hv⟩:∃v:Tan d V,fderiv ℂ S.Ψ p₀ v≠0:=by
    by_contra! hn
    exact S.transv (by ext v;exact hn v)
  exact ⟨B,hB,hBase,hR,hF,hBound,hPt,v,hv⟩
end GeneralMultibrot.ActualPrimitiveCommonMovedScalarData
