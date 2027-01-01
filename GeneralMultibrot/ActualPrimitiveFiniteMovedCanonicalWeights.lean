/- Every selected actual incoming branch has its own genuine
canonical local scalar, but all moved weights belong to the SAME
common moved family. Uniform transversality and Banach unit
division identify the physical analytic orders, simultaneously
for finitely many selected roots. -/
module
public import GeneralMultibrot.ActualPrimitiveCommonMovedScalarData
public import GeneralMultibrot.ActualPrimitiveMovingScalarCanonicalWeight
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartAfterFiniteLimits
open GeneralMultibrot.ActualPrimitiveCommonMovedBoundaryFamily
open GeneralMultibrot.ActualPrimitiveCommonMovedScalarData
open GeneralMultibrot.ActualPrimitiveMovingScalarUniformTransverse
open GeneralMultibrot.ActualPrimitiveMovingScalarCanonicalWeight
namespace GeneralMultibrot.ActualPrimitiveFiniteMovedCanonicalWeights
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_finite_moved_canonical_weights
    {I:Type*}[Finite I]{d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}(hH0:H 0=0){X:Set ℂ}{q₀:Tan d X}
    {S:CanonicalBoundaryChart d y H X q₀}{labels:ℕ→ℂ}(M:CommonMovedFamily hd S labels)
    {c₀:ℂ}{q:ℂ→Tan d (cap d y H S.s)}
    (hq:AnalyticAt ℂ q c₀)(hq₀:q c₀=tanRestrict S.sub q₀)
    {c:I→ℕ→ℂ}(hc:∀i,Tendsto (c i) atTop (𝓝 c₀))
    {m:I→ℕ→ℕ}
    (hCanonical:∀ᶠ j in atTop,∀i:I,∃Fj:Tan d (cap d y H S.s)→ℂ,
      AnalyticAt ℂ Fj (q (c i j))∧Fj (q (c i j))=0∧fderiv ℂ Fj (q (c i j))≠0∧
      (∀ᶠ p in 𝓝 (q (c i j)),Fj p=0→M.g j p=tanRestrict S.P.sub p)∧
      analyticOrderNatAt (Fj∘q) (c i j)=m i j):
    ∀ᶠ j in atTop,∀i:I,analyticOrderNatAt (fun z=>moved_scalar M j (q z)) (c i j)=m i j:=by
  classical
  letI:Fintype I:=Fintype.ofFinite I
  obtain ⟨hVo,_,_,_,_,hV0⟩:=actual_mated_open_cap hd hy H S.sPos
  letI:CompleteSpace (Tan d (cap d y H S.s)):=complete (by omega) hVo (hH0 ▸ hV0)
  obtain ⟨B,hB,hBase,hR,hF,hBound,hPt,v,hv⟩:=actual_common_moved_scalar_data hd hy hH0 M
  let p₀:=tanRestrict S.sub q₀
  let a:=fderiv ℂ S.Ψ p₀ v
  have ha:0<‖a‖:=norm_pos_iff.2 hv
  obtain ⟨r,hr,hrR,hClose⟩:=actual_moving_scalar_uniform_transverse M.rPos hB
    (fun j=>(hF j).differentiableOn) hBound hBase.differentiableOn hPt (v:=v)
    (ε:=‖a‖/2) (by positivity)
  have hRoom:∀ᶠ j in atTop,∀i:I,q (c i j)∈ball p₀ r:=
    eventually_all.2 (fun i=>(by
      have hQt:Tendsto (fun j=>q (c i j)) atTop (𝓝 p₀):=by
        dsimp only [p₀]
        rw[←hq₀];exact hq.continuousAt.tendsto.comp (hc i)
      exact hQt.eventually_mem (ball_mem_nhds _ hr)))
  have hAnalytic:∀ᶠ j in atTop,∀i:I,AnalyticAt ℂ q (c i j):=
    eventually_all.2 (fun i=>(hc i).eventually hq.eventually_analyticAt)
  filter_upwards[hClose,hRoom,hAnalytic,hCanonical] with j hj hJroom hJa hJC i
  obtain ⟨Fj,hFj,hFj0,hFjD,hClass,hCanonWeight⟩:=hJC i
  have hDG:fderiv ℂ (moved_scalar M j) (q (c i j))≠0:=by
    intro hzero
    have he:=hj _ (hJroom i)
    simp[hzero] at he
    linarith
  have hG:=hF j _ (ball_subset_ball hrR (hJroom i))
  have hInc:∀ᶠ p in 𝓝 (q (c i j)),Fj p=0→moved_scalar M j p=0:=
    hClass.mono fun p hp hzero=>by simp[moved_scalar,moved_residual,hp hzero]
  have hEq:=actual_moving_scalar_canonical_weight (hJa i) hFj hG hFj0 hFjD hDG hInc
  exact (congrArg ENat.toNat hEq).trans hCanonWeight
end GeneralMultibrot.ActualPrimitiveFiniteMovedCanonicalWeights
