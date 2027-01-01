/- Fill the already chosen genuine physical marked annular end,
retaining all its exact data. Unlike a fresh arbitrary filled-end
existence choice, the original Sys height, projection and exterior
coordinates are literally those used by the sewn disk. -/
module
public import GeneralMultibrot.ActualFilledEndExistence
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.ActualUniversalEndFilledChart GeneralMultibrot.ActualFilledEndFilter
open GeneralMultibrot.ActualFilledEndData
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

theorem actual_filled_end_from_marked {K Y:Set ℂ}
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKn:K.Nonempty)
    (hY:IsOpen Y)(hYK:Y⊆Kᶜ){φ θ P:ℂ→ℂ}{h:ℝ}
    (E:ExteriorPair K φ θ)(U:UniversalEnd Y (𝓝ˢ K) θ P h):
    ∃ A:FilledEnd Y K,A.φ=φ∧A.θ=θ∧A.P=P∧A.h=h:=by
  obtain ⟨D,C,Q,J,hDo,hDb,hHomeo,hCc,hCD,hQd,hQn,hQC,hCap,hJd,hJb,hJP⟩:=
    actual_universal_end_filled_chart hK hKc hKn hY hYK E U
  obtain ⟨H,V,hVj,hKV,hHC,hHV,hHd,hQH,y,hy,hyh,hJl⟩:=hCap
  have hDs:IsSimplyConnected D:=by
    obtain ⟨r,hr,⟨e⟩⟩:=hHomeo
    exact e.toHomotopyEquiv.simplyConnectedSpace_iff.mp ((convex_ball (0:ℂ) r).isSimplyConnected ⟨0,mem_ball_self hr⟩)
  obtain ⟨hLow,hOnto⟩:=actual_filled_lower_filter (φ:=φ) hy hyh U hHC hKV hVj.isOpen hQH hJb hJP hJl
  have hQout:MapsTo Q (D\C) Y:=(actual_exact_filled_obstacle_preimage U.af hCD hQC hJb hJP).1
  let A:FilledEnd Y K:={
    φ:=φ, θ:=θ, P:=P, h:=h, ext:=E, U:=U, D:=D, C:=C, V:=V, Q:=Q, J:=J, H:=H,
    Dopen:=hDo, Dbounded:=hDb, Dsimply:=hDs, Ccompact:=hCc, CD:=hCD,
    Qdiff:=hQd, Qregular:=hQn, Qcap:=hQC, Vjordan:=hVj, KV:=hKV, HC:=hHC,
    HV:=hHV, Hdiff:=hHd, QH:=hQH, Jdiff:=hJd, Jbij:=hJb, Jproj:=hJP,
    low:=hLow, onto:=hOnto, exterior:=hQout }
  exact ⟨A,rfl,rfl,rfl,rfl⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
