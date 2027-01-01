/- Private general-degree Multibrot. Split the actual filled-end
construction from its data structure to keep Lean elaboration bounded.
All proofs still use the same genuine physical charts. -/
module
public import GeneralMultibrot.ActualFilledEndDataCore
public import GeneralMultibrot.ActualFilledEndFilter
public import GeneralMultibrot.CanonicalOrdinaryInnerCollar
public import GeneralMultibrot.CanonicalBoundedDomainCover

@[expose] public section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.ActualUniversalEndFilledChart GeneralMultibrot.ActualFilledEndFilter
noncomputable section
namespace GeneralMultibrot.ActualFilledEndData
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

/-- Actual filled end existence from a physical compact full hole in
any bounded connected open domain containing a full low collar. -/
theorem actual_filled_end_exists {K Y:Set ℂ}
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hY:IsOpen Y)(hYb:IsBounded Y)(hYc:IsPreconnected Y)(hYn:Y.Nonempty)
    (hYK:Y⊆Kᶜ)(nearY:∃O,IsOpen O∧K⊆O∧O\K⊆Y):Nonempty (FilledEnd Y K):=by
  obtain ⟨φ,θ,E⟩:=exterior_pair_exists hK hKc hKf hKn
  obtain ⟨r,collar⟩:=physical_inner_collar E hYK hYb nearY
  obtain ⟨z,hz⟩:=hYn
  obtain ⟨p,Cov,_,hPs⟩:=bounded_cover hY hYb hYc hz
  obtain ⟨P,h,U⟩:=exists_universal_end hY Cov hPs collar
  obtain ⟨D,C,Q,J,hDo,hDb,hHomeo,hCc,hCD,hQd,hQn,hQC,hCap,hJd,hJb,hJP⟩:=
    actual_universal_end_filled_chart hK hKc hKn.nonempty hY hYK E U
  obtain ⟨H,V,hVj,hKV,hHC,hHV,hHd,hQH,y,hy,hyh,hJl⟩:=hCap
  have hDs:IsSimplyConnected D:=by
    obtain ⟨r,hr,⟨e⟩⟩:=hHomeo
    exact e.toHomotopyEquiv.simplyConnectedSpace_iff.mp ((convex_ball (0:ℂ) r).isSimplyConnected ⟨0,mem_ball_self hr⟩)
  obtain ⟨hLow,hOnto⟩:=actual_filled_lower_filter (φ:=φ) hy hyh U hHC hKV hVj.isOpen hQH hJb hJP hJl
  have hQout:MapsTo Q (D\C) Y:=(actual_exact_filled_obstacle_preimage U.af hCD hQC hJb hJP).1
  refine ⟨{
    φ:=φ, θ:=θ, P:=P, h:=h, ext:=E, U:=U, D:=D, C:=C, V:=V, Q:=Q, J:=J, H:=H,
    Dopen:=hDo, Dbounded:=hDb, Dsimply:=hDs, Ccompact:=hCc, CD:=hCD,
    Qdiff:=hQd, Qregular:=hQn, Qcap:=hQC, Vjordan:=hVj, KV:=hKV, HC:=hHC,
    HV:=hHV, Hdiff:=hHd, QH:=hQH, Jdiff:=hJd, Jbij:=hJb, Jproj:=hJP,
    low:=hLow, onto:=hOnto, exterior:=hQout }⟩


end GeneralMultibrot.ActualFilledEndData
