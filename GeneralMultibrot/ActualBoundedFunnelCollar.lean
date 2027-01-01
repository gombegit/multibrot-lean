/- The genuine lower half of a marked physical Sys end contains a
uniform ordinary exterior collar and gives Euclidean separation from
every other physical end. The bound depends only on a lower height. -/
module
public import GeneralMultibrot.ActualExteriorMetricCollar
public import GeneralMultibrot.ActualPrimitiveFunnelRingHeight
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.BoundedUniversalCoverCore
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualAnalyticRingLevel
open GeneralMultibrot.ActualPrimitiveFixedHeightCollar
open GeneralMultibrot.ActualPrimitiveFunnelRingHeight
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_Jordan_compl_preconnected {U:Set ℂ}(J:TauCeti.IsJordanDomain U):
    IsPreconnected Uᶜ:=by
  have hJ:=J.isJordanCurve_frontier
  have hEq:U=TauCeti.filledHull (frontier U)\frontier U:=
    hJ.eq_filledHull_sdiff_of_isOpen_of_isBounded J.isOpen J.isBounded
  rw [hEq,←hJ.closure_compl_filledHull]
  exact (TauCeti.isConnected_compl_filledHull (by simp [Complex.rank_real_complex])
    hJ.isCompact.isBounded).isPreconnected.closure

/-- Actual complete ordinary exterior low collar in a marked Sys
funnel, with all constants independent of the continuum. -/
theorem actual_sys_uniform_physical_collar {ι:Type}{Y K:Set ℂ}
    {F:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y F P h)(i:ι)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hY:Y⊆Kᶜ){φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ)
    (U:UniversalEnd Y (𝓝ˢ K) θ (P i) (h i))
    {y:ℝ}(hy:0<y)(hyh:y<h i/2)
    {L:ℝ}(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∃ D:Set ℂ,TauCeti.IsJordanDomain D∧D=K∪P i '' S y∧
      (K∪φ '' {w:ℂ|1<‖w‖ ∧ ‖w‖<1+Real.exp (-(32*π*L^2/y+1))})⊆D∧
      (∀p∈K,∀t∈K,∀q∉D,dist p t*Real.exp (-(32*π*L^2/y+1))≤dist p q):=by
  obtain ⟨D,J,hDE,hFront,hKD⟩:=actual_sys_funnel_at H i hK hKc hKn.nonempty hY E U hy hyh
  have hEx:P i '' S y=D\K:=by
    rw [hDE]
    ext z
    constructor
    · intro hz
      refine ⟨Or.inr hz,?_⟩
      obtain ⟨w,hw,rfl⟩:=hz
      exact hY (U.af.maps ⟨hw.1,hw.2.trans (hyh.trans (half_lt_self (H.pos i)))⟩)
    · rintro ⟨hz,hzK⟩
      rcases hz with hz|hz
      · exact False.elim (hzK hz)
      · exact hz
  obtain ⟨C,hCh⟩:=actual_funnel_ring_height hK hKc hKf hKn hY E U hy
    (hyh.le.trans (by linarith [H.pos i])) J hKD hEx
    (fun z hz w hw he=>actual_sys_half_fibers H i ⟨hz.1,hz.2.trans hyh⟩ ⟨hw.1,hw.2.trans hyh⟩ he)
  obtain ⟨M⟩:=marked_ring_height_exists J.isOpen hK hKD C
  have hDOut:=actual_Jordan_compl_preconnected J
  have hh:=C.chart.af.h_pos
  have hRat:32*π*L^2/C.h≤32*π*L^2/y:=
    div_le_div_of_nonneg_left (by positivity) hy hCh
  have hE:Real.exp (-(32*π*L^2/y+1))≤Real.exp (-(32*π*L^2/C.h+1)):=
    Real.exp_le_exp.2 (by linarith)
  refine ⟨D,J,hDE,?_,?_⟩
  · rintro q (hqK|⟨w,hw,rfl⟩)
    · exact hKD hqK
    · by_contra hq
      have Hq:=actual_exterior_metric_separation hK hKD J.isBounded hDOut M E hL0 hL hq
      rw [E.left w hw.1] at Hq
      exact (not_lt_of_ge (by linarith [hE] :1+Real.exp (-(32*π*L^2/y+1))≤‖w‖)) hw.2
  · intro p hp t ht q hq
    exact (mul_le_mul_of_nonneg_left hE dist_nonneg).trans
      (actual_annular_metric_separation M hKc hDOut J.isBounded hL0 hL hp ht hq)

end GeneralMultibrot.ActualCircleEnergySeparation
