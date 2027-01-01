/- The uniform geometric QC and positive model collar for ALL
genuine corridor frames with the common degree-only bounds.
The literal frame, filled core and coefficient are unchanged
when the hybrid is re-sewn. -/
module
public import GeneralMultibrot.ActualPrimitiveCorridorFrameData
public import GeneralMultibrot.ActualPrimitiveUniformFramedConnectedLabel
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveUniformFramedConnectedLabel
namespace GeneralMultibrot.ActualPrimitiveUniformCorridorHybridRoom
set_option maxHeartbeats 3500000

theorem actual_uniform_corridor_frame_hybrid_room {d:ℕ}(hd:2≤d)
    {b B C ρ:ℝ}(hb:0<b)(hB:0<B)(hρ:0≤ρ)(hρ1:ρ<1):
    ∃Δ ξ:ℝ,1≤Δ∧0<ξ∧∀{Y:Set ℂ}(hYM:Y⊆multibrotSet d)(T:CorridorFrame d Y b B C ρ),
      ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,
        IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
        J ''fill T.L=filledJuliaSet d T.a∧
        (∀ᵐ z:ℂ,z∈fill T.L→DifferentiableAt ℂ J z)∧
        (∀z,greenPotential d T.a (J z)<ξ→z∈T.L.U)∧
        (∀z,greenPotential d T.a (J z)<ξ→J (T.P z)=criticalIter d T.a (J z)):=by
  obtain ⟨Δ,hΔ,hGen⟩:=actual_uniform_framed_hybrid_exact_connected_label hd hρ hρ1 (div_pos hB hb)
    (by norm_num:0<(1:ℝ))
  refine ⟨max 1 Δ,1/(d:ℝ),le_max_left _ _,div_pos one_pos (by exact_mod_cast (show 0<d by omega)),?_⟩
  intro Y hYM T
  let L:=T.L
  have hCut:∀z∈closure L.U,‖L.target.ψ z‖≤ρ:=by
    have hCompact:IsCompact (L.target.φ ''closedBall (0:ℂ) ρ):=
      (isCompact_closedBall _ _).image_of_continuousOn
        (L.target.φd.continuousOn.mono (closedBall_subset_ball hρ1))
    have hCl:closure L.U⊆L.target.φ ''closedBall (0:ℂ) ρ:=
      closure_minimal T.nest hCompact.isClosed
    intro z hz
    obtain ⟨w,hw,rfl⟩:=hCl hz
    rw[L.target.right w (closedBall_subset_ball hρ1 hw)]
    exact mem_closedBall_zero_iff.1 hw
  have hRat:‖deriv L.target.φ 0‖≤(B/b)*‖deriv L.source.φ 0‖:=by
    calc
      ‖deriv L.target.φ 0‖≤B:=T.gHi
      _=(B/b)*b:=by field_simp
      _≤_:=mul_le_mul_of_nonneg_left T.fLo (div_pos hB hb).le
  obtain ⟨W,hW,hKW,hWU,J,β,hJ,hJK,hJ0,hMap,hConj,hAE,hGreen⟩:=
    hGen L T.zero hCut hRat (hYM T.label) T.J T.β T.qc T.center T.img T.Oopen T.core T.conj T.ae
  have hRoom:∀z,greenPotential d T.a (J z)<1/(d:ℝ)→z∈W:=by
    intro z hz
    obtain ⟨w,hw,he⟩:=hGreen hz
    exact J.injective he ▸ hw
  exact ⟨J,β,hJ,hJK.trans (le_max_right _ _),hJ0,hMap,hAE,
    fun z hz=>hWU (hRoom z hz),fun z hz=>hConj z (hRoom z hz)⟩

end GeneralMultibrot.ActualPrimitiveUniformCorridorHybridRoom
