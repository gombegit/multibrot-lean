/-
True marked DL side family with already derived finite deck extent:
a single physical selected crossing over the side costs at most
the actual side rectangle width plus the dyadic span loss.
-/
module
public import GeneralMultibrot.ActualDLWaveArcAssembly
public import GeneralMultibrot.ActualDLPhysicalSide

@[expose] public section
open Set Filter Topology Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLOrderedStrip
open GeneralMultibrot.ActualDLWaveArcAssembly GeneralMultibrot.ActualDLFarDyadic
open GeneralMultibrot.ActualDLNearWidth GeneralMultibrot.ActualDLPhysicalSide
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1100000
local notation "Ipar" => Ioo (0:ℝ) 1

theorem actual_arc_lift_side_width {h u v K:ℝ}{P Q q:ℂ→ℂ}{X Y:ℝ→ℝ}
    (H:WaveRect h u v K Q q X Y)
    (Pd:DifferentiableOn ℂ P (S h))(Pn:∀z∈S h,deriv P z≠0)
    (m:ℕ)(Γ:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,Nonempty (ArcLift Pd u v m γ)):
    width volume Γ≤ENNReal.ofReal K+6*(m:ℝ≥0∞):=by
  have hSub:Γ⊆overFamily Pd u v m:=by
    intro γ hγ
    obtain ⟨A⟩:=hΓ γ hγ
    exact ⟨A.x,A.y,A.lx,A.ry,A.span,A.hasEnds⟩
  exact (actual_width_mono hSub).trans ((actual_over_dyadic_width Pd Pn H.order m).trans
    (add_le_add (actual_closed_near_width H Pd Pn) le_rfl))

/-- Convert a proven physical Theorem B width (not a scalar
record assumption) into the entire marked side-family budget. -/
theorem actual_arc_lift_side_budget {h u v K M:ℝ}{P Q q:ℂ→ℂ}{X Y:ℝ→ℝ}
    (H:WaveRect h u v K Q q X Y)(hM:0≤M){Dmax m:ℕ}
    (hWave:K≤2*(Dmax:ℝ)*M+24*(m:ℝ)+52)
    (Pd:DifferentiableOn ℂ P (S h))(Pn:∀z∈S h,deriv P z≠0)
    (Γ:Set (Curve Ipar ℂ))(hΓ:∀γ∈Γ,Nonempty (ArcLift Pd u v m γ)):
    width volume Γ≤ENNReal.ofReal (sideConstant Dmax m*(M+1)):=by
  have hNum:K+6*(m:ℝ)≤sideConstant Dmax m*(M+1):=by
    unfold sideConstant
    have h₁:0≤30*(m:ℝ)*M:=by positivity
    have h₂:0≤52*M:=by positivity
    have h₃:0≤2*(Dmax:ℝ):=by positivity
    nlinarith
  have hK:0≤K:=H.rect.pos.le
  refine (actual_arc_lift_side_width H Pd Pn m Γ hΓ).trans ?_
  have he:ENNReal.ofReal (K+6*(m:ℝ))=ENNReal.ofReal K+6*(m:ℝ≥0∞):=by
    rw [ENNReal.ofReal_add hK (by positivity),ENNReal.ofReal_mul (by norm_num:0≤(6:ℝ))]
    norm_num
  rw [←he]
  exact ENNReal.ofReal_le_ofReal hNum

/-- Degenerate full-turn side: its near family joins two prescribed
real points and therefore has zero width. The genuine simple over
arcs only cost the logarithmic dyadic span term, without a
nonexistent marked positive-width rectangle. -/
theorem actual_full_turn_arc_lift_side_width {h u:ℝ}{P:ℂ→ℂ}
    (Pd:DifferentiableOn ℂ P (S h))(Pn:∀z∈S h,deriv P z≠0)
    (m:ℕ)(Γ:Set (Curve Ipar ℂ))(hΓ:∀γ∈Γ,Nonempty (ArcLift Pd u (u+1) m γ)):
    width volume Γ≤6*(m:ℝ≥0∞):=by
  have hSub:Γ⊆overFamily Pd u (u+1) m:=by
    intro γ hγ
    obtain ⟨A⟩:=hΓ γ hγ
    exact ⟨A.x,A.y,A.lx,A.ry,A.span,A.hasEnds⟩
  have hNear:width volume (nearFamily Pd u (u+1))=0:=by
    apply GeneralMultibrot.ActualDLPointWidth.actual_physical_point_width_zero Pd Pn
      (p:=u) (r:=1) one_pos
    intro γ hγ
    obtain ⟨x,hx,y,hy,hEnds⟩:=hγ
    have ex:x=u:=le_antisymm hx.2 (by linarith [hx.1])
    have ey:y=u+1:=le_antisymm hy.2 hy.1
    rw [ex,ey] at hEnds
    obtain ⟨g,gd,gm,he,h0,h1⟩:=hEnds
    exact ⟨g,gd,gm,he,u+1,by simp,Or.inl ⟨h0,h1⟩⟩
  have hW:=actual_over_dyadic_width Pd Pn (show u<u+1 by linarith) m
  rw [hNear,zero_add] at hW
  exact (actual_width_mono hSub).trans hW

end GeneralMultibrot.ActualDLRealAttachment
