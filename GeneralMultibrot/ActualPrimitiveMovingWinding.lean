/- Winding control for the same actual moving contour. A positive
baseline winding, true uniform collar separation and close actual
trace imply winding one throughout the same smaller common ball.
Null-homology follows from the genuine filled Jordan host.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMovingCauchyAnalytic
public import GeneralMultibrot.TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Proximity
public import GeneralMultibrot.TauCeti.Analysis.Contour.Winding.LocallyConstant
public import GeneralMultibrot.TauCeti.Analysis.Contour.Winding.UnboundedComponent
import GeneralMultibrot.TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open TauCeti TauCeti.Contour
namespace GeneralMultibrot.ActualPrimitiveMovingWinding
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- No homotopy assumption is needed beyond an actual leash on the
moving contour. The baseline winding is checked once at the actual
limiting interior point. -/
theorem actual_moving_winding_one {γ₀ γ:ℝ→ℂ}{a b:ℝ}
    (h₀:IsPiecewiseC1On γ₀ a b)(h:IsPiecewiseC1On γ a b)
    (hc₀:γ₀ a=γ₀ b)(hc:γ a=γ b){z₀:ℂ}
    (hW₀:windingNumber γ₀ a b z₀=1){δ:ℝ}(hδ:0<δ)
    (hMargin:∀t∈uIcc a b,3*δ≤dist (γ₀ t) z₀)
    (hNear:∀t∈uIcc a b,dist (γ t) (γ₀ t)<δ):
    ∀z∈ball z₀ δ,windingNumber γ a b z=1∧∀t∈uIcc a b,γ t≠z:=by
  have hBall:ball z₀ δ⊆(γ₀ '' uIcc a b)ᶜ:=by
    intro z hz
    rintro ⟨t,ht,rfl⟩
    exact (not_lt_of_ge (show δ≤dist (γ₀ t) z₀ by linarith[hMargin t ht])) hz
  have hC:ball z₀ δ⊆connectedComponentIn ((γ₀ '' uIcc a b)ᶜ) z₀:=
    (convex_ball _ _).isPreconnected.subset_connectedComponentIn (mem_ball_self hδ) hBall
  intro z hz
  have hW:=h₀.windingNumber_eq_of_mem_connectedComponentIn hc₀ (hC hz)
  have hLeash:∀t∈uIcc a b,dist (γ t) (γ₀ t)<dist (γ₀ t) z:=by
    intro t ht
    have hT:=dist_triangle (γ₀ t) z z₀
    have hD:dist z z₀<δ:=hz
    linarith[hMargin t ht,hNear t ht]
  exact ⟨(h₀.absolutelyContinuousOnInterval.windingNumber_eq_of_dist_lt_dist
    h.absolutelyContinuousOnInterval hc₀ hc hLeash).trans (hW.trans hW₀),fun t ht he=>by
      have hh:=hLeash t ht
      rw[he,dist_comm z (γ₀ t)] at hh
      exact (lt_irrefl _) hh⟩

/-- The real smooth parameterization of the actual moving trace in
its actual filled host gives null homology there. -/
theorem actual_moving_null_homology {γ:ℝ→ℂ}{a b:ℝ}{U:Set ℂ}
    (h:ContDiffOn ℝ 1 γ (uIcc a b))(hc:γ a=γ b)
    (hU:MapsTo γ (uIcc a b) U)(hFull:filledHull U⊆U):
    IsNullHomologous γ a b U:=
  (IsPiecewiseC1On.of_contDiffOn h).isNullHomologous_of_filledHull_subset hc hU hFull
end GeneralMultibrot.ActualPrimitiveMovingWinding
