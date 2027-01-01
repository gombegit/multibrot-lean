/-
Private general-degree Multibrot. A genuine selected proper canonical
ideal lift of a smooth physical path has its true smooth full rectangle
coordinate. The two marked real endpoint coordinates come from actual
lower/far-axis analytic boundary maps, not from symbolic interval marks
or any local connectivity of the physical continuum. Together with
ActualFullLiftTrimMetric this supplies the central-piece metric in AL8.1.
-/
module
public import GeneralMultibrot.CanonicalTrimmedSideIncidence
public import GeneralMultibrot.CanonicalProperIdealSlides

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.FoliatedRectangleFlow
noncomputable section
namespace GeneralMultibrot.CanonicalActualMarkedSmoothCoordinate
set_option maxHeartbeats 1100000
abbrev Ipar:=Ioo (0:ℝ) 1

/-- Any prescribed true continuous lift of a smooth path through a
regular analytic map is smooth. The anchor and deck are preserved;
there is no covert choice of another lifted path. -/
theorem actual_selected_smooth_analytic_lift {U:Set ℂ}{P:ℂ→ℂ}{g f:ℝ→ℂ}
    (hU:IsOpen U)(hP:DifferentiableOn ℂ P U)(hPn:∀z∈U,deriv P z≠0)
    (gd:DifferentiableOn ℝ g Ipar)(fc:ContinuousOn f Ipar)(fm:MapsTo f Ipar U)
    (hEq:∀t∈Ipar,P (f t)=g t):DifferentiableOn ℝ f Ipar:=by
  intro t ht
  have hStrict:HasStrictDerivAt P (deriv P (f t)) (f t):=(hP.analyticAt (hU.mem_nhds (fm ht))).hasStrictDerivAt
  have hn:=hPn _ (fm ht)
  have hLoc:=hStrict.to_localInverse hn
  rw [hEq t ht] at hLoc
  have hComp:=(hLoc.hasDerivAt.differentiableAt.restrictScalars ℝ).comp t (gd.differentiableAt (isOpen_Ioo.mem_nhds ht))
  refine (hComp.congr_of_eventuallyEq ?_).differentiableWithinAt
  have hInv:=(hStrict.hasStrictFDerivAt_equiv hn).eventually_left_inverse
  filter_upwards [(fc.continuousAt (isOpen_Ioo.mem_nhds ht)).eventually hInv,isOpen_Ioo.mem_nhds ht] with x hx hxI
  rw [hEq x hxI] at hx
  exact hx.symm

/-- The true full canonical rectangle coordinate of the actual
marked physical piece is smooth and carries the precise endpoint
limits on its chosen ordinary lower and far ideal lines. -/
theorem actual_marked_smooth_full_coordinate {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(a:Arc P h)(M:MarkedFlower H a){g ζ:ℝ→ℂ}
    (gd:DifferentiableOn ℝ g Ipar)(ζc:ContinuousOn ζ Ipar)(ζm:MapsTo ζ Ipar (S (h a.e)))
    (hP:∀t∈Ipar,P a.e (ζ t)=g t){x y:ℝ}
    (ζlo:Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝[S (h a.e)] (x:ℂ)))
    (ζhi:Tendsto (a.T∘ζ) (𝓝[<] (1:ℝ)) (𝓝[S (h a.f)] (y:ℂ))):
    ∃u:ℝ→ℂ,DifferentiableOn ℝ u Ipar∧MapsTo u Ipar (Bx M.R.W)∧
      (∀t∈Ipar,P a.e (M.R.Φ (u t))=g t)∧
      Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (M.lower x:ℂ))∧
      Tendsto u (𝓝[<] (1:ℝ)) (𝓝 ((M.upper y:ℂ)+Complex.I)):=by
  have ζd:=actual_selected_smooth_analytic_lift (isOpen_S _) (H.af _).diff (H.af _).deriv_ne gd ζc ζm hP
  let u:=M.R.Ψ∘ζ
  have ud:DifferentiableOn ℝ u Ipar:=((M.R.q.d').restrictScalars ℝ).comp ζd ζm
  have um:MapsTo u Ipar (Bx M.R.W):=M.R.q.m'.comp ζm
  have huRel:∀t∈Ipar,P a.e (M.R.Φ (u t))=g t:=by intro t ht;dsimp [u];rw [M.R.q.r _ (ζm ht),hP t ht]
  have ulo:Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (M.lower x:ℂ)):=(M.lowerLim x).comp ζlo
  have uhi:Tendsto u (𝓝[<] (1:ℝ)) (𝓝 ((M.upper y:ℂ)+Complex.I)):=by
    refine ((M.upperLim y).comp ζhi).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    change M.R.Ψ (a.T' (a.T (ζ t)))=M.R.Ψ (ζ t)
    rw [a.L.l _ (ζm ht)]
  exact ⟨u,ud,um,huRel,ulo,uhi⟩

end GeneralMultibrot.CanonicalActualMarkedSmoothCoordinate
