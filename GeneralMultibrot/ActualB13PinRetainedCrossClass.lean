/- SOURCE ONLY. The existing retained cross class constructor
reselects the map and integer from actual_retained_B8_cross_one.
This adapter instead consumes the already chosen literal X.
Homotopy endpoints are the actual values of X.cross.G, not
physical points that happen to coincide after projection. -/
module
public import GeneralMultibrot.ActualB13RetainedPinCrossTower
public import GeneralMultibrot.ActualB13RetainedCrossStepClass
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualB10BoundedPathClass
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPhaseAFlowerGrowth
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1

theorem actual_retained_cross_step_class_for_chosen_X {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C Hlink C' Cx:ℝ}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    (n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n))(u:Fin (T.q (n+1)))
    {a z w:ℂ}{g h r:ℝ→ℂ}
    (hg:Pth 𝔻 a z g)
    (hh:Pth 𝔻 (X.cross.G n i j u z) w h)
    (hr:Pth 𝔻 (X.cross.G n i j u a) w r):
    Lnd (positivePostcritical d c)ᶜ
      (join ((V.W n i).Φ∘g) ((V.W (n+1) (T.child n i j)).Φ∘h))
      ((V.W (n+1) (T.child n i j)).Φ∘r):=by
  let N:=V.W (n+1) (T.child n i j)
  have hNd:DifferentiableOn ℂ N.Φ 𝔻:=
    (N.A.Qdiff.comp N.D.φd N.D.φb.mapsTo).comp N.cover.diff (fun _ hz=>(N.cover.maps hz).1)
  have hNMap:=actual_B8_projection_avoids_full_positive_orbit hc N
  exact actual_common_pin_cross_step hNd.continuousOn hNMap
    (X.cross.hGd n i j u).continuousOn (X.cross.hGm n i j u) (X.physical n i j u)
    (actual_full_path_iff_B10_pth.2 hg) (actual_full_path_iff_B10_pth.2 hh)
    (actual_full_path_iff_B10_pth.2 hr)

/-- Both conclusions use the *same* chosen Xp, its exact germ,
and its literal transition, while the local strips use its actual
sheet maps. LocalStrips itself does not retain the origin integer
of its selected ordinary lifts; no claim equating this integer
to Xp.shift (or to the old X.shift) is made. -/
theorem actual_B13_pin_cross_local_strips_and_classes
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C Hlink C' Cx:ℝ}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    (hB:0<B)(hm:0<m)(hH:0<H)(hC:0≤C)
    {Ls:ℝ}(hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls):
    ∃Cpin:ℝ,0≤Cpin∧∃Xp:RetainedB8Cross V Hlink C' Cpin,
      Xp.link=X.link∧Xp.cross.τ=X.cross.τ∧
      (∃θ Cref:ℝ,0<θ∧0≤Cref∧∀n i,Nonempty (LocalStrips T n i θ Cref))∧
      (∀n i j u,∀{a z w:ℂ}{g h r:ℝ→ℂ},
        Pth 𝔻 a z g→
        Pth 𝔻 (Xp.cross.G n i j u z) w h→
        Pth 𝔻 (Xp.cross.G n i j u a) w r→
        Lnd (positivePostcritical d c)ᶜ
        (join ((V.W n i).Φ∘g) ((V.W (n+1) (T.child n i j)).Φ∘h))
        ((V.W (n+1) (T.child n i j)).Φ∘r)):=by
  obtain ⟨Cp,hCp,Xp,hLink,hτ⟩:=actual_B13_pin_cross_tower X hm hH hC
  refine ⟨Cp,hCp,Xp,hLink,hτ,?_,?_⟩
  · exact actual_tower_local_strips_of_B8_cross T hB hc hm hH hC hCp hLs0 hLs V.W Xp.cross
  · intro n i j u a z w g h r hg hh hr
    exact actual_retained_cross_step_class_for_chosen_X Xp n i j u hg hh hr

end GeneralMultibrot.ActualNormalizedFilledEnd
