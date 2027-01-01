/- The exact relative step theorem applied to the SAME retained
physical B8 parents, child charts and marked-strip continuation.
The actual cross G and its physical identity come from the
retained construction, not from a class postulate. -/
module
public import GeneralMultibrot.ActualB13RetainedB8CrossOne
public import GeneralMultibrot.ActualB13FullOrbitAvoidance
public import GeneralMultibrot.ActualB13CrossDiskRelativeStep
public import GeneralMultibrot.ActualB13B10ClassBridge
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
set_option maxHeartbeats 3000000
local notation "𝔻"=>ball (0:ℂ) 1

theorem actual_retained_B8_cross_step_class {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    (V:RetainedB8Tower T hc Hphys m H C)(hm:0<m)
    (n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n))
    {Hlink C':ℝ}
    (J:ActualNextAxisLink ((V.full (n+1) (T.child n i j)).data.outer)
      ((V.W n i).childH j) Hlink C' ((V.W n i).σ∘(V.W n i).childP j)):
    let A:=V.W n i
    let N:=V.W (n+1) (T.child n i j)
    let M:=(V.full (n+1) (T.child n i j)).data.outer
    ∃τ:EndTransport (A.childP j) N.A.P A.σ (A.childH j) N.A.h,
      ∀u:Fin (T.q (n+1)),∃k:ℤ,∃G:ℂ→ℂ,
        DifferentiableOn ℂ G 𝔻∧MapsTo G 𝔻 𝔻∧dd 0 (G 0)≤C+C'+Real.pi/m∧
        (∀z∈𝔻,N.Φ (G z)=A.Φ z)∧
        (∀z∈S (A.childH j),G ((A.g j).T' z)=M.l u (J.ξ (z+k)))∧
        (∀z∈S (A.childH j),N.p (G ((A.g j).T' z))=N.R.P (τ.T z))∧
        (∀{a z w:ℂ}{g h r:ℝ→ℂ},Pth 𝔻 a z g→Pth 𝔻 (G z) w h→Pth 𝔻 (G a) w r→
          Lnd (positivePostcritical d c)ᶜ (join (A.Φ∘g) (N.Φ∘h)) (N.Φ∘r)):=by
  intro A N M
  obtain ⟨τ,hτ⟩:=actual_retained_B8_cross_one V hm n i j J
  have hNd:DifferentiableOn ℂ N.Φ 𝔻:=
    (N.A.Qdiff.comp N.D.φd N.D.φb.mapsTo).comp N.cover.diff (fun _ hz=>(N.cover.maps hz).1)
  have hNMap:=actual_B8_projection_avoids_full_positive_orbit hc N
  refine ⟨τ,?_⟩
  intro u
  obtain ⟨k,G,hGd,hGm,hGnear,hGphys,hSheet,hRing⟩:=hτ u
  refine ⟨k,G,hGd,hGm,hGnear,hGphys,hSheet,hRing,?_⟩
  intro a z w g h r hg hh hr
  exact actual_common_pin_cross_step hNd.continuousOn hNMap hGd.continuousOn hGm hGphys
    (actual_full_path_iff_B10_pth.2 hg) (actual_full_path_iff_B10_pth.2 hh) (actual_full_path_iff_B10_pth.2 hr)

end GeneralMultibrot.ActualNormalizedFilledEnd
