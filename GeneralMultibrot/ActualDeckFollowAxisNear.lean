/- Exact analytic consequence of a physically calibrated deck
follow relation between two genuine lifted annular ends. A full
e-turn on the source line becomes one true target turn; Schwarz-
Pick and the verified strip axis estimate yield a uniform distance
to the designated target line. No existential arbitrary lift class
is substituted for the calibrated one. -/
module
public import GeneralMultibrot.ActualLiftedDeckNearAxis
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

theorem actual_deck_follow_axis_near {d:ℕ}{m H:ℝ}(hm:0<m)(hH:0<H):
    ∃B:ℝ,0≤B∧∀{P Q R:ℂ→ℂ}{h k:ℝ}(hh:0<h)(hhH:h≤H)(hmk:m≤k)
      (L:ActualLiftedEnd P Q h)(N:ActualLiftedEnd P R k)
      {G:ℂ→ℂ}(hG:DifferentiableOn ℂ G (ball 0 1))(hGm:MapsTo G (ball 0 1) (ball 0 1))
      {e:ℕ}(hed:e≤d)
      (hDeck:∀z:ℂ,z.im=k/2→
        G (N.T' (z+(e:ℂ)))=L.T' (L.T (G (N.T' z))+1)),
      ∀z:ℂ,z.im=k/2→∃w∈S h,w.im=h/2∧dd (G (N.T' z)) (L.T' w)≤B:=by
  let C:ℝ:=π*(d:ℝ)/m
  have hC:0≤C:=by dsimp[C];positivity
  obtain ⟨B,hB,HA⟩:=actual_lifted_deck_near_axis hH hC
  refine ⟨B,hB,?_⟩
  intro P Q R h k hh hhH hmk L N G hG hGm e hed hDeck z hz
  have hk:=hm.trans_le hmk
  have hzS:z∈S k:=⟨by rw[hz];positivity,by rw[hz];linarith⟩
  have hzE:z+(e:ℂ)∈S k:=by simpa [S] using hzS
  have hzD:N.T' z∈ball (0:ℂ) 1:=N.maps' hzS
  have hzED:N.T' (z+(e:ℂ))∈ball (0:ℂ) 1:=N.maps' hzE
  have hGz:=hGm hzD
  let u:=L.T (G (N.T' z))
  have hu:u∈S h:=L.maps hGz
  have hBack:L.T' u=G (N.T' z):=L.left _ hGz
  have hDeck':G (N.T' (z+(e:ℂ)))=L.T' (u+1):=hDeck z hz
  have hBound:=actual_lifted_middle_deck_distance hm hmk N hz (e:=e)
  have hDist:dd (L.T' u) (L.T' (u+1))≤C:=by
    rw [hBack,←hDeck']
    calc
      _≤dd (N.T' z) (N.T' (z+(e:ℂ))):=
        dd_map hG hGm (mem_ball_zero_iff.1 hzD) (mem_ball_zero_iff.1 hzED)
      _≤π*(e:ℝ)/m:=hBound
      _≤C:=by dsimp[C];gcongr
  obtain ⟨w,hw,hwIm,H⟩:=HA hh hhH L hu hDist
  rw [hBack] at H
  exact ⟨w,hw,hwIm,H⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
