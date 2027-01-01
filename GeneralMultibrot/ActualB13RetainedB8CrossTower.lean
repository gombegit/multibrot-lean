/- Reconstructed exact retained B8 cross provider along the whole
bounded physical tower. Finite relative scales are aggregated
uniformly and the true marked link, physical disk map and integer
relabeling remain visible. No claim of synchronized relative
homotopy before the rank/cap proof. Fresh check required. -/
module
public import GeneralMultibrot.ActualB13RetainedB8CrossOne
public import GeneralMultibrot.ActualB13FiniteScaleEnvelope
public import GeneralMultibrot.ActualPhaseAChildLinkFamily
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4500000
local notation "𝔻" => ball (0:ℂ) 1

def ActualNextOuterAxisData.relaxScales {d:ℕ}{hd:2≤d}{c a:ℂ}{Y K:Set ℂ}{r:ℕ}{T:Fin r→Set ℂ}
    {δ C mo Ho δ' C' mo' Ho':ℝ}(V:ActualNextOuterAxisData hd c a Y K T δ C mo Ho)
    (hδ:δ'≤δ)(hC:C≤C')(hm:mo'≤mo)(hH:Ho≤Ho'):
    ActualNextOuterAxisData hd c a Y K T δ' C' mo' Ho':=
  ⟨V.B,V.b,V.D,V.p,V.hp,V.hp0,fun i=>hδ.trans (V.hSize i),V.ring,V.hRing,V.P,V.h,
    ⟨hm.trans V.hOuter.1,V.hOuter.2.trans hH⟩,V.Θ,V.hΘ,V.hCov,V.E,V.l,V.Λ,V.hΛd,V.hΛm,V.hΛp,
    V.hAcs,V.hEq,fun i=>by obtain ⟨w,hw,hwi,hN⟩:=V.hNear i;exact ⟨w,hw,hwi,hN.trans hC⟩⟩

def ActualNextAxisLink.restoreScales {d:ℕ}{hd:2≤d}{c a:ℂ}{Y K:Set ℂ}{r:ℕ}{T:Fin r→Set ℂ}
    {δ C mo Ho δ' C' mo' Ho':ℝ}{V:ActualNextOuterAxisData hd c a Y K T δ C mo Ho}
    {h H B:ℝ}{R:ℂ→ℂ}{hδ:δ'≤δ}{hC:C≤C'}{hm:mo'≤mo}{hH:Ho≤Ho'}
    (J:ActualNextAxisLink (V.relaxScales hδ hC hm hH) h H B R):
    ActualNextAxisLink V h H B R:=
  ⟨J.ξ,J.diff,J.maps,J.period,J.low,J.physical,J.embeds,J.projects,J.near⟩

theorem actual_retained_B8_uniform_links {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    (V:RetainedB8Tower T hc Hphys m H C)(hB:0 < B)(hm:0 < m)(hHphys:0 < Hphys):
    ∃Hlink C':ℝ,0 < Hlink∧0 < C'∧
      Nonempty (∀n i j,ActualNextAxisLink ((V.full (n+1) (T.child n i j)).data.outer)
        ((V.W n i).childH j) Hlink C' ((V.W n i).σ∘(V.W n i).childP j)):=by
  classical
  let S₀:=V.scales
  obtain ⟨δ,Ho,Cr,hδ,hHo,hCr,hEnv⟩:=actual_positive_finite_scale_envelope (relativeIndex T 0)
    (fun j=>(S₀ j).δ) (fun j=>(S₀ j).HOuter) (fun j=>(S₀ j).Cr)
    (fun j=>(S₀ j).δpos) (fun j=>(S₀ j).HOuterpos) (fun j=>(S₀ j).Crpos)
  obtain ⟨mo,Ho',Cr',hmo,_,_,hEnv'⟩:=actual_positive_finite_scale_envelope (relativeIndex T 0)
    (fun j=>(S₀ j).mOuter) (fun j=>(S₀ j).H) (fun j=>(S₀ j).C)
    (fun j=>(S₀ j).mOuterpos) (fun j=>(S₀ j).Hpos) (fun j=>(S₀ j).Cpos)
  let M n i:=(V.full n i).data.outer.relaxScales
    (hEnv (relativeIndex T n)).1 (hEnv (relativeIndex T n)).2.2
    (hEnv' (relativeIndex T n)).1 (hEnv (relativeIndex T n)).2.1
  obtain ⟨Cb,hCb,hLinks⟩:=actual_PhaseA_child_link_family (δ:=δ) (HOuter:=Ho) hd
    (show 0 < 1/B by positivity) hHphys hm hCr.le hmo
  refine ⟨Ho,Cb,hHo,hCb,?_⟩
  have hF:∀n (i:Fin (T.p n)),Nonempty (∀j:Fin (T.q n),
      ActualNextAxisLink ((V.full (n+1) (T.child n i j)).data.outer)
        ((V.W n i).childH j) Ho Cb ((V.W n i).σ∘(V.W n i).childP j)):=by
    intro n i
    let A:=V.W n i
    obtain ⟨J⟩:=hLinks (T.qBound n).1 (T.qBound (n+1)).1 hc (T.yPeriod n) (T.yPeriod (n+1))
      (T.L n) (T.L (n+1)) (T.L (n+2)) (T.L (n+3)) (T.G n) (T.G (n+1)) (T.G (n+2))
      (T.cell n) (T.cell (n+1)) (T.nest n) (T.cell (n+2)) (T.nest (n+1))
      (M (n+1)) (fun j=>⟨(V.full (n+1) j).ringLower,(V.full (n+1) j).ringUpper⟩)
      i A.A A.D (le_rfl:Ho≤Ho) (fun j=>(A.hHeight j).1) A.childEnd
    exact ⟨fun j=>(J j).restoreScales⟩
  exact ⟨fun n i=>Classical.choice (hF n i)⟩

structure RetainedB8Cross {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    (V:RetainedB8Tower T hc Hphys m H C)(Hlink C' Cx:ℝ) where
  link:∀n i j,ActualNextAxisLink ((V.full (n+1) (T.child n i j)).data.outer)
    ((V.W n i).childH j) Hlink C' ((V.W n i).σ∘(V.W n i).childP j)
  cross:B8CrossData V.W Cx
  shift:∀n i (j:Fin (T.q n)) (u:Fin (T.q (n+1))),ℤ
  physical:∀n i j u,∀z∈𝔻,(V.W (n+1) (T.child n i j)).Φ (cross.G n i j u z)=(V.W n i).Φ z
  germ:∀n i j u,∀z∈S ((V.W n i).childH j),
    cross.G n i j u (((V.W n i).g j).T' z)=
      ((V.full (n+1) (T.child n i j)).data.l u) ((link n i j).ξ (z+shift n i j u))

theorem actual_retained_B8_cross_tower {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    (V:RetainedB8Tower T hc Hphys m H C)(hB:0 < B)(hm:0 < m)(hHphys:0 < Hphys)(hC:0≤C):
    ∃Hlink C' Cx:ℝ,0 < Hlink∧0 < C'∧0≤Cx∧Nonempty (RetainedB8Cross V Hlink C' Cx):=by
  classical
  obtain ⟨Hlink,C',hHlink,hC',⟨J⟩⟩:=actual_retained_B8_uniform_links V hB hm hHphys
  let Cx:=C+C'+π/m
  have hF:∀n i j,∃τ:EndTransport ((V.W n i).childP j) (V.W (n+1) (T.child n i j)).A.P
      (V.W n i).σ ((V.W n i).childH j) (V.W (n+1) (T.child n i j)).A.h,
    ∀u:Fin (T.q (n+1)),∃k:ℤ,∃G:ℂ→ℂ,
      DifferentiableOn ℂ G 𝔻∧MapsTo G 𝔻 𝔻∧dd 0 (G 0)≤Cx∧
      (∀z∈𝔻,(V.W (n+1) (T.child n i j)).Φ (G z)=(V.W n i).Φ z)∧
      (∀z∈S ((V.W n i).childH j),G (((V.W n i).g j).T' z)=
        ((V.full (n+1) (T.child n i j)).data.l u) ((J n i j).ξ (z+k)))∧
      (∀z∈S ((V.W n i).childH j),(V.W (n+1) (T.child n i j)).p (G (((V.W n i).g j).T' z))=
        (V.W (n+1) (T.child n i j)).R.P (τ.T z)):=fun n i j=>
    actual_retained_B8_cross_one V hm n i j (J n i j)
  choose τ hτ using hF
  choose k G hGd hGm hGnear hPhysical hGerm hSheet using hτ
  let X:B8CrossData V.W Cx:=⟨τ,G,hGd,hGm,hGnear,hSheet⟩
  exact ⟨Hlink,C',Cx,hHlink,hC',by dsimp[Cx];positivity,⟨⟨J,X,k,hPhysical,hGerm⟩⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
