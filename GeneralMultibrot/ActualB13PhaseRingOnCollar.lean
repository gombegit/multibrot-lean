/- Construct a true based normalized mark on a caller-chosen
physical collar in the actual phase-safe host. Keep the exact
old B8 peripheral axis via the verified based-line comparison.
Reconstructed unverified. -/
module
public import GeneralMultibrot.ActualValueBandConcreteHost
public import GeneralMultibrot.ActualB13PhaseHostData
public import GeneralMultibrot.ActualB13PrescribedNormalizedPetal
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2700000

structure PhaseRingOnCollar {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    {V:RetainedB8Tower T hc Hphys m H C}{n:ℕ}{i:Fin (T.p n)}
    (A:PhasePetalHostData V n i)(j:Fin (T.q n))(W:Set ℂ) where
  M:BasedPetalMark (V.W n i).Ω (A.g ''phasePetal T n i j) (A.g ''phaseChild T n i j)
    (V.W n i).p ((V.W n i).childP j) ((V.W n i).childH j)
  host:M.W=A.g ''W
  sameLine:∃k:ℤ,∀z∈S ((V.W n i).childH j),((V.W n i).g j).T' z=M.L.T' (z+k)

theorem actual_phase_ring_on_collar {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C:ℝ}
    {V:RetainedB8Tower T hc Hphys m H C}{n:ℕ}{i:Fin (T.p n)}
    (A:PhasePetalHostData V n i)(j:Fin (T.q n)){W:Set ℂ}
    (hWo:IsOpen W)(hWs:IsSimplyConnected W)(hWb:IsBounded W)
    (hQW:phasePetal T n i j⊆W)(hW:W⊆phaseSafeHost T n i j):
    Nonempty (PhaseRingOnCollar A j W):=by
  let X:=(V.W n i)
  let Q:=phasePetal T n i j
  let K:=phaseChild T n i j
  have hQΩ:W⊆phaseHost T n i:=hW.trans sdiff_subset
  have hgB:IsBounded (A.g ''W):=isBounded_ball.subset (image_subset_iff.2 ((A.gm).mono_left hQΩ))
  have hFree:=A.free_image j hW
  have hK:=A.children j
  have hQ:=A.petals j
  have hQimg:=A.petalImage j
  have hKimg:=A.childImage j
  let M₀:BasedPetalMark X.Ω (X.D.ψ '' (X.A.H '' Q)) (X.Z j) X.p (X.childP j) (X.childH j):=
    (V.full n i).data.M j
  obtain ⟨M,hML⟩:=actual_based_petal_mark_same_line_transport hQimg.symm hKimg.symm M₀
  have E:UniversalEnd X.Ω (𝓝ˢ (A.g ''K)) (X.childΘ j) (X.childP j) (X.childH j):=by
    rw[hKimg];exact X.childEnd j
  obtain ⟨M',hMW,k,hLine⟩:=actual_based_mark_on_normalized_physical_collar
    hQ.2.1 hQ.2.2.1 hQ.2.2.2.1 hQ.2.2.2.2.1 hK.2.1 hK.2.2.1 hK.2.2.2.1 hK.2.2.2.2
    hK.1 hWo hWs hWb hQW (A.gd.mono hQΩ) (A.gi.mono hQΩ) hgB hFree X.cover E
    hQ.2.2.2.2.2 A.divider.symm M
  exact ⟨⟨M',hMW,k,fun z hz=>by
    change M₀.L.T' z = _
    rw[←hML]
    exact hLine z hz⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
