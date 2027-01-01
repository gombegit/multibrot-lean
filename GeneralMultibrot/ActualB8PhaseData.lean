/- Exact B8-to-B10 interface on one physical phase of the
original tower. Every ring and based disk is the SAME one used
in actual B8; the literal physical own ring is retained. -/
module
public import GeneralMultibrot.ActualB8OwnRingCalibration
public import GeneralMultibrot.ActualB8OrdinaryPhysicalLow
public import GeneralMultibrot.ActualB8CalibratedOrdinaryAccess
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualB10BoundedPathClass GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualPhaseAGlobalStarWidths GeneralMultibrot.AnnularCollarCover
namespace GeneralMultibrot.ActualPhaseAB10
set_option maxHeartbeats 5000000
local notation "𝔻"=>ball (0:ℂ) 1

structure B8PhaseData {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)
    (n:ℕ)(i:Fin (T.p n))(m H C:ℝ) where
  A:FilledEnd (flowerComplement (p:=T.p n) (q:=T.q n) (T.L (n+1)) 1) (T.K n i)
  phyP:A.P=T.P n (T.idx n i)
  phyH:A.h=T.h n (T.idx n i)
  phyφ:A.φ=T.φ n i
  phyθ:A.θ=T.θ n i
  b0:ℂ
  hb0:b0∈A.C
  D:DiskCoordinates A.D b0
  p:ℂ→ℂ
  cover:Univ (𝔻\⋃j:Fin (T.q n),D.ψ '' (A.H '' T.K (n+1) (T.child n i j))) p
  R:RingCoordinates 𝔻 (D.ψ '' A.C)
  hR:R.h=A.h
  hLiteral:∀z∈S R.h,R.P z=D.ψ (A.J (annularExp (-I*z)))
  hProj:∀z∈S R.h,A.Q (D.φ (R.P z))=A.P z
  hCap:(A.Q∘D.φ) '' (D.ψ '' A.C)=T.K n i
  hOuter:∃z∈𝔻,p z∈𝔻\D.ψ '' A.C
  childP:Fin (T.q n)→ℂ→ℂ
  childH:Fin (T.q n)→ℝ
  childΘ:Fin (T.q n)→ℂ→ℂ
  childEnd:∀j,UniversalEnd (𝔻\⋃k:Fin (T.q n),D.ψ '' (A.H '' T.K (n+1) (T.child n i k)))
    (𝓝ˢ (D.ψ '' (A.H '' T.K (n+1) (T.child n i j)))) (childΘ j) (childP j) (childH j)
  g:∀j,ActualLiftedEnd p (childP j) (childH j)
  hHeight:∀j,m≤childH j∧childH j≤H
  hNear:∀j,∃w∈S (childH j),w.im=childH j/2∧dd 0 ((g j).T' w)≤C

namespace B8PhaseData
variable {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B m H C:ℝ}{T:Tower hd c b B}
  {n:ℕ}{i:Fin (T.p n)}(W:B8PhaseData T n i m H C)

abbrev X:=W.D.ψ '' W.A.C
abbrev Z(j:Fin (T.q n)):=W.D.ψ '' (W.A.H '' T.K (n+1) (T.child n i j))
abbrev Ω:=𝔻\⋃j,W.Z j
abbrev Φ:=W.A.Q∘W.D.φ∘W.p
abbrev σ:=W.A.Q∘W.D.φ

lemma X_D:W.X⊆𝔻:=image_subset_iff.2 (fun z hz=>W.D.ψb.mapsTo (W.A.CD hz))

lemma Z_X (hc:c∈RepellingInfinite d)(j:Fin (T.q n)):W.Z j⊆W.X:=by
  change W.D.ψ '' (W.A.H '' T.K (n+1) (T.child n i j))⊆W.D.ψ '' W.A.C
  rw[←W.A.HC]
  exact image_mono (image_mono (T.child_subset hc n i j))

lemma Ω_open (hc:c∈RepellingInfinite d):IsOpen W.Ω:=by
  apply isOpen_ball.sdiff
  apply IsCompact.isClosed
  apply isCompact_iUnion
  intro j
  have hK:W.A.H '' T.K (n+1) (T.child n i j)⊆W.A.C:=by
    rw[←W.A.HC];exact image_mono (T.child_subset hc n i j)
  exact ((T.flower_geometry hc (n+1) (T.child n i j)).1.image W.A.H.continuous).image_of_continuousOn
    (W.D.ψd.continuousOn.mono (hK.trans W.A.CD))

lemma hHalfFib :∀z∈S (W.A.h/2),∀w∈S (W.A.h/2),
    W.A.P z=W.A.P w→∃k:ℤ,w=z+k:=by
  simpa only[W.phyH,W.phyP] using T.physical_half_fibers n i

lemma child_proj (j:Fin (T.q n))(z:ℂ)(hz:z∈S (W.childH j)):
    W.p ((W.g j).T' z)=W.childP j z:=by
  have H:=(W.g j).proj _ ((W.g j).maps' hz)
  rw[(W.g j).right _ hz] at H
  exact H.symm

lemma literal_ring_mem {s:ℝ}(hs:s≤W.A.h){z:ℂ}
    (hz:z∈Lower W.X W.R.P s):
    z∈W.X∪(fun u:ℂ=>W.D.ψ (W.A.J (annularExp (-I*u)))) '' S s:=by
  rcases hz with h|⟨u,hu,rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨u,hu,(W.hLiteral _ (S_mono (by rwa[W.hR]) hu)).symm⟩

theorem base_ring_lift (hc:c∈RepellingInfinite d):
    ∃g:ℂ→ℂ,DifferentiableOn ℂ g (S W.A.h)∧MapsTo g (S W.A.h) 𝔻∧
      ∀z∈S W.A.h,W.p (g z)=W.R.P z:=by
  obtain ⟨z,hz,hzRing⟩:=W.hOuter
  obtain ⟨u,hu,hue⟩:=W.R.chart.af.surj _ hzRing
  let F:=W.R.P∘ds W.R.h
  have hh:=W.R.chart.af.h_pos
  have hFd:DifferentiableOn ℂ F 𝔻:=W.R.chart.af.diff.comp (ds_diff _) (fun _ hz=>ds_mem hh hz)
  have hFm:MapsTo F 𝔻 W.Ω:=by
    intro x hx
    have E:=W.R.chart.af.maps (ds_mem hh hx)
    refine ⟨E.1,?_⟩
    intro h
    obtain ⟨j,hj⟩:=mem_iUnion.1 h
    exact E.2 (W.Z_X hc j hj)
  have hFbase:F (cs W.R.h u)=W.p z:=by
    dsimp[F];rw[ds_cs hh hu,hue]
  obtain ⟨f,hfd,hfm,hfp,_⟩:=W.cover.lift F hFd hFm _ (cs_mem hh hu) z hz hFbase.symm
  refine ⟨fun z=>f (cs W.R.h z),?_,?_,?_⟩
  · rw[←W.hR]
    exact hfd.comp (cs_diff hh) (fun _ hz=>cs_mem hh hz)
  · rw[←W.hR];exact hfm.comp (fun _ hz=>cs_mem hh hz)
  · intro z hz
    have hz':z∈S W.R.h:=by rwa[W.hR]
    rw[hfp _ (cs_mem hh hz')]
    change W.R.P (ds W.R.h (cs W.R.h z))=W.R.P z
    rw[ds_cs hh hz']

end B8PhaseData

/-- Exact B8 transfer between the selected parent access and
each selected child outer access. hSheet is an actual equality
on the WHOLE based strip, not an independent angle choice.
The common-middle construction and calibrated ring equality
are the proofs of this field. -/
structure B8CrossData {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B m H C:ℝ}
    {T:Tower hd c b B}
    (W:∀n i,B8PhaseData T n i m H C)(Cx:ℝ) where
  τ:∀n i j,EndTransport ((W n i).childP j) (W (n+1) (T.child n i j)).A.P
    (W n i).σ ((W n i).childH j) (W (n+1) (T.child n i j)).A.h
  G:∀n i (j:Fin (T.q n)) (k:Fin (T.q (n+1))),ℂ→ℂ
  hGd:∀n i j k,DifferentiableOn ℂ (G n i j k) 𝔻
  hGm:∀n i j k,MapsTo (G n i j k) 𝔻 𝔻
  hGnear:∀n i j k,dd 0 (G n i j k 0)≤Cx
  hSheet:∀n i j k,∀z∈S ((W n i).childH j),
    (W (n+1) (T.child n i j)).p (G n i j k (((W n i).g j).T' z))=
      (W (n+1) (T.child n i j)).R.P ((τ n i j).T z)

end GeneralMultibrot.ActualPhaseAB10
