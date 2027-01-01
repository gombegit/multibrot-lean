/- Source-only. The actual bounded native cross correction k
is exactly the physical oldLift shift for the same retained
ordinary strip family. This applies before any projection or
homotopy, so the horizontal connector inserted into the
metric path is the literal one (not a modulo-1 equivalence). -/
module
public import GeneralMultibrot.ActualB13RetainedCrossNativeGermBound
public import GeneralMultibrot.ActualB13RetainedLocalStripsIntegerLaw
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDLRealAttachment
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000

theorem actual_retained_cross_germ_is_ordinary_oldLift_shift
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx θ Cref:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    (Q:∀n i,LocalStrips T n i θ Cref)(F:∀n i,Fin (T.q n)→ℂ→ℂ)
    (hChild:∀n i j,(Q n i).childLift j=((V.W n i).g j).T'∘F n i j)
    (hFm:∀n i j,MapsTo (F n i j) (S θ) (S ((V.W n i).childH j)))
    (hFp:∀n i j,∀z∈S θ,F n i j (z+1)=F n i j z+1)
    (hOld:∀n i j u,(Q (n+1) (T.child n i j)).oldLift u=
      X.cross.G n i j u∘(Q n i).childLift j)
    (n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n))(u:Fin (T.q (n+1)))
    {G:ℂ→ℂ}(k:ℤ)
    (hNative:∀z∈S ((V.W n i).childH j),
      G (((V.W n i).g j).T' z)=X.cross.G n i j u (((V.W n i).g j).T' (z+k))):
    ∀z∈S θ,G ((Q n i).childLift j z)=(Q (n+1) (T.child n i j)).oldLift u (z+k):=by
  intro z hz
  rw[hOld n i j u, hChild n i j]
  change G (((V.W n i).g j).T' (F n i j z))=
    X.cross.G n i j u (((V.W n i).g j).T' (F n i j (z+k)))
  rw[hNative _ (hFm n i j hz),actual_nested_lift_period_int (hFp n i j) z hz k]

end GeneralMultibrot.ActualNormalizedFilledEnd
