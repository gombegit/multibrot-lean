/- Exact full marked geometry at each actual finite satellite level.
All d boundary marks and all absolute phase residues are retained. -/
module
public import GeneralMultibrot.ActualDLCharacteristicPhaseAvoidance
public import GeneralMultibrot.ActualDLStripFirstExit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDLCharacteristicPhaseAvoidance GeneralMultibrot.ActualDLStripFirstExit
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.CutTopology
open GeneralMultibrot.ExteriorCovering
namespace GeneralMultibrot.ActualDLStageGeometry
set_option maxHeartbeats 2200000

/-- The value phase and the exact physical narrow strips. No
assumption about the critical orbit hitting a forbidden component
is implicit: its exclusion will be used explicitly below. -/
structure Level {d n:ℕ}(hd:2≤d)(c y:ℂ)(A B:ℝ)(K:Set ℂ) where
  pos:0<n
  W:Fin n→Set ℂ
  M:∀i:Fin n,MarkedStrip hd c (n-i.val) y A B 1
    (((criticalIter d c)^[i.val]) '' K) (W i)
  image:∀i:Fin n,(criticalIter d c)^[i.val] '' W ⟨0,pos⟩=W i
  raw:∀i:Fin n,W i=connectedComponentIn (((criticalIter d c)^[n-i.val]) ⁻¹' (sectorBelow hd c A B 1 y))
    ((criticalIter d c)^[i.val] c)
  gap:NextGap (landingAngles d hd c y) A B
  short:B<A+1
  avoid:∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c y j),
    Disjoint (actualClosedRay hd c α (orbitPoint d c y j)) (inside hd c y A B)
  closed_capture:K⊆closure (inside hd c y A B)
  invariant:MapsTo ((criticalIter d c)^[n]) K K
  global:K⊆filledJuliaSet d c
  critical:c∈K
  survivor:K={z:ℂ|∀j:ℕ,((criticalIter d c)^[n])^[j] z∈closure (W ⟨0,pos⟩)}
  reserved:∃ j:Fin d,(M ⟨0,pos⟩).x j=y
  nonvalue:∀ i : ℕ, (0 < i) → (i < n) → Disjoint ((criticalIter d c)^[i] '' K) (inside hd c y A B)
  avoidOrbit:∀k:ℕ,(criticalIter d c)^[k] c≠y
  oldPoint: y∈K
  nontrivial:(K\{y}).Nonempty

def base {d n:ℕ}{hd:2≤d}{c y:ℂ}{A B:ℝ}{K:Set ℂ}(G:Level (n:=n) hd c y A B K):Fin n:=⟨0,G.pos⟩


end GeneralMultibrot.ActualDLStageGeometry
