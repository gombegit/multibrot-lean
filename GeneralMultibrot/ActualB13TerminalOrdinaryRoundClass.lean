/- Source-only. The actual roundInside terminal collar around a
full child flower is an open bounded simply connected domain.
When it contains only the designated finite-prefix puncture,
every proper terminal completion therein has the same relative
class. This is what permits retaining the original bounded B10
round-hole path while comparing with a much thinner true
annular/cap representative; no metric bound is transferred
from a homotopy. -/
module
public import GeneralMultibrot.ActualRoundInsideConnected
public import GeneralMultibrot.ActualB13TopologicalMarkedDiskClass
public import GeneralMultibrot.ActualB10PhysicalSidePaths
public import GeneralMultibrot.ActualB13FiniteHorizonPaths
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseAB10
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2600000

theorem actual_terminal_round_disk_coordinates
    {K:Set ℂ}{φ θ:ℂ→ℂ}
    (hK:IsCompact K)(hKc:IsPreconnected K)(E:ExteriorPair K φ θ)
    {R:ℝ}(hR:1<R){x:ℂ}(hx:x∈K):
    Nonempty (DiskCoordinates (roundInside K θ R) x):=by
  let U:=roundInside K θ R
  have hxU:x∈U:=Or.inl hx
  have hO:IsOpen U:=actual_round_inside_open hK E hR
  have hC:IsPreconnected U:=actual_round_inside_preconnected hK hKc ⟨x,hx⟩ E hR
  have hF:IsPreconnected Uᶜ:=actual_round_inside_full E hR
  have hSub:U⊆closedOrdinaryDisk K θ R:=by
    intro z hz
    have h:=ordinaryNorm_roundInside_eq (K:=K) (θ:=θ) hR
    have he:ordinaryNorm K θ z<R:=by
      change z∈roundInside K θ R at hz
      rw[h] at hz
      exact hz
    exact he.le
  have hB:IsBounded U:=((actual_closed_ordinary_disk hK hKc ⟨x,hx⟩ E hR).1.isBounded).subset hSub
  have hS:IsSimplyConnected U:=actual_full_target_simplyConnected hO hC hB hF ⟨x,hxU⟩
  exact actual_disk_coordinates hO hS hB hxU

theorem actual_terminal_ordinary_round_class
    {K P:Set ℂ}{φ θ:ℂ→ℂ}
    (hK:IsCompact K)(hKc:IsPreconnected K)(E:ExteriorPair K φ θ)
    {R:ℝ}(hR:1<R){x a:ℂ}(hx:x∈K)
    (hOnly:roundInside K θ R∩P⊆{x})
    {g h:ℝ→ℂ}
    (G:LandedPath (roundInside K θ R\{x}) a x g)
    (H:LandedPath (roundInside K θ R\{x}) a x h):
    Lnd Pᶜ g h:=by
  obtain ⟨D⟩:=actual_terminal_round_disk_coordinates hK hKc E hR hx
  exact actual_transported_one_mark_disk_class D (Or.inl hx) (Homeomorph.refl ℂ)
    (by simpa using hOnly) (by simpa using G) (by simpa using H)

/-- At its OWN finite prefix every ordinary child collar contains
at most its assigned actual positive critical mark. The true
distinct child-flower exclusion is the only collar premise. -/
theorem actual_tower_ordinary_round_sole_prefix_mark
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)
    (n:ℕ)(i:Fin (T.p n))(R:ℝ)
    (hSep:∀j:Fin (T.p n),j≠i→Disjoint
      (roundInside (T.K n i) (T.θ n i) R) (T.K n j)):
    roundInside (T.K n i) (T.θ n i) R ∩ finitePostcritical d c (T.p n)⊆
      {orbitMark T n i}:=by
  rintro z ⟨hz,⟨k,hk,rfl⟩⟩
  let j:Fin (T.p n):=⟨k-1,by have :=hk.1;have:=hk.2;omega⟩
  have hj : j.val+1=k := by
    have hk0:1≤k:=hk.1
    change k-1+1=k
    omega
  have hE:criticalOrbit d c k=orbitMark T n j:=by
    simp only[orbitMark,criticalOrbit,hj]
  have hzK:criticalOrbit d c k∈T.K n j:=hE.symm ▸ actual_orbit_mark_mem_tower_flower T n j
  have he:j=i:=by
    by_contra h
    exact disjoint_left.1 (hSep j h) hz hzK
  exact mem_singleton_iff.2 (hE.trans (congrArg (orbitMark T n) he))

end GeneralMultibrot.ActualNormalizedFilledEnd
