/- The designated lifted peripheral strip of a genuine petal
neighborhood is obtained directly from its one-hole annulus and
the fixed dividing-point anchor. No abstract choice of a homotopy
class, or arbitrary independent marked lift, is used. -/
module
public import GeneralMultibrot.ActualLiftedEndStrip
public import GeneralMultibrot.ActualJordanRingHeight
public import GeneralMultibrot.ActualLocalInnerEndTransport
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualLocalInnerEndTransport
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1700000

theorem actual_petal_ring_based_lift {W Y K:Set ℂ}
    (A:RingCoordinates W K)(hSub:W\K⊆Y)
    {P p θ:ℂ→ℂ}{h:ℝ}(E:UniversalEnd Y (𝓝ˢ K) θ P h)(hp:Univ Y p)
    (ha:p 0∈W\K):
    ∃R:EndTransport A.P P id A.h h,∃L:ActualLiftedEnd p P h,∃z∈S A.h,
      A.P z=p 0∧L.T' (R.T z)=0∧
      ∀w∈S A.h,p (L.T' (R.T w))=A.P w:=by
  obtain ⟨R⟩:=actual_inner_end_transport_from_local_injectivity A.chart E
    differentiableOn_id (fun z hz=>hSub hz) (fun O hO=>A.chart.af.low O hO)
    ⟨A.h/2,half_pos A.chart.af.h_pos,fun x hx y hy H=>H⟩
  obtain ⟨z,hz,hAz⟩:=A.chart.af.surj _ ha
  have hEq:p 0=P (R.T z):=((R.c z hz).trans hAz).symm
  obtain ⟨L,hL,hL'⟩:=actual_lifted_end_chart hp E.af h00 (R.m hz) hEq
  refine ⟨R,L,z,hz,hAz,hL',?_⟩
  intro w hw
  rw [←L.proj _ (L.maps' (R.m hw)),L.right _ (R.m hw),R.c _ hw] <;> rfl

/-- The true global exterior lifts need only approach the same
marked lower end at one proper strip point in order to be translates.
This avoids separately formalizing a compact-uniform boundary
lemma when only one calibrated deck class is needed. -/
theorem actual_petal_lower_pair_deck {Y:Set ℂ}{N:Filter ℂ}{P A B:ℂ→ℂ}{h k:ℝ}
    (E:AF Y N P h)
    (hAc:ContinuousOn A (S k))(hBc:ContinuousOn B (S k))
    (hAm:MapsTo A (S k) (S h))(hBm:MapsTo B (S k) (S h))
    (hEq:∀z∈S k,P (A z)=P (B z))
    (hNear:∀ε>0,∃z∈S k,(A z).im<ε∧(B z).im<ε):
    ∃n:ℤ,∀z∈S k,B z=A z+n:=by
  obtain ⟨ε,hε,hFib⟩:=E.inj
  obtain ⟨z,hz,hAz,hBz⟩:=hNear ε hε
  obtain ⟨n,hn⟩:=hFib _ (hAm hz) _ (hBm hz) hAz hBz (hEq z hz)
  refine ⟨n,E.uniq (CanonicalStripAutomorphism.convex_S k).isPreconnected
    hBc (hAc.add continuousOn_const) hBm ?_ hz hn⟩
  intro w hw
  rw [E.per (hAm hw) n]
  exact (hEq w hw).symm

end GeneralMultibrot.ActualNormalizedFilledEnd
