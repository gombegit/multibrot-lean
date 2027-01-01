/- Actual one-hole subring height is no greater than the genuine
peripheral annular-cover height around the same compact bush.
Identical physical exterior coordinate gives exact deck translation
one; no distortion or global injectivity of the peripheral projection
is assumed. -/
module
public import GeneralMultibrot.ActualJordanRingHeight
public import GeneralMultibrot.ActualSameMarkInclusionLift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.ActualJordanRingHeight
namespace GeneralMultibrot.ActualGRPeripheralHeightInclusion
set_option maxHeartbeats 1800000

/-- True nested marked end: analytic lift exists globally on the one
hole universal strip, and the common exterior logarithm forces
one deck translation even though the larger physical domain may
have arbitrarily many other holes. -/
theorem actual_one_hole_height_le_peripheral {U K Y:Set ℂ}
    {φ θ P:ℂ→ℂ}{h:ℝ}(E:ExteriorPair K φ θ)
    (B:UniversalEnd Y (𝓝ˢ K) θ P h)
    (hK:IsCompact K)(hKn:K.Nonempty)
    (hU:IsOpen U)(hUs:IsSimplyConnected U)(hUb:Bornology.IsBounded U)
    (hKU:K⊆U)(hUY:U\K⊆Y):
    ∃ A:RingCoordinates U K,A.h≤h:=by
  obtain ⟨Q,k,A,hFib,_⟩:=actual_one_hole_universal_end E hK hKn hU hUs hUb hKU
  let R:RingCoordinates U K:=⟨φ,θ,Q,k,E,A,hFib⟩
  obtain ⟨T,Td,Tm,hT,hTper,hLow⟩:=
    GeneralMultibrot.ActualSameMarkInclusionLift.actual_same_mark_low_inclusion_lift
      A B (F:=id) differentiableOn_id hUY (fun z _=>rfl)
      (fun O hO=>A.af.low O hO)
  let g:ℂ→ℂ:=fun z=>-I*T (I*z)
  have hMap:MapsTo g (verticalStrip k) (verticalStrip h):=fun z hz=>rotate_to_vertical (Tm (rotate_to_horizontal hz))
  have hD:DifferentiableOn ℂ g (verticalStrip k):=(differentiableOn_const (-I)).mul (Td.comp (by fun_prop) rotate_to_horizontal)
  have hGper:∀z∈verticalStrip k,g (z+I)=g z+(1:ℂ)*I:=by
    intro z hz
    dsimp[g]
    rw [show I*(z+I)=I*z+(-1:ℤ) by push_cast;linear_combination I_sq]
    have hw:=CanonicalIdeal.add_mem (rotate_to_horizontal hz) (-1)
    have he:=hTper _ hw
    rw [show I*z+(-1:ℤ)+1=I*z by push_cast;ring] at he
    have hTsub:T (I*z+(-1:ℤ))=T (I*z)-1:=by linear_combination -he
    rw [hTsub]
    ring
  exact ⟨R,by simpa only [one_mul] using strip_degree_bound A.af.h_pos (show (0:ℝ)<1 by norm_num) hD hMap hGper⟩
end GeneralMultibrot.ActualGRPeripheralHeightInclusion
