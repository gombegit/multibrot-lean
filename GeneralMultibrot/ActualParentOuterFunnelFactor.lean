/- Factor the actual normalized parent annular lift through the
same globally measured outer peripheral end of the child-complement.
The parent ring is inner-oriented, so its integer generator is the
NEGATIVE generator of the genuine outer funnel. -/
module
public import GeneralMultibrot.ActualRingOuterReversal
public import GeneralMultibrot.ActualOuterSameEndTransport
public import GeneralMultibrot.ActualOuterAccessLift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

theorem actual_parent_ring_outer_transport {U K Y:Set ℂ}(hU:IsOpen U)(hUb:IsBounded U)
    (hK:IsCompact K)(hKU:K⊆U)(hYU:Y⊆U)(hXY:U\K⊆Y)
    (R:RingCoordinates U K){P:ℂ→ℂ}{h:ℝ}(B:AF Y (outerF U) P h)
    (hOnto:∀t>0,∃O∈outerF U,O∩Y⊆P '' S (min t h)):
    ∃Λ:ℂ→ℂ,DifferentiableOn ℂ Λ (S R.h)∧MapsTo Λ (S R.h) (S h)∧
      (∀z∈S R.h,P (Λ z)=R.P z)∧
      (∀z∈S R.h,Λ (z+1)=Λ z-1):=by
  let flip:ℂ→ℂ:=fun z=>-z+(R.h:ℂ)*I
  have hF(z:ℂ):flip (flip z)=z:=by dsimp[flip];ring
  have hFm:MapsTo flip (S R.h) (S R.h):=by
    intro z hz
    change 0<(flip z).im∧(flip z).im<R.h
    rw[show (flip z).im=R.h-z.im by simp[flip,mul_im];ring]
    exact ⟨sub_pos.2 hz.2,sub_lt_self _ hz.1⟩
  obtain ⟨A,hAonto⟩:=actual_ring_outer_reversal hU hUb hK hKU R
  have hNear:∃O∈outerF U,O∩Y⊆U\K:=
    ⟨Kᶜ,⟨K,hKU,hK,subset_rfl⟩,fun z hz=>⟨hYU hz.2,hz.1⟩⟩
  obtain ⟨T,hTd,hTm,hTe,hTp⟩:=actual_same_physical_end_one_turn A B hXY hAonto hOnto hNear
  have hTneg:∀z∈S R.h,T (z-1)=T z-1:=by
    intro z hz
    have hw:z-1∈S R.h:=by simpa[sub_eq_add_neg] using add_mem hz (-1)
    have he:=hTp _ hw
    rw[sub_add_cancel] at he
    linear_combination -he
  refine ⟨T∘flip,hTd.comp (by dsimp[flip];fun_prop) hFm,hTm.comp hFm,?_,?_⟩
  · intro z hz
    have h:=hTe _ (hFm hz)
    change P (T (flip z))=R.P (flip (flip z)) at h
    rw[hF] at h
    exact h
  · intro z hz
    change T (flip (z+1))=T (flip z)-1
    rw[show flip (z+1)=flip z-1 by dsimp[flip];ring]
    exact hTneg _ (hFm hz)

theorem actual_outer_access_factor {Y:Set ℂ}{N:Filter ℂ}
    {p R P:ℂ→ℂ}{k h:ℝ}(hp:Univ Y p)(A:AF Y N P h)(hk:0<k)
    {Λ:ℂ→ℂ}(hΛd:DifferentiableOn ℂ Λ (S k))(hΛm:MapsTo Λ (S k) (S h))
    (hΛe:∀z∈S k,P (Λ z)=R z){κ:ℝ→ℂ}{l:ℂ→ℂ}
    (L:OuterAccessLift p R k κ l):
    ∃E:ActualLiftedEnd p P h,∀z∈S k,E.T' (Λ z)=l z:=by
  let a:ℂ:=(k/2:ℝ)*I
  have ha:a∈S k:=by simp[a,S,hk]
  obtain ⟨E,hE,hE'⟩:=actual_lifted_end_chart hp A (L.maps ha) (hΛm ha)
    ((L.proj _ ha).trans (hΛe _ ha).symm)
  refine ⟨E,local_lift_eq (convex_S k).isPreconnected (E.diff'.comp hΛd hΛm).continuousOn
    L.holo.continuousOn (fun z hz=>hp.inj_near (mem_ball_zero_iff.1 (E.maps' (hΛm hz))))
    (fun z hz=>?_) ha hE'⟩
  rw[←E.proj _ (E.maps' (hΛm hz)),E.right _ (hΛm hz),hΛe _ hz,L.proj _ hz]

end GeneralMultibrot.ActualNormalizedFilledEnd
