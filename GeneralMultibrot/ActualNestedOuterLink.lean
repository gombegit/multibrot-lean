/- Compose the genuine global next-level end transport with the
genuine physical filled ring normalization. The outer access is
a negative deck map in its own coordinates, so reverse the target
strip orientation, not the physical ray or its marked lift. -/
module
public import GeneralMultibrot.ActualParentChildGlobalEndLink
public import GeneralMultibrot.ActualFilledNormalizedRingLink
public import GeneralMultibrot.ActualEmbeddedRoundsStep
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2800000

theorem actual_nested_filled_ring_link {Y K:Set ℂ}{P ρ:ℂ→ℂ}{h:ℝ}
    (A:FilledEnd Y K){b:ℂ}(D:DiskCoordinates A.D b)
    (Q:RingCoordinates (ball (0:ℂ) 1) (D.ψ '' A.C))(hQ:Q.h=A.h)
    (τ:EndTransport P A.P ρ h A.h):
    ∃ξ:ℂ→ℂ,DifferentiableOn ℂ ξ (S h)∧MapsTo ξ (S h) (S Q.h)∧
      (∀z∈S h,ξ (z+1)=ξ z+1)∧
      ∀z∈S h,A.Q (D.φ (Q.P (ξ z)))=ρ (P z):=by
  obtain ⟨η,hηd,hηm,hηp,hηc⟩:=actual_filled_normalized_ring_link A D Q hQ
  refine ⟨η∘τ.T,hηd.comp τ.d τ.m,hηm.comp τ.m,?_,?_⟩
  · intro z hz
    change η (τ.T (z+1))=η (τ.T z)+1
    rw[τ.per _ hz,hηp _ (τ.m hz)]
  · intro z hz
    change A.Q (D.φ (Q.P (η (τ.T z))))=ρ (P z)
    rw[hηc _ (τ.m hz),τ.c _ hz]

def stripReverse (k:ℝ)(z:ℂ):ℂ:=(k:ℂ)*I-z

theorem stripReverse_maps (k:ℝ):MapsTo (stripReverse k) (S k) (S k):=by
  intro z hz
  have h:(stripReverse k z).im=k-z.im:=by simp[stripReverse,mul_im,sub_im]
  rw[show (stripReverse k z∈S k)=(0<(stripReverse k z).im∧(stripReverse k z).im<k) from rfl,h]
  exact ⟨sub_pos.2 hz.2,by linarith[hz.1]⟩

theorem stripReverse_diff (k:ℝ):Differentiable ℂ (stripReverse k):=by
  change Differentiable ℂ (fun z:ℂ=>(k:ℂ)*I-z)
  fun_prop

theorem stripReverse_involutive (k:ℝ)(z:ℂ):stripReverse k (stripReverse k z)=z:=by
  dsimp[stripReverse];ring

def reversedLiftedEnd {P Q:ℂ→ℂ}{k:ℝ}(E:ActualLiftedEnd P Q k):
    ActualLiftedEnd P (Q∘stripReverse k) k where
  T:=stripReverse k∘E.T
  T':=E.T'∘stripReverse k
  diff:=(stripReverse_diff k).differentiableOn.comp E.diff E.maps
  maps:=(stripReverse_maps k).comp E.maps
  diff':=E.diff'.comp (stripReverse_diff k).differentiableOn (stripReverse_maps k)
  maps':=E.maps'.comp (stripReverse_maps k)
  left:=by
    intro z hz
    simp only[Function.comp_apply,stripReverse_involutive,E.left _ hz]
  right:=by
    intro z hz
    simp only[Function.comp_apply,E.right _ (stripReverse_maps k hz),stripReverse_involutive]
  proj:=by
    intro z hz
    simp only[Function.comp_apply,stripReverse_involutive,E.proj _ hz]

def actual_negative_embedded_marked_strip {h H k:ℝ}{P Q:ℂ→ℂ}
    (hk:0<k)(hkH:k≤H)(E:ActualLiftedEnd P Q k){Λ g:ℂ→ℂ}
    (hΛd:DifferentiableOn ℂ Λ (S h))(hΛm:MapsTo Λ (S h) (S k))
    (hΛp:∀z∈S h,Λ (z+1)=Λ z-1)(hEq:∀z∈S h,g z=E.T' (Λ z)):
    EmbeddedMarkedStrip h H g where
  k:=k
  hk:=hk
  hkH:=hkH
  P:=P
  Q:=Q∘stripReverse k
  E:=reversedLiftedEnd E
  Λ:=stripReverse k∘Λ
  diff:=(stripReverse_diff k).differentiableOn.comp hΛd hΛm
  maps:=(stripReverse_maps k).comp hΛm
  period:=by
    intro z hz
    simp only[Function.comp_apply,hΛp _ hz,stripReverse]
    ring
  eq:=by
    intro z hz
    simp only[reversedLiftedEnd,Function.comp_apply,stripReverse_involutive,hEq _ hz]

theorem actual_nested_negative_access_embed {h H k h':ℝ}{P Q:ℂ→ℂ}
    (hk:0<k)(hkH:k≤H)(E:ActualLiftedEnd P Q k){Λ g ξ:ℂ→ℂ}
    (hΛd:DifferentiableOn ℂ Λ (S h'))(hΛm:MapsTo Λ (S h') (S k))
    (hΛp:∀z∈S h',Λ (z+1)=Λ z-1)(hEq:∀z∈S h',g z=E.T' (Λ z))
    (hξd:DifferentiableOn ℂ ξ (S h))(hξm:MapsTo ξ (S h) (S h'))
    (hξp:∀z∈S h,ξ (z+1)=ξ z+1):
    Nonempty (EmbeddedMarkedStrip h H (g∘ξ)):=by
  have hPer:∀z∈S h,(Λ∘ξ) (z+1)=(Λ∘ξ) z-1:=by
    intro z hz
    simp only[Function.comp_apply,hξp _ hz,hΛp _ (hξm hz)]
  exact ⟨actual_negative_embedded_marked_strip hk hkH E (hΛd.comp hξd hξm)
    (hΛm.comp hξm) hPer (fun z hz=>hEq _ (hξm hz))⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
