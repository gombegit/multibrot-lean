/- Compact real interval and exact degree-one deck shifts yield
uniform low-end approach of the genuine marked nested strip. -/
module
public import GeneralMultibrot.ActualNestedOuterLink
public import GeneralMultibrot.ActualFilledNormalizedRingLinkLow
public import GeneralMultibrot.CanonicalActualMarkedSectorRectangle
public import GeneralMultibrot.CanonicalActualPeripheralFiberCount
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualJordanRingHeight
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2600000

theorem actual_end_transport_uniform_low {P Q ρ:ℂ→ℂ}{h k:ℝ}
    (E:EndTransport P Q ρ h k):
    ∀ε>0,∃δ>0,∀z∈S h,z.im<δ→(E.T z).im<ε:=by
  intro ε hε
  have hLow:∀x∈Icc (0:ℝ) 1,∀ᶠ z in 𝓝[S h] (x:ℂ),E.T z∈{w:ℂ|w.im<ε}:=by
    intro x hx
    exact (E.low x).eventually ((isOpen_lt continuous_im continuous_const).mem_nhds (by simpa using hε))
  obtain ⟨δ,hδ,hD⟩:=actual_uniform_low_rectangle hLow
  refine ⟨δ,hδ,?_⟩
  intro z hz hzδ
  let n:ℤ:=⌊z.re⌋
  let w:=z-(n:ℂ)
  have hw:w∈S h:=by simpa[w,sub_eq_add_neg] using add_mem hz (-n)
  have hwi:w.im=z.im:=by simp[w,sub_im]
  have hwre:w.re∈Icc (0:ℝ) 1:=by
    change Int.fract z.re∈Icc (0:ℝ) 1
    exact ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have hW:=hD w hw ⟨hwre,hw.1,by rw[hwi];exact hzδ⟩
  have hShift:=actual_peripheral_lift_int_shift (T:=E.T) (e:=1)
    (fun z hz=>by simpa using E.per z hz) w hw n
  have hEq:z=w+(n:ℂ):=by dsimp[w];ring
  rw[hEq,hShift]
  simpa using hW

theorem actual_nested_filled_ring_link_low {Y K:Set ℂ}{P ρ:ℂ→ℂ}{h:ℝ}
    (A:FilledEnd Y K){b:ℂ}(D:DiskCoordinates A.D b)
    (Q:RingCoordinates (ball (0:ℂ) 1) (D.ψ '' A.C))(hQ:Q.h=A.h)
    (τ:EndTransport P A.P ρ h A.h):
    ∃ξ:ℂ→ℂ,DifferentiableOn ℂ ξ (S h)∧MapsTo ξ (S h) (S Q.h)∧
      (∀z∈S h,ξ (z+1)=ξ z+1)∧
      (∀ε>0,∃δ>0,∀z∈S h,z.im<δ→(ξ z).im<ε)∧
      ∀z∈S h,A.Q (D.φ (Q.P (ξ z)))=ρ (P z):=by
  obtain ⟨η,hηd,hηm,hηp,hηl,hηc⟩:=actual_filled_normalized_ring_link_low A D Q hQ
  refine ⟨η∘τ.T,hηd.comp τ.d τ.m,hηm.comp τ.m,?_,?_,?_⟩
  · intro z hz
    change η (τ.T (z+1))=η (τ.T z)+1
    rw[τ.per _ hz,hηp _ (τ.m hz)]
  · intro ε hε
    obtain ⟨δ,hδ,hL⟩:=hηl ε hε
    obtain ⟨δ',hδ',hL'⟩:=actual_end_transport_uniform_low τ δ hδ
    exact ⟨δ',hδ',fun z hz hzδ=>hL _ (τ.m hz) (hL' _ hz hzδ)⟩
  · intro z hz
    change A.Q (D.φ (Q.P (η (τ.T z))))=ρ (P z)
    rw[hηc _ (τ.m hz),τ.c _ hz]

end GeneralMultibrot.ActualNormalizedFilledEnd
