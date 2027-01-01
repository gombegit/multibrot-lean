/- The actual side of an inner flower at one level is exactly an
outer access of the next-level normalized disk. Its lift is a
genuine embedded marked strip and has a uniform near point. -/
module
public import GeneralMultibrot.ActualNestedOuterLink
public import GeneralMultibrot.ActualPositiveLinkNearMiddle
public import GeneralMultibrot.ActualNestedEndUniformLow
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualFineReturnPeripheralDegree GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3300000

theorem actual_physical_nested_access_link_low {m₀ H₀ mR C:ℝ}
    (hm₀:0<m₀)(hH₀:0<H₀)(hmR:0<mR)(hC:0≤C):
    ∃B₀:ℝ,0<B₀∧∀ {p q r:ℕ}{V:Set ℂ}
      (Bset:Fin p→Set ℂ)(T:Fin (p*q)→Set ℂ)
      (hT:∀i:Fin p,∀j:Fin q,T (childPhase i j)⊆Bset i)
      (hDis:Pairwise (Disjoint on Bset))(i:Fin p)
      (B:FilledEnd (V\⋃k,Bset k) (Bset i))
      {b:ℂ}(D:DiskCoordinates B.D b)(hBV:∀k,Bset k⊆V)
      (j:Fin q)(A:FilledEnd (V\⋃k,T k) (T (childPhase i j)))
      {b':ℂ}(D':DiskCoordinates A.D b')
      (Q:RingCoordinates (ball (0:ℂ) 1) (D'.ψ '' A.C))(hQ:Q.h=A.h)
      (hmQ:m₀≤Q.h)(hQH:Q.h≤H₀)
      {P:ℂ→ℂ}{h k H:ℝ}{θ P₀ p':ℂ→ℂ}
      (hM:mR≤h)(hk:0<k)(hkH:k≤H)
      (U:UniversalEnd (ball (0:ℂ) 1\⋃j,D.ψ '' (B.H '' T (childPhase i j)))
        (𝓝ˢ (D.ψ '' (B.H '' T (childPhase i j)))) θ P h)
      (E:Fin r→ActualLiftedEnd p' P₀ k)(l:Fin r→ℂ→ℂ){κ:Fin r→ℝ→ℂ}
      {Λ:ℂ→ℂ}(hΛd:DifferentiableOn ℂ Λ (S Q.h))(hΛm:MapsTo Λ (S Q.h) (S k))
      (hΛp:∀z∈S Q.h,Λ (z+1)=Λ z-1)
      (hAcs:∀u:Fin r,OuterAccessLift p' Q.P Q.h (κ u) (l u))
      (hEq:∀u:Fin r,∀z∈S Q.h,l u z=(E u).T' (Λ z))
      (hNear:∀u:Fin r,∃w∈S Q.h,w.im=Q.h/2∧dd 0 (l u w)≤C),
      ∃ξ:ℂ→ℂ,DifferentiableOn ℂ ξ (S h)∧MapsTo ξ (S h) (S Q.h)∧
        (∀z∈S h,ξ (z+1)=ξ z+1)∧
        (∀ε>0,∃δ>0,∀z∈S h,z.im<δ→(ξ z).im<ε)∧
        (∀z∈S h,A.Q (D'.φ (Q.P (ξ z)))=B.Q (D.φ (P z)))∧
        ∀u:Fin r,Nonempty (EmbeddedMarkedStrip h H (l u∘ξ))∧
          (∀z∈S h,A.Q (D'.φ (p' (l u (ξ z))))=B.Q (D.φ (P z)))∧
          ∃w∈S h,w.im=h/2∧dd 0 (l u (ξ w))<B₀:=by
  obtain ⟨B₀,hB₀,hPull⟩:=actual_positive_link_pull_near_anchor hm₀ hH₀ hmR hC
  refine ⟨B₀,hB₀,?_⟩
  intro p q r V Bset T hT hDis i B b D hBV j A b' D' Q hQ hmQ hQH P h k H θ P₀ p'
    hM hk hkH U E l κ Λ hΛd hΛm hΛp hAcs hEq hNear
  obtain ⟨τ⟩:=actual_parent_global_child_end_link Bset T hT hDis i B D hBV j A.U U
  obtain ⟨ξ,hξd,hξm,hξp,hξLow,hξ⟩:=actual_nested_filled_ring_link_low A D' Q hQ τ
  refine ⟨ξ,hξd,hξm,hξp,hξLow,hξ,?_⟩
  intro u
  refine ⟨actual_nested_negative_access_embed hk hkH (E u) hΛd hΛm hΛp (hEq u)
    hξd hξm hξp,?_,?_⟩
  · intro z hz
    rw[(hAcs u).proj _ (hξm hz)]
    exact hξ z hz
  · obtain ⟨w,hw,hwi,hwNear⟩:=hNear u
    exact hPull hmQ hQH hM hξd hξm hξp (hAcs u).holo (hAcs u).maps hw hwi hwNear

end GeneralMultibrot.ActualNormalizedFilledEnd
