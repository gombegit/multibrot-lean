/- Link one unchanged selected next-level physical outer-axis package
to the original parent strip. The link is shared by ALL outer marks
of this child and remains available at the closing repeated phase. -/
module
public import GeneralMultibrot.ActualNextOuterAxisData
public import GeneralMultibrot.ActualPhysicalNestedAccessLinkLow
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd

structure ActualNextAxisLink {d:ℕ}{hd:2≤d}{c a:ℂ}{Y K:Set ℂ}{r:ℕ}
    {T:Fin r→Set ℂ}{δ C mOuter HOuter:ℝ}(M:ActualNextOuterAxisData hd c a Y K T δ C mOuter HOuter)
    (h H C' :ℝ)(R:ℂ→ℂ) where
  ξ:ℂ→ℂ
  diff:DifferentiableOn ℂ ξ (S h)
  maps:MapsTo ξ (S h) (S M.ring.h)
  period:∀z∈S h,ξ (z+1)=ξ z+1
  low:∀ε>0,∃η>0,∀z∈S h,z.im<η→(ξ z).im<ε
  physical:∀z∈S h,M.B.Q (M.D.φ (M.ring.P (ξ z)))=R z
  embeds:∀u,Nonempty (EmbeddedMarkedStrip h H (M.l u∘ξ))
  projects:∀u,∀z∈S h,M.B.Q (M.D.φ (M.p (M.l u (ξ z))))=R z
  near:∀u,∃w∈S h,w.im=h/2∧dd 0 (M.l u (ξ w))≤C'

theorem actual_next_axis_nested_link {d:ℕ}(hd:2≤d){m₀ H₀ mR C δ mOuter HOuter:ℝ}
    (hm₀:0<m₀)(hH₀:0<H₀)(hmR:0<mR)(hC:0≤C)(hmOuter:0<mOuter):
    ∃C':ℝ,0<C'∧∀{p q r:ℕ}{c a:ℂ}{V:Set ℂ}
      (Bset:Fin p→Set ℂ)(T:Fin (p*q)→Set ℂ)
      (hT:∀i:Fin p,∀j:Fin q,T (childPhase i j)⊆Bset i)
      (hDis:Pairwise (Disjoint on Bset))(i:Fin p)
      (B:FilledEnd (V\⋃k,Bset k) (Bset i))
      {b:ℂ}(D:DiskCoordinates B.D b)(hBV:∀k,Bset k⊆V)
      (j:Fin q)(J:Fin r→Set ℂ)
      (M:ActualNextOuterAxisData hd c a (V\⋃k,T k) (T (childPhase i j)) J δ C mOuter HOuter)
      (hmQ:m₀≤M.ring.h)(hQH:M.ring.h≤H₀)
      {P:ℂ→ℂ}{h H:ℝ}{θ:ℂ→ℂ}(hM:mR≤h)(hH:HOuter≤H)
      (U:UniversalEnd (ball (0:ℂ) 1\⋃j,D.ψ '' (B.H '' T (childPhase i j)))
        (𝓝ˢ (D.ψ '' (B.H '' T (childPhase i j)))) θ P h),
      Nonempty (ActualNextAxisLink M h H C' (B.Q∘D.φ∘P)):=by
  obtain ⟨C',hC',hLink⟩:=actual_physical_nested_access_link_low hm₀ hH₀ hmR hC
  refine ⟨C',hC',?_⟩
  intro p q r c a V Bset T hT hDis i B b D hBV j J M hmQ hQH P h H θ hM hH U
  obtain ⟨ξ,hξd,hξm,hξp,hξLow,hPhys,hAll⟩:=hLink Bset T hT hDis i B D hBV j M.B M.D M.ring
    M.hRing hmQ hQH hM (hmOuter.trans_le M.hOuter.1) (M.hOuter.2.trans hH)
    U M.E M.l M.hΛd M.hΛm M.hΛp M.hAcs M.hEq M.hNear
  exact ⟨⟨ξ,hξd,hξm,hξp,hξLow,hPhys,fun u=>(hAll u).1,fun u=>(hAll u).2.1,
    fun u=>by obtain ⟨w,hw,hwi,hwN⟩:=(hAll u).2.2;exact ⟨w,hw,hwi,hwN.le⟩⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
