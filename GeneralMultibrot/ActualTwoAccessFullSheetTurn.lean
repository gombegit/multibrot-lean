/- The true closing turn between two physically selected accesses in
ONE actual sector lift is bounded by one, independently of the order
of the two real labels. Coincident labels give zero, with the actual
based normalization selecting the same local inverse. -/
module
public import GeneralMultibrot.ActualPhysicalSheetTurn
public import GeneralMultibrot.ActualMotionAnalyticLift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.CanonicalHyperbolic
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2800000

theorem actual_two_access_full_sheet_turn {d:ℕ}(hd:2≤d){c a:ℂ}(hc:c∈multibrotSet d)
    {Y K X:Set ℂ}(B:FilledEnd Y K)(ha:a∈K)(haJ:a∈filledJuliaSet d c)
    {b:ℂ}(D:DiskCoordinates B.D b)(Q:RingCoordinates (ball (0:ℂ) 1) (D.ψ '' B.C))
    {p:ℂ→ℂ}(hp:Univ X p)(hp0:p 0=D.ψ (B.H a))
    {α β θ₀ θ₁:ℝ}(hSpan:β<α+1)(hθ₀:θ₀∈Icc α β)(hθ₁:θ₁∈Icc α β)
    {V:ℝ×ℝ→ℂ}(hVd:ContinuousOn V (Icc α β×ˢIoo 0 1))
    (hVm:MapsTo V (Icc α β×ˢIoo 0 1) (S Q.h))
    (hVphys:∀u∈Icc α β×ˢIoo (0:ℝ) 1,B.Q (D.φ (Q.P (V u)))=physicalStrip hd c (u.2,u.1))
    (hLow₀:Tendsto (fun s:ℝ=>(V (θ₀,s)).im) (𝓝[>]0) (𝓝 0))
    (hLow₁:Tendsto (fun s:ℝ=>(V (θ₁,s)).im) (𝓝[>]0) (𝓝 0))
    {κ₀ κ₁:ℝ→ℂ}{l₀ l₁:ℂ→ℂ}(L₀:OuterAccessLift p Q.P Q.h κ₀ l₀)(L₁:OuterAccessLift p Q.P Q.h κ₁ l₁)
    (hEnd₀:Tendsto (fun s:ℝ=>l₀ (V (θ₀,s))) (𝓝[>]0) (𝓝 0))
    (hEnd₁:Tendsto (fun s:ℝ=>l₁ (V (θ₁,s))) (𝓝[>]0) (𝓝 0))
    {y₀:ℂ}{N:ℂ→ℂ}(hN:ContinuousOn N (ball 0 1))(hNe:∀u∈ball (0:ℂ) 1,exp (N u)=p u-y₀):
    ∀ᶠ s:ℝ in 𝓝[>]0,‖N (l₁ (V (min θ₀ θ₁,s)))-N (l₀ (V (min θ₀ θ₁,s)))‖≤2*π:=by
  have hOrder {θ θ':ℝ}(hθ:θ∈Icc α β)(hθ':θ'∈Icc α β)(hLt:θ<θ')
      {κ κ':ℝ→ℂ}{l l':ℂ→ℂ}(L:OuterAccessLift p Q.P Q.h κ l)(L':OuterAccessLift p Q.P Q.h κ' l')
      (hLow:Tendsto (fun s:ℝ=>(V (θ,s)).im) (𝓝[>]0) (𝓝 0))
      (hEnd:Tendsto (fun s:ℝ=>l (V (θ,s))) (𝓝[>]0) (𝓝 0))
      (hEnd':Tendsto (fun s:ℝ=>l' (V (θ',s))) (𝓝[>]0) (𝓝 0)):
      ∀ᶠ s:ℝ in 𝓝[>]0,‖N (l (V (θ,s)))-N (l' (V (θ,s)))‖≤2*π:=by
    have hLt1:θ'<θ+1:=by linarith [hθ.1,hθ'.2]
    have hSub:Icc θ θ'×ˢIoo (0:ℝ) 1⊆Icc α β×ˢIoo 0 1:=
      fun z hz=>⟨⟨hθ.1.trans hz.1.1,hz.1.2.trans hθ'.2⟩,hz.2⟩
    let u:ℝ→ℂ:=fun s=>l (V (θ,s))
    have hDom:MapsTo (fun s:ℝ=>(θ,s)) (Ioo 0 1) (Icc α β×ˢIoo 0 1):=fun s hs=>⟨hθ,hs⟩
    have hC:ContinuousOn u (Ioo 0 1):=L.holo.continuousOn.comp
      (hVd.comp (continuous_const.prodMk continuous_id).continuousOn hDom) (hVm.comp hDom)
    have hM:MapsTo u (Ioo 0 1) (ball 0 1):=L.maps.comp (hVm.comp hDom)
    have hPhys:∀s∈Ioo (0:ℝ) 1,B.Q (D.φ (p (u s)))=physicalStrip hd c (s,θ):=by
      intro s hs
      change B.Q (D.φ (p (l (V (θ,s)))))=_
      rw[L.proj _ (hVm (hDom hs)),hVphys _ (hDom hs)]
    exact actual_physical_sheet_turn hd hc B ha haJ D Q hp hp0 hLt hLt1
      (hVd.mono hSub) (hVm.mono_left hSub) (fun z hz=>hVphys _ (hSub hz)) hLow L' hEnd'
      one_pos hC hM hEnd hPhys hN hNe
  rcases lt_trichotomy θ₀ θ₁ with h|h|h
  · have H:=hOrder hθ₀ hθ₁ h L₀ L₁ hLow₀ hEnd₀ hEnd₁
    filter_upwards[H] with s hs
    rw[min_eq_left h.le,norm_sub_rev]
    exact hs
  · subst θ₁
    have h0:(0:ℂ)∈ball 0 1:=by simp
    obtain ⟨r,hr,_,hInj⟩:=ActualMotionBersDifferential.inj_near isOpen_ball hp.diff h0 (hp.deriv_ne _ h0)
    filter_upwards[Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num),hEnd₀.eventually (ball_mem_nhds _ hr),hEnd₁.eventually (ball_mem_nhds _ hr)] with s hs hs0 hs1
    have hz:V (θ₀,s)∈S Q.h:=hVm ⟨hθ₀,hs⟩
    have hEq:l₀ (V (θ₀,s))=l₁ (V (θ₀,s)):=hInj hs0 hs1 (by rw[L₀.proj _ hz,L₁.proj _ hz])
    rw[min_self,hEq,sub_self,norm_zero]
    positivity
  · simpa only[min_eq_right h.le] using hOrder hθ₁ hθ₀ h L₁ L₀ hLow₁ hEnd₁ hEnd₀

end GeneralMultibrot.ActualNormalizedFilledEnd
