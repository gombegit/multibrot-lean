/- Last endpoint of the actual common band: the selected real disk
lift differs from the reference by at most one true peripheral
deck of the nested inner ring. No global ambient covering fiber
is identified with that ring. Reconstructed unverified draft. -/
module
public import GeneralMultibrot.ActualB13NestedBandClosing
public import GeneralMultibrot.ActualB13NestedRingBasedLineRetained
public import GeneralMultibrot.ActualBasedDeckTurnBound
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDLRealAttachment
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1900000

theorem actual_common_band_last_peripheral_tip {d:ℕ}(hd:2≤d){c a:ℂ}
    (hc:c∈multibrotSet d){W Q K:Set ℂ}(hW:IsOpen W)(hK:IsCompact K)
    (hKQ:K⊆Q)(hQW:Q⊆W)(ha:a∈Q\K)
    (A:RingCoordinates W Q)(B:RingCoordinates W K)
    {α β:ℝ}(hαβ:α < β)(hβ1:β < α+1)
    (hα:α∈landingAngles d hd c a)(hβ:β∈landingAngles d hd c a)
    {V:ℝ×ℝ→ℂ}(hVc:ContinuousOn V (Icc α β×ˢIoo 0 1))
    (hVm:MapsTo V (Icc α β×ˢIoo 0 1) (S A.h))
    (hVP:∀z∈Icc α β×ˢIoo 0 1,A.P (V z)=physicalStrip hd c (z.2,z.1))
    {Z:ℂ→ℂ}(hZd:DifferentiableOn ℂ Z (S A.h))(hZm:MapsTo Z (S A.h) (S B.h))
    (hZP:∀z∈S A.h,B.P (Z z)=A.P z)
    {p P g:ℂ→ℂ}{h:ℝ}(L:ActualLiftedEnd p P h)
    (T:EndTransport B.P P g B.h h){J:ℂ→ℂ}{j:ℤ}
    (hJ:∀z∈S A.h,J z=T.T (Z z)+j)
    (hRef:Tendsto (fun t:ℝ=>L.T' (J (V (α,t)))) (𝓝[>]0) (𝓝 0))
    {m C:ℝ}(hm:0 < m)(hmh:m≤h){w:ℂ}(hw:w∈S h)
    (hwi:w.im=h/2)(hNear:dd 0 (L.T' w)≤C):
    ∃n:ℤ,|(n:ℝ)|≤1∧
      L.T' (L.T 0+n)∈ball (0:ℂ) 1∧
      dd 0 (L.T' (L.T 0+n))≤2*C+π/m∧
      Tendsto (fun t:ℝ=>L.T' (J (V (β,t)))) (𝓝[>]0) (𝓝 (L.T' (L.T 0+n))):=by
  obtain ⟨x,y,hx,hy,_,_,hxL,hyL,n,hn,hnB⟩:=actual_nested_common_band_closed_deck hd hc hW hK
    hKQ hQW ha A B hαβ hβ1 hα hβ hVc hVm hVP hZd hZm hZP
  let F:=fun z:ℂ=>L.T' (T.T z+j)
  have hFd:DifferentiableOn ℂ F (S B.h):=L.diff'.comp (T.d.add_const _)
    (fun z hz=>add_mem (T.m hz) j)
  have hF (θ:ℝ)(hθ:θ∈Icc α β){u:ℂ}(hu:u∈S B.h)
      (hL:Tendsto (fun t:ℝ=>Z (V (θ,t))) (𝓝[>]0) (𝓝 u)):
      Tendsto (fun t:ℝ=>L.T' (J (V (θ,t)))) (𝓝[>]0) (𝓝 (F u)):=by
    refine (((hFd.differentiableAt ((isOpen_S _).mem_nhds hu)).continuousAt.tendsto.comp hL)).congr' ?_
    filter_upwards[Ioo_mem_nhdsGT one_pos] with t ht
    dsimp[F];rw[hJ _ (hVm ⟨hθ,ht⟩)]
  have hxF:F x=0:=tendsto_nhds_unique (hF α (left_mem_Icc.2 hαβ.le) hx hxL) hRef
  have hBase:L.T 0=T.T x+j:=by rw[←hxF];exact L.right _ (add_mem (T.m hx) j)
  have hyF:F y=L.T' (L.T 0+n):=by
    change L.T' (T.T y+j)=L.T' (L.T 0+n)
    rw[hn,actual_nested_lift_period_int T.per x hx n,hBase]
    congr 1
    ring
  have hBound:=actual_based_deck_turn_bound hm hmh L hw hwi hNear n
  refine ⟨n,hnB,L.maps' (add_mem (L.maps (by simp)) n),hBound.trans ?_,?_⟩
  · have h:=div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnB Real.pi_pos.le) hm.le
    exact add_le_add le_rfl (by simpa only [mul_one] using h)
  · rw[←hyF]
    exact hF β (right_mem_Icc.2 hαβ.le) hy hyL

end GeneralMultibrot.ActualNormalizedFilledEnd
