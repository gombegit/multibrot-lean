/- Closing a marked round cycle: the first side comes back by one
integer shift, while the actual other side may change access. A
bounded change of the genuine omitted-point logarithm controls
the latter; no equality of distinct access branches is assumed. -/
module
public import GeneralMultibrot.ActualEmbeddedRoundsCycleGeometry
public import GeneralMultibrot.ActualMarkedTurnCore
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2900000

theorem actual_embedded_rounds_closing_bound {m H C M b:ℝ}
    (hm:0<m)(hH:0<H)(hC:0≤C)(hM0:0≤M)(hb:0≤b):
    ∃Bclose:ℝ,0≤Bclose∧∀{h:ℝ}(hmh:m≤h)
      {A A' B B' N:ℂ→ℂ}(EA:EmbeddedMarkedStrip h H A)
      (hBd:DifferentiableOn ℂ B (S h))(hBm:MapsTo B (S h) (ball 0 1))
      (hB'd:DifferentiableOn ℂ B' (S h))(hB'm:MapsTo B' (S h) (ball 0 1))
      (n:ℤ)(hA:∀z∈S h,A' z=A (z+n))
      (hN:DifferentiableOn ℂ N (ball 0 1))
      (hM:∀u,‖u‖<1→dd 0 u≤C+π/m→‖N u-N 0‖≤M)
      (hEq:∀z∈S h,exp (N (B' z))=exp (N (B (z+n))))
      {c:ℂ}(hc:‖c‖=2*π)
      (hStep:∀z∈S h,N (B (z+1))=N (B z)+c)
      (hSeed:∃z∈S h,‖N (B' z)-N (B (z+n))‖≤2*π*b)
      {x y x' y':ℂ}(hx:x.im=h/2)(hy:y.im=h/2)(hx':x'.im=h/2)(hy':y'.im=h/2)
      (hAx:dd 0 (A x)≤C)(hBy:dd 0 (B y)≤C)(hAx':dd 0 (A' x')≤C)(hBy':dd 0 (B' y')≤C),
      |(x'.re-y'.re)-(x.re-y.re)|≤Bclose:=by
  obtain ⟨D,hD,hDisp⟩:=actual_embedded_strip_displacement hm hH (show 0≤2*C by positivity)
  refine ⟨D+M/π+b+1,by positivity,?_⟩
  intro h hmh A A' B B' N EA hBd hBm hB'd hB'm n hA hN hM hEq c hc hStep hSeed
    x y x' y' hx hy hx' hy' hAx hBy hAx' hBy'
  have hh:=hm.trans_le hmh
  have hxS:x∈S h:=⟨by rw[hx];positivity,by rw[hx];linarith⟩
  have hx'S:x'∈S h:=⟨by rw[hx'];positivity,by rw[hx'];linarith⟩
  have hyS:y∈S h:=⟨by rw[hy];positivity,by rw[hy];linarith⟩
  have hShift:MapsTo (fun z:ℂ=>z+n) (S h) (S h):=fun _ hz=>add_mem hz n
  have hxN:x'+n∈S h:=hShift hx'S
  have hxNim:(x'+(n:ℂ)).im=h/2:=by simpa using hx'
  obtain ⟨hAd,hAm⟩:=actual_embedded_marked_strip_holo EA
  have hD₁:dd (A x) (A (x'+n))≤2*C:=by
    have T:=dd_tri (mem_ball_zero_iff.1 (hAm hxS)) (show ‖(0:ℂ)‖<1 by simp)
      (mem_ball_zero_iff.1 (hAm hxN))
    rw[hA _ hx'S] at hAx'
    rw[dd_comm (A x) 0] at T
    linarith
  rw[EA.eq _ hxS,EA.eq _ hxN] at hD₁
  have hX:=hDisp hmh EA.hk EA.hkH EA.E EA.diff EA.maps EA.period hx hxNim hD₁
  let L₀:=fun z:ℂ=>B (z+n)
  have hL₀d:DifferentiableOn ℂ L₀ (S h):=hBd.comp (by fun_prop) hShift
  have hL₀m:MapsTo L₀ (S h) (ball 0 1):=hBm.comp hShift
  have hL₀step:∀z∈S h,N (L₀ (z+1))=N (L₀ z)+c:=by
    intro z hz
    change N (B (z+1+n))=N (B (z+n))+c
    rw[show z+1+n=z+n+1 by ring,hStep _ (hShift hz)]
  let s:=y-(n:ℂ)
  have hs:s∈S h:=by simpa[s,sub_eq_add_neg] using add_mem hyS (-n)
  have hsIm:s.im=h/2:=by simp[s,sub_im,hy]
  have hsNear:dd 0 (L₀ s)≤C:=by simpa[L₀,s] using hBy
  have hY:=actual_marked_turn_core hm hmh hN hM hL₀d hL₀m hB'd hB'm hEq hc hL₀step hSeed hsIm hy' hsNear hBy'
  change |x.re-(x'.re+(n:ℝ))|≤D at hX
  change |y'.re-(y.re-(n:ℝ))|≤M/π+b+1 at hY
  have H₁: (x'.re-y'.re)-(x.re-y.re)=-(x.re-(x'.re+(n:ℝ)))-(y'.re-(y.re-(n:ℝ))) :=by ring
  rw[H₁]
  have T:=abs_sub_le (-(x.re-(x'.re+(n:ℝ)))) (0:ℝ) (y'.re-(y.re-(n:ℝ)))
  simp only[sub_zero,zero_sub,abs_neg] at T
  linarith

end GeneralMultibrot.ActualNormalizedFilledEnd
