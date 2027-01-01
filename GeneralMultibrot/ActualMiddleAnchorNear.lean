/- An actual based universal-cover anchor lies uniformly near a
true middle lift if every containing marked funnel has a positive
relative anchor height. The selected point is the literal middle
axis, which avoids every open half-funnel. -/
module
public import GeneralMultibrot.ActualStripAnchorAxisDistance
public import GeneralMultibrot.ActualStripAxisInMiddle
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1500000

theorem actual_middle_anchor_near {c:ℝ}(hc:0<c)(hc1:c≤1/2):
    ∃B:ℝ,0≤B∧∀{ι:Type}{Y:Set ℂ}{F:ι→Filter ℂ}
      {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y F P h)
      {Q:ℂ→ℂ}(hQ:Univ Y Q)
      (hLower:∀i,∀z∈S (h i/2),P i z=Q 0→c≤z.im/h i),
      ∃w∈ball (0:ℂ) 1,Q w∈actualPhysicalMiddle (Y:=Y) P h∧dd 0 w≤B:=by
  obtain ⟨B,hB,HA⟩:=actual_strip_vertical_axis_distance hc hc1
  refine ⟨B,hB,?_⟩
  intro ι Y F P h H Q hQ hLower
  by_cases ha:Q 0∈actualPhysicalMiddle (Y:=Y) P h
  · exact ⟨0,h00,ha,by simpa only [dd_self] using hB⟩
  · have hQ0:Q 0∈Y:=hQ.maps h00
    have H0:Q 0∈⋃i,P i '' S (h i/2):=by
      by_contra hn
      exact ha ⟨hQ0,hn⟩
    obtain ⟨i,z,hz,hzQ⟩:=mem_iUnion.1 H0
    have hh:=H.pos i
    have hzS:z∈S (h i):=CanonicalIdeal.half_sub hh hz
    obtain ⟨T,hT0,hTz⟩:=actual_lifted_end_chart hQ (H.af i) h00 hzS hzQ.symm
    have hzC:c≤z.im/h i:=hLower i z hz hzQ
    have hzL:z.im/h i≤1/2:=(div_le_iff₀ hh).2 (by linarith [hz.2])
    let s:ℂ:=(z.re:ℂ)+(h i/2:ℝ)*I
    have hsIm:s.im=h i/2:=by simp [s,mul_im]
    have hs:s∈S (h i):=⟨by rw[hsIm];positivity,by rw[hsIm];linarith⟩
    have hsPhys:P i s∈actualPhysicalMiddle (Y:=Y) P h:=actual_strip_axis_in_physical_middle H i hsIm
    have hsDisk:T.T' s∈ball (0:ℂ) 1:=T.maps' hs
    have hProj:Q (T.T' s)=P i s:=by
      rw [←T.proj _ hsDisk,T.right s hs]
    have hDist:=HA hh T.diff' T.maps' hzS hzC hzL
    rw [hTz] at hDist
    exact ⟨T.T' s,hsDisk,hProj.symm ▸ hsPhys,hDist⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
