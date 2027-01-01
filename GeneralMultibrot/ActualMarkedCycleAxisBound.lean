/- Uniform proximity of every prescribed lifted peripheral axis to
the true based anchor. The source and target ends are the actual
ones in the same complete marked surface. The based inverse map
satisfies the exact physical and marked deck equations; no
replacement of the designated lift by an arbitrary near lift. -/
module
public import GeneralMultibrot.ActualCyclicAxisShiftedAnchor
public import GeneralMultibrot.ActualDeckFollowAxisNear
public import GeneralMultibrot.ActualDeckFollowPinnedMark
public import GeneralMultibrot.ActualMiddleAnchorNear
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2000000

theorem actual_marked_cycle_axis_bound {d q:ℕ}(hq:2≤q)
    {m H c k:ℝ}(hm:0<m)(hH:0<H)(hc:0<c)(hc1:c≤1/2)(hk:0<k)(hk1:k<1):
    ∃B:ℝ,0<B∧∀{ι:Type}{Y:Set ℂ}{F:ι→Filter ℂ}
      {P:ι→ℂ→ℂ}{h:ι→ℝ}(A:Sys Y F P h)
      {p:ℂ→ℂ}(hp:Univ Y p)
      (j:Fin q→ι)(hHeight:∀i,m≤h (j i)∧h (j i)≤H)
      (L:∀i,ActualLiftedEnd p (P (j i)) (h (j i)))
      {G:ℂ→ℂ}(hG:DifferentiableOn ℂ G (ball 0 1))
      (hGm:MapsTo G (ball 0 1) (ball 0 1))(hG0:G 0=0)
      (hCon:∀z∈ball (0:ℂ) 1,p z∈actualPhysicalMiddle (Y:=Y) P h→
        ‖deriv G z‖*(1-‖z‖^2)≤k*(1-‖G z‖^2))
      (hAnchor:∀i,∀z∈S (h i/2),P i z=p 0→c≤z.im/h i)
      (e:Fin q→ℕ)(he:∀i,e i≤d)
      (hPeriodic:∀i,∀z∈S (h (j (childSuccessor hq i))),
        p (G ((L (childSuccessor hq i)).T' (z+(e i:ℂ))))=
        p (G ((L (childSuccessor hq i)).T' z)))
      (hPin:∀i,∃z∈S (h (j (childSuccessor hq i))),
        G ((L (childSuccessor hq i)).T' (z+(e i:ℂ)))=
          (L i).T' ((L i).T (G ((L (childSuccessor hq i)).T' z))+1)),
      ∀i,∃w∈S (h (j i)),w.im=h (j i)/2∧dd 0 ((L i).T' w)<B:=by
  obtain ⟨C,hC,hNear⟩:=actual_deck_follow_axis_near (d:=d) hm hH
  obtain ⟨D,hD,hAnch⟩:=actual_middle_anchor_near hc hc1
  refine ⟨(C+2*D)/(1-k)+1,by positivity,?_⟩
  intro ι Y F P h A p hp j hHeight L G hG hGm hG0 hCon hAnchor e he hPeriodic hPin
  let V:Fin q→Set ℂ:=fun i=>(L i).T' '' {z∈S (h (j i)) | z.im=h (j i)/2}
  have hV:∀i,(V i).Nonempty:=by
    intro i
    let z:ℂ:=(h (j i)/2:ℝ)*I
    have hzIm:z.im=h (j i)/2:=by simp[z,mul_im]
    have hz:z∈S (h (j i)):=⟨by rw[hzIm];exact half_pos (A.pos (j i)),by rw[hzIm];linarith [A.pos (j i)]⟩
    exact ⟨(L i).T' z,mem_image_of_mem _ ⟨hz,hzIm⟩⟩
  have hVD:∀i,V i⊆ball (0:ℂ) 1:=by
    rintro i w ⟨z,hz,rfl⟩
    exact (L i).maps' hz.1
  have hVM:∀i,∀w∈V i,p w∈actualPhysicalMiddle (Y:=Y) P h:=by
    rintro i w ⟨z,hz,rfl⟩
    have hpEq:p ((L i).T' z)=P (j i) z:=by
      rw [←(L i).proj _ ((L i).maps' hz.1),(L i).right _ hz.1]
    rw[hpEq]
    exact actual_strip_axis_in_physical_middle A (j i) hz.2
  obtain ⟨o,ho,hOM,hOB⟩:=hAnch A hp hAnchor
  have hCyc:∀i,∀z∈V i,dd (G o) (G z)≤k*dd o z:=by
    intro i z hz
    exact actual_filled_middle_geodesic_contraction hp A.af hG hGm hk.le hCon
      (mem_ball_zero_iff.1 ho) (mem_ball_zero_iff.1 (hVD i hz)) hOM (hVM i z hz)
  have hFollow:∀i,∀z∈V (childSuccessor hq i),∃w∈V i,dd (G z) w≤C:=by
    intro i z hz
    obtain ⟨s,hs,rfl⟩:=hz
    obtain ⟨t,ht,hPinEq⟩:=hPin i
    have hDeck:=actual_deck_follow_from_pinned_mark hp (A.af (j i))
      (A.pos (j (childSuccessor hq i))) (L i) (L (childSuccessor hq i))
      hG hGm (hPhysical:=hPeriodic i) ht hPinEq
    obtain ⟨w,hw,hwIm,Hdist⟩:=hNear (A.pos (j i)) (hHeight i).2
      (hHeight (childSuccessor hq i)).1 (L i) (L (childSuccessor hq i)) hG hGm (he i)
      (fun x hx=>hDeck x ⟨by rw[hx];exact half_pos (A.pos (j (childSuccessor hq i))),by rw[hx];linarith [A.pos (j (childSuccessor hq i))]⟩)
      s hs.2
    exact ⟨(L i).T' w,mem_image_of_mem _ ⟨hw,hwIm⟩,Hdist⟩
  intro i
  obtain ⟨w,hw,hBound⟩:=actual_cyclic_axis_shifted_anchor hq hk hk1 hC hD hG hGm hG0
    V hV hVD (mem_ball_zero_iff.1 ho) hOB hCyc hFollow i
  obtain ⟨s,hs,rfl⟩:=hw
  exact ⟨s,hs.1,hs.2,hBound⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
