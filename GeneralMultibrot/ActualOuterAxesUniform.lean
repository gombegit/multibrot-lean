/- Uniform near-anchor outer axes for a finite family of actual
accesses. The number of accesses is irrelevant to the bound:
a finite maximum closes the same contraction as for inner petals. -/
module
public import GeneralMultibrot.ActualFiniteAxisShiftedAnchor
public import GeneralMultibrot.ActualDeckFollowAxisNear
public import GeneralMultibrot.ActualMiddleAnchorNear
public import GeneralMultibrot.ActualFilledMiddleGeodesicContraction
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.CanonicalHyperbolic
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2300000

theorem actual_outer_axes_uniform {d:ℕ}{m H c k:ℝ}(hm:0<m)(hH:0<H)
    (hc:0<c)(hc1:c≤1/2)(hk:0<k)(hk1:k<1):
    ∃C:ℝ,0<C∧∀{q:ℕ}(hq:0<q)(next:Fin q→Fin q)
      {ι:Type}{Y:Set ℂ}{F:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
      (A:Sys Y F P h){p:ℂ→ℂ}(hp:UnboundedCuspTheory.Univ Y p)
      (o:ι)(hh:m≤h o∧h o≤H)(L:Fin q→ActualLiftedEnd p (P o) (h o))
      {G:ℂ→ℂ}(hG:DifferentiableOn ℂ G (ball 0 1))
      (hGm:MapsTo G (ball 0 1) (ball 0 1))(hG0:G 0=0)
      (hCon:∀z∈ball (0:ℂ) 1,p z∈actualPhysicalMiddle (Y:=Y) P h→
        ‖deriv G z‖*(1-‖z‖^2)≤k*(1-‖G z‖^2))
      (hAnchor:∀i,∀z∈S (h i/2),P i z=p 0→c≤z.im/h i)
      (hDeck:∀i,∀z∈S (h o),G ((L (next i)).T' (z+(d:ℂ)))=
        (L i).T' ((L i).T (G ((L (next i)).T' z))+1)),
      ∀i,∃w∈S (h o),w.im=h o/2∧dd 0 ((L i).T' w)<C:=by
  obtain ⟨C,hC,hNear⟩:=actual_deck_follow_axis_near (d:=d) hm hH
  obtain ⟨B,hB,hAnch⟩:=actual_middle_anchor_near hc hc1
  refine ⟨(C+2*B)/(1-k)+1,by positivity,?_⟩
  intro q hq next ι Y F P h A p hp o hh L G hG hGm hG0 hCon hAnchor hDeck
  let T:Fin q→Set ℂ:=fun i=>(L i).T' '' {z∈S (h o)|z.im=h o/2}
  have hT:∀i,(T i).Nonempty:=by
    intro i
    let z:ℂ:=(h o/2:ℝ)*I
    have hz:z∈S (h o):=by simp[z,S,A.pos o]
    exact ⟨(L i).T' z,mem_image_of_mem _ ⟨hz,by simp[z,mul_im]⟩⟩
  have hTD:∀i,T i⊆ball (0:ℂ) 1:=by rintro i _ ⟨z,hz,rfl⟩;exact (L i).maps' hz.1
  have hTM:∀i,∀w∈T i,p w∈actualPhysicalMiddle (Y:=Y) P h:=by
    rintro i w ⟨z,hz,rfl⟩
    have hpEq:p ((L i).T' z)=P o z:=by
      rw[←(L i).proj _ ((L i).maps' hz.1),(L i).right _ hz.1]
    rw[hpEq]
    exact actual_strip_axis_in_physical_middle A o hz.2
  obtain ⟨b,hb,hbM,hbB⟩:=hAnch A hp hAnchor
  have hContract:∀i,∀z∈T i,dd (G b) (G z)≤k*dd b z:=by
    intro i z hz
    exact actual_filled_middle_geodesic_contraction hp A.af hG hGm hk.le hCon
      (mem_ball_zero_iff.1 hb) (mem_ball_zero_iff.1 (hTD i hz)) hbM (hTM i z hz)
  have hFollow:∀i,∀z∈T (next i),∃w∈T i,dd (G z) w≤C:=by
    intro i z hz
    obtain ⟨s,hs,rfl⟩:=hz
    obtain ⟨w,hw,hwIm,hDist⟩:=hNear (A.pos o) hh.2 hh.1 (L i) (L (next i)) hG hGm le_rfl
      (fun x hx=>hDeck i x ⟨by rw[hx];exact half_pos (A.pos o),by rw[hx];linarith [A.pos o]⟩) s hs.2
    exact ⟨(L i).T' w,mem_image_of_mem _ ⟨hw,hwIm⟩,hDist⟩
  intro i
  obtain ⟨w,hw,hDist⟩:=actual_finite_axis_shifted_anchor hq next hk hk1 hC hB hG hGm hG0 T hT hTD
    (mem_ball_zero_iff.1 hb) hbB hContract hFollow i
  obtain ⟨s,hs,rfl⟩:=hw
  exact ⟨s,hs.1,hs.2,hDist⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
