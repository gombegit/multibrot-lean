/- Literal physical inverse identities through every intermediate
phase of a full marked return. Iterating the same chosen inverse
is essential: this never substitutes a fresh inverse at a phase. -/
module
public import GeneralMultibrot.ActualBushInversePhysicalIdentity
public import GeneralMultibrot.ActualCrossOuterPhysicalPull
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1400000

theorem actual_physical_inverse_iterate {F R G:ℂ→ℂ}
    (hGd:DifferentiableOn ℂ G (ball 0 1))(hGm:MapsTo G (ball 0 1) (ball 0 1))(hG0:G 0=0)
    (hBack:∀z∈ball (0:ℂ) 1,F (R (G z))=R z)(n:ℕ):
    DifferentiableOn ℂ (G^[n]) (ball 0 1)∧MapsTo (G^[n]) (ball 0 1) (ball 0 1)∧
      (G^[n]) 0=0∧∀z∈ball (0:ℂ) 1,(F^[n]) (R ((G^[n]) z))=R z:=by
  induction n with
  | zero=>simp[iterate_zero,differentiableOn_id,mapsTo_id]
  | succ n ih=>
    obtain ⟨hnd,hnm,hn0,hn⟩:=ih
    refine ⟨?_,hGm.iterate _,?_,?_⟩
    · rw[iterate_succ'];exact hGd.comp hnd hnm
    · rw[iterate_succ_apply',hn0,hG0]
    · intro z hz
      rw[iterate_succ_apply',iterate_succ_apply,hn _ (hGm hz),hBack _ hz]

theorem actual_physical_inverse_intermediate {F R G:ℂ→ℂ}
    (hGd:DifferentiableOn ℂ G (ball 0 1))(hGm:MapsTo G (ball 0 1) (ball 0 1))(hG0:G 0=0)
    (hBack:∀z∈ball (0:ℂ) 1,F (R (G z))=R z)
    {q j:ℕ}(hj:j≤q){z:ℂ}(hz:z∈ball (0:ℂ) 1):
    R ((G^[q-j]) z)=(F^[j]) (R ((G^[q]) z)):=by
  have hEq:q=j+(q-j):=by omega
  have H:∀t∈ball (0:ℂ) 1,(F^[j]) (R ((G^[j]) t))=R t:=
    (actual_physical_inverse_iterate hGd hGm hG0 hBack j).2.2.2
  conv_rhs=>rw[hEq,iterate_add_apply]
  exact (H _ ((hGm.iterate _) hz)).symm

end GeneralMultibrot.ActualNormalizedFilledEnd
