/-  Genuine uniform QC sewing of compatible local piece maps.
The index type may have arbitrarily many elements; the bound is
not multiplied by the number of regions. Both inverse families
must agree on their actual overlaps. -/
module
public import GeneralMultibrot.ActualB14PieceQcLocalGermComposition
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 2800000

theorem actual_open_cover_homeomorph_sewing {ι:Type*}
    (V W:ι→Set ℂ)(hV:∀i,IsOpen (V i))(hW:∀i,IsOpen (W i))
    (hCV:(⋃i,V i)=univ)(hCW:(⋃i,W i)=univ)
    (F G:ι→ℂ→ℂ)(hF:∀i,ContinuousOn (F i) (V i))(hG:∀i,ContinuousOn (G i) (W i))
    (hFm:∀i,MapsTo (F i) (V i) (W i))(hGm:∀i,MapsTo (G i) (W i) (V i))
    (hFG:∀i,∀z∈V i,G i (F i z)=z)(hGF:∀i,∀z∈W i,F i (G i z)=z)
    (hFagree:∀i j,EqOn (F i) (F j) (V i∩V j))
    (hGagree:∀i j,EqOn (G i) (G j) (W i∩W j)):
    ∃H:ℂ≃ₜℂ,(∀i,EqOn H (F i) (V i))∧∀i,EqOn H.symm (G i) (W i):=by
  classical
  have exV(z:ℂ):∃i,z∈V i:=mem_iUnion.1 (by rw[hCV];exact mem_univ z)
  have exW(z:ℂ):∃i,z∈W i:=mem_iUnion.1 (by rw[hCW];exact mem_univ z)
  let f:ℂ→ℂ:=fun z=>F (Classical.choose (exV z)) z
  let g:ℂ→ℂ:=fun z=>G (Classical.choose (exW z)) z
  have hf:∀i,EqOn f (F i) (V i):=fun i z hz=>hFagree _ i ⟨Classical.choose_spec (exV z),hz⟩
  have hg:∀i,EqOn g (G i) (W i):=fun i z hz=>hGagree _ i ⟨Classical.choose_spec (exW z),hz⟩
  have hfi:LeftInverse g f:=by
    intro z
    obtain ⟨i,hi⟩:=exV z
    rw[hf i hi,hg i (hFm i hi),hFG i z hi]
  have hgi:RightInverse g f:=by
    intro z
    obtain ⟨i,hi⟩:=exW z
    rw[hg i hi,hf i (hGm i hi),hGF i z hi]
  have hfc:Continuous f:=by
    apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨i,hi⟩:=exV z
    exact (hF i).continuousAt ((hV i).mem_nhds hi) |>.congr
      (eventually_of_mem ((hV i).mem_nhds hi) (fun x hx=>(hf i hx).symm))
  have hgc:Continuous g:=by
    apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨i,hi⟩:=exW z
    exact (hG i).continuousAt ((hW i).mem_nhds hi) |>.congr
      (eventually_of_mem ((hW i).mem_nhds hi) (fun x hx=>(hg i hx).symm))
  let H:ℂ≃ₜℂ:={toFun:=f,invFun:=g,left_inv:=hfi,right_inv:=hgi,continuous_toFun:=hfc,continuous_invFun:=hgc}
  exact ⟨H,hf,hg⟩

theorem actual_open_cover_QC_sewing {ι:Type*}
    (V W:ι→Set ℂ)(hV:∀i,IsOpen (V i))(hW:∀i,IsOpen (W i))
    (hCV:(⋃i,V i)=univ)(hCW:(⋃i,W i)=univ)
    (F G:ι→ℂ→ℂ)(hF:∀i,ContinuousOn (F i) (V i))(hG:∀i,ContinuousOn (G i) (W i))
    (hFm:∀i,MapsTo (F i) (V i) (W i))(hGm:∀i,MapsTo (G i) (W i) (V i))
    (hFG:∀i,∀z∈V i,G i (F i z)=z)(hGF:∀i,∀z∈W i,F i (G i z)=z)
    (hFagree:∀i j,EqOn (F i) (F j) (V i∩V j))
    (hGagree:∀i j,EqOn (G i) (G j) (W i∩W j))
    {K:ℝ}(hK:1≤K)(hQc:∀i,∀z∈V i,BoundedLocalQC (F i) z K):
    ∃H:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic H β∧β.K≤K∧
      (∀i,EqOn H (F i) (V i))∧∀i,EqOn H.symm (G i) (W i):=by
  obtain ⟨H,hH,hHi⟩:=actual_open_cover_homeomorph_sewing V W hV hW hCV hCW F G hF hG hFm hGm hFG hGF hFagree hGagree
  obtain ⟨β,hβ,hβK⟩:=actual_global_QC_of_uniform_local_piece_cover V hV hCV H.isHomeomorph hK F hH hQc
  exact ⟨H,β,hβ,hβK,hH,hHi⟩

end GeneralMultibrot.ActualB14PieceQc
