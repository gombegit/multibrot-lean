/- A true original finite-ray comparison maps EVERY selected
subgraph formed from any subset of its actual ray phases; the
high radius can be coarser than the motion cutoff. Hence one
may use a larger phase graph to construct the motion while
retaining precisely the literal older marked graph for proper
terminal classes. No unwanted additional slit is imposed on
the compact terminal petal. -/
module
public import GeneralMultibrot.ActualB13PhysicalRayGraphImage
public import GeneralMultibrot.ActualPuzzlePullbackRecurrence
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualPuzzlePullbackRecurrence
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2700000

theorem actual_selected_complete_ray_graph_image {d:ℕ}(hd:2≤d){a b:ℂ}{A:Set ℂ}
    (F:ℂ≃ₜℂ)
    (hRay:∀u∈A,∀t:ℝ,0<t→F (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b u t):
    F '' completeRaySet hd a A=completeRaySet hd b A:=by
  apply subset_antisymm
  · rintro _ ⟨z,⟨u,hu,hz|hz⟩,rfl⟩
    · obtain ⟨t,ht,he⟩:=hz
      exact ⟨u,hu,Or.inl ⟨t,ht,(hRay u hu t ht).symm.trans (congrArg F he)⟩⟩
    · refine ⟨u,hu,Or.inr ?_⟩
      exact ((F.continuous.tendsto z).comp hz).congr' (by
        filter_upwards[self_mem_nhdsWithin] with t ht
        exact hRay u hu t ht)
  · rintro z ⟨u,hu,hz|hz⟩
    · obtain ⟨t,ht,he⟩:=hz
      exact ⟨_,⟨u,hu,Or.inl ⟨t,ht,rfl⟩⟩,(hRay u hu t ht).trans he⟩
    · refine ⟨F.symm z,⟨u,hu,Or.inr ?_⟩,F.apply_symm_apply z⟩
      exact ((F.symm.continuous.tendsto z).comp hz).congr' (by
        filter_upwards[self_mem_nhdsWithin] with t ht
        change F.symm (rayPt (fun p=>globalChi d hd p.1 p.2) b u t)=_
        rw[←hRay u hu t ht,F.symm_apply_apply])

theorem actual_selected_coarse_puzzle_image {d:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d)(F:ℂ≃ₜℂ)
    {A:Set ℂ}(hRay:∀u∈A,∀t:ℝ,0<t→F (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b u t)
    {R h:ℝ}(hR:0<R)(hRh:R≤h)
    (hHigh:∀u:ℂ,‖u‖=1→∀t≥R,F (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b u t):
    F '' puzzleRegion hd a A h=puzzleRegion hd b A h:=by
  have hO:=actual_high_region_image_from_true_rays hd ha hb F hR hRh hHigh
  have hG:=actual_selected_complete_ray_graph_image hd F hRay
  have hU(c:ℂ):puzzleRegion hd c A h=({z:ℂ|h≤greenPotential d c z}∪completeRaySet hd c A)ᶜ:=by
    ext z;simp only[puzzleRegion,mem_diff,mem_setOf_eq,mem_compl_iff,mem_union,not_or,not_le]
  rw[hU,hU,F.image_compl,image_union,hO,hG]

theorem actual_selected_coarse_component_image {d:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d)(F:ℂ≃ₜℂ)
    {A:Set ℂ}(hRay:∀u∈A,∀t:ℝ,0<t→F (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b u t)
    {R h:ℝ}(hR:0<R)(hRh:R≤h)
    (hHigh:∀u:ℂ,‖u‖=1→∀t≥R,F (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b u t)
    {z w:ℂ}(hz:z∈puzzleRegion hd a A h)(hw:F z=w):
    F '' connectedComponentIn (puzzleRegion hd a A h) z=
      connectedComponentIn (puzzleRegion hd b A h) w:=by
  rw[F.image_connectedComponentIn hz,actual_selected_coarse_puzzle_image hd ha hb F hRay hR hRh hHigh,hw]

end GeneralMultibrot.ActualNormalizedFilledEnd
