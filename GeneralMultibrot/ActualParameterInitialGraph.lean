/- True initial graph on every physical parameter in the base
puzzle. Its full image under the previously constructed holomorphic
motion is the actual cut graph, including the entire high region. -/
module
public import GeneralMultibrot.ActualParameterPuzzleInitialMotion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualParameterPuzzleInitialMotion GeneralMultibrot.ActualParameterPuzzlePhaseAvoidance
open GeneralMultibrot.Slod
namespace GeneralMultibrot.ActualParameterInitialGraph
set_option maxHeartbeats 1700000

def initialGraph {d:ℕ}(hd:2≤d)(A:Set ℂ)(q:ℕ)(R:ℝ)(Y:ℂ→ℂ)(c:ℂ):Set ℂ:=
  {z|R≤greenPotential d c z}∪({Y c}∪
    {z|∃u∈A,∃t:ℝ,0<t∧actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q t=z})

def pulledGraph {d:ℕ}(hd:2≤d)(A:Set ℂ)(q:ℕ)(R:ℝ)(Y:ℂ→ℂ)(c:ℂ)(n:ℕ):Set ℂ:=
  ((criticalIter d c)^[n]) ⁻¹' initialGraph hd A q R Y c

theorem actual_high_green_points_of_rays {d:ℕ}(hd:2≤d){c z:ℂ}{R:ℝ}
    (hR:greenPotential d c 0<R)(hz:R≤greenPotential d c z):
    ∃u:ℂ,‖u‖=1∧∃t:ℝ,R≤t∧DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c u t=z:=by
  let t:=greenPotential d c z
  let w:=globalPhi d hd c z
  have hDom:(c,z)∈dynamicalDomain d:=hR.trans_le hz
  have hw:‖w‖=Real.exp t:=(globalChart d hd).phi_norm _ hDom
  have hE:0<Real.exp t:=Real.exp_pos _
  let u:=w/(Real.exp t:ℂ)
  have hu:‖u‖=1:=by
    rw [show u=w/(Real.exp t:ℂ) from rfl,norm_div,hw,Complex.norm_real,Real.norm_of_nonneg hE.le,div_self hE.ne']
  refine ⟨u,hu,t,hz,?_⟩
  change globalChi d hd c ((Real.exp t:ℂ)*u)=z
  have he:(Real.exp t:ℂ)*u=w:=by dsimp [u];field_simp [ofReal_ne_zero.mpr hE.ne']
  rw [he]
  exact (globalChart d hd).chi_phi _ hDom

theorem actual_initial_graph_motion_image {d q:ℕ}(hd:2≤d){A:Set ℂ}{R:ℝ}{Y:ℂ→ℂ}
    {a c x μ:ℂ}(ha:a∈multibrotSet d)(haY:Y a=x)
    (hRa:greenPotential d a 0<R)(hRc:greenPotential d c 0<R)
    (M:Motion)(hY:M.H μ x=Y c)
    (hRay:∀u∈A,∀t:ℝ,0<t→
        M.H μ (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
          actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q t)
    (hHigh:∀u:ℂ,‖u‖=1→∀t:ℝ,R≤t→
        M.H μ (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
          DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c u t):
    M.H μ '' initialGraph hd A q R Y a=initialGraph hd A q R Y c:=by
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  have hAt(u:ℂ)(t:ℝ):actualPeriodicRay d χ a u q t=DynamicalRays.rayPt χ a u t:=by
    unfold actualPeriodicRay
    rw [dif_pos ha]
  apply subset_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    rcases hz with hz|hz
    · obtain ⟨u,hu,t,ht,he⟩:=actual_high_green_points_of_rays hd hRa hz
      rw [←he,hHigh u hu t ht]
      exact Or.inl (by change R≤greenPotential d c (DynamicalRays.rayPt χ c u t);rw [ray_green_any (globalChart d hd) hu (hRc.trans_le ht)];exact ht)
    · rcases hz with hz|⟨u,hu,t,ht,he⟩
      · rw [mem_singleton_iff.1 hz,haY,hY]
        exact Or.inr (Or.inl rfl)
      · rw [hAt u t] at he
        rw [←he,hRay u hu t ht]
        exact Or.inr (Or.inr ⟨u,hu,t,ht,rfl⟩)
  · intro z hz
    rcases hz with hz|hz
    · obtain ⟨u,hu,t,ht,he⟩:=actual_high_green_points_of_rays hd hRc hz
      refine ⟨DynamicalRays.rayPt χ a u t,Or.inl ?_,(hHigh u hu t ht).trans he⟩
      change R≤greenPotential d a (DynamicalRays.rayPt χ a u t)
      rw [ray_green_any (globalChart d hd) hu (hRa.trans_le ht)]
      exact ht
    · rcases hz with hz|⟨u,hu,t,ht,he⟩
      · refine ⟨x,Or.inr (Or.inl haY.symm),?_⟩
        exact hY.trans (mem_singleton_iff.1 hz).symm
      · refine ⟨DynamicalRays.rayPt χ a u t,Or.inr (Or.inr ⟨u,hu,t,ht,hAt u t⟩),?_⟩
        exact (hRay u hu t ht).trans he

theorem actual_initial_graph_base_eq {d q:ℕ}(hd:2≤d){a x:ℂ}(ha:a∈multibrotSet d)
    {A:Set ℂ}(hA:A=actualLandedPhases d hd a x)(hAn:A.Nonempty)
    {R:ℝ}{Y:ℂ→ℂ}(hY:Y a=x):
    initialGraph hd A q R Y a=(puzzleRegion hd a A R)ᶜ:=by
  ext z
  change R≤greenPotential d a z∨z=Y a∨(∃u∈A,∃t:ℝ,0<t∧
    actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) a u q t=z)↔
    z∉({w:ℂ|greenPotential d a w<R}\completeRaySet hd a A)
  have hAt(u:ℂ)(t:ℝ):actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) a u q t=
      DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u t:=by
    unfold actualPeriodicRay
    rw [dif_pos ha]
  constructor
  · intro h hz
    rcases h with h|h|⟨u,hu,t,ht,he⟩
    · exact not_lt_of_ge h hz.1
    · obtain ⟨u,hu⟩:=hAn
      have hU:u∈actualLandedPhases d hd a x:=hA ▸ hu
      exact hz.2 ⟨u,hu,Or.inr ((h.trans hY).symm ▸ hU.2)⟩
    · exact hz.2 ⟨u,hu,Or.inl ⟨t,ht,(hAt u t).symm.trans he⟩⟩
  · intro h
    by_cases hG:R≤greenPotential d a z
    · exact Or.inl hG
    · have hz:z∈completeRaySet hd a A:=by
        by_contra hn
        exact h ⟨lt_of_not_ge hG,hn⟩
      obtain ⟨u,hu,hU⟩:=hz
      rcases hU with ⟨t,ht,he⟩|hL
      · exact Or.inr (Or.inr ⟨u,hu,t,ht,(hAt u t).trans he⟩)
      · have h:u∈actualLandedPhases d hd a x:=hA ▸ hu
        exact Or.inr (Or.inl ((tendsto_nhds_unique hL h.2).trans hY.symm))

theorem actual_pulled_graph_base_eq {d q:ℕ}(hd:2≤d){a x:ℂ}(ha:a∈multibrotSet d)
    {A:Set ℂ}(hA:A=actualLandedPhases d hd a x)(hAn:A.Nonempty)
    {R:ℝ}{Y:ℂ→ℂ}(hY:Y a=x)(n:ℕ):
    pulledGraph hd A q R Y a n=(puzzleRegion hd a (pulledPhases d n A) (R/(d:ℝ)^n))ᶜ:=by
  unfold pulledGraph
  rw [actual_initial_graph_base_eq hd ha hA hAn hY,preimage_compl,
    actual_puzzle_region_preimage_exact hd ha (fun u hu=>(show u∈actualLandedPhases d hd a x from hA ▸ hu).1) R n]

end GeneralMultibrot.ActualParameterInitialGraph
