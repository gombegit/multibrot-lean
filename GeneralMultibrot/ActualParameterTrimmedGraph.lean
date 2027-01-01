/- The actual graph with the old fixed mark and its initial low-ray
arms removed. Its base complement belongs to the genuine dynamical
fixed-star region, and true graph motions transport the trim exactly. -/
module
public import GeneralMultibrot.ActualParameterGraphFrontier
public import GeneralMultibrot.ActualFixedStarShrinks
public import GeneralMultibrot.ActualParameterPulledMotion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.ActualParameterInitialGraph
open GeneralMultibrot.ActualRepellingFixedStar GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.Slod
namespace GeneralMultibrot.ActualParameterTrimmedGraph
set_option maxHeartbeats 1600000

def retainedLow {d:ℕ}(hd:2≤d)(A:Set ℂ)(q:ℕ)(R:ℝ)(Y:ℂ→ℂ)(c:ℂ)(k:ℕ):Set ℂ:=
  {Y c}∪{z|∃u∈A,∃t:ℝ,0<t∧t<R/(d:ℝ)^k∧
    actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q t=z}

def trimmedGraph {d:ℕ}(hd:2≤d)(A:Set ℂ)(q:ℕ)(R:ℝ)(Y:ℂ→ℂ)(c:ℂ)(k:ℕ):Set ℂ:=
  pulledGraph hd A q R Y c k\retainedLow hd A q R Y c k

theorem actual_base_trim_complement_subset_star {d q:ℕ}(hd:2≤d)
    {a x:ℂ}(ha:a∈RepellingInfinite d)(hx:ExactPeriodicPoint d a x 1)
    {A:Set ℂ}(hA:A=actualLandedPhases d hd a x)(hAn:A.Nonempty)
    {R:ℝ}(hR:0<R){Y:ℂ→ℂ}(hY:Y a=x)(k:ℕ):
    (trimmedGraph hd A q R Y a k)ᶜ⊆starRegion hd a x R k:=by
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let C:=globalChart d hd
  have hxK:=periodicPoint_bounded_orbit hx.periodic
  intro z hz
  by_cases hp:z∈pulledGraph hd A q R Y a k
  · have hr:z∈retainedLow hd A q R Y a k:=by
      by_contra h
      exact hz ⟨hp,h⟩
    rcases hr with he|⟨v,hv,t,ht,htR,he⟩
    · have he:z=x:=(mem_singleton_iff.1 he).trans hY
      rw [he]
      refine ⟨?_,?_⟩
      · change greenPotential d a x<R/(d:ℝ)^k
        rw [greenPotential_zero_of_mem_filled hd hxK]
        positivity
      · rintro ⟨u,hu,⟨s,hs,he⟩|hL⟩
        · exact ray_not_mem_filledJulia hd C ha.1 hu.1.1 hs (he.symm ▸ hxK)
        · exact hu.2 ⟨hu.1.1,hL⟩
    · have hRay:actualPeriodicRay d χ a v q t=DynamicalRays.rayPt χ a v t:=by
        unfold actualPeriodicRay
        rw [dif_pos ha.1]
      change actualPeriodicRay d χ a v q t=z at he
      rw [hRay] at he
      have hvA:v∈actualLandedPhases d hd a x:=hA ▸ hv
      have hG:greenPotential d a z=t:=by rw [←he,ray_green hd C ha.1 hvA.1 ht]
      refine ⟨?_,?_⟩
      · change greenPotential d a z<R/(d:ℝ)^k
        rwa [hG]
      · rintro ⟨u,hu,⟨s,hs,huEq⟩|hL⟩
        · have hS:greenPotential d a z=s:=by
            rw [←huEq,ray_green hd C ha.1 hu.1.1 hs]
          have hst:s=t:=hS.symm.trans hG
          have hE:=congrArg (fun w=>globalPhi d hd a w) (huEq.trans he.symm)
          rw [show globalPhi d hd a (DynamicalRays.rayPt χ a u s)=(Real.exp s:ℂ)*u from ray_phi hd C ha.1 hu.1.1 hs,
            show globalPhi d hd a (DynamicalRays.rayPt χ a v t)=(Real.exp t:ℂ)*v from ray_phi hd C ha.1 hvA.1 ht,hst] at hE
          exact hu.2 ((mul_left_cancel₀ (ofReal_ne_zero.2 (Real.exp_pos _).ne') hE).symm ▸ hvA)
        · have hzK:z∈filledJuliaSet d a:=by
            have h:=landing_mem_boundary hd C ha.1 hu.1.1 hL
            exact (isClosed_filledJuliaSet hd a).frontier_subset h
          rw [greenPotential_zero_of_mem_filled hd hzK] at hG
          linarith
  · have hReg:z∈puzzleRegion hd a (pulledPhases d k A) (R/(d:ℝ)^k):=by
      rw [actual_pulled_graph_base_eq hd ha.1 hA hAn hY] at hp
      exact not_not.mp hp
    refine ⟨hReg.1,?_⟩
    intro h
    apply hReg.2
    exact ⟨h.choose,by rw [hA];exact h.choose_spec.1.1,h.choose_spec.2⟩

theorem actual_retained_motion {d q:ℕ}(hd:2≤d){A:Set ℂ}{R:ℝ}{Y:ℂ→ℂ}
    {a c μ x:ℂ}(ha:a∈multibrotSet d)(hYa:Y a=x)
    (M:Motion)(hMark:M.H μ x=Y c)
    (hRay:∀u∈A,∀t:ℝ,0<t→
      M.H μ (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
        actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q t)(k:ℕ):
    M.H μ '' retainedLow hd A q R Y a k=retainedLow hd A q R Y c k:=by
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  have hAt(u:ℂ)(t:ℝ):actualPeriodicRay d χ a u q t=DynamicalRays.rayPt χ a u t:=by
    unfold actualPeriodicRay
    rw [dif_pos ha]
  apply subset_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    rcases hz with hz|⟨u,hu,t,ht,htR,he⟩
    · exact Or.inl (by rw [mem_singleton_iff.1 hz,hYa,hMark];rfl)
    · rw [hAt u t] at he
      rw [←he,hRay u hu t ht]
      exact Or.inr ⟨u,hu,t,ht,htR,rfl⟩
  · intro z hz
    rcases hz with hz|⟨u,hu,t,ht,htR,he⟩
    · exact ⟨x,Or.inl hYa.symm,hMark.trans (mem_singleton_iff.1 hz).symm⟩
    · exact ⟨DynamicalRays.rayPt χ a u t,Or.inr ⟨u,hu,t,ht,htR,hAt u t⟩,(hRay u hu t ht).trans he⟩

theorem actual_trimmed_motion {d q:ℕ}(hd:2≤d){A:Set ℂ}{R:ℝ}{Y:ℂ→ℂ}
    {a c μ x:ℂ}(ha:a∈multibrotSet d)(hYa:Y a=x)
    (M:Motion)(hMark:M.H μ x=Y c)
    (hRay:∀u∈A,∀t:ℝ,0<t→
      M.H μ (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
        actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q t)(k:ℕ)
    (hG:M.H μ '' pulledGraph hd A q R Y a k=pulledGraph hd A q R Y c k):
    M.H μ '' trimmedGraph hd A q R Y a k=trimmedGraph hd A q R Y c k:=by
  have hL:=actual_retained_motion (R:=R) hd ha hYa M hMark hRay k
  unfold trimmedGraph
  rw [image_diff (M.H μ).injective,hG,hL]

end GeneralMultibrot.ActualParameterTrimmedGraph
