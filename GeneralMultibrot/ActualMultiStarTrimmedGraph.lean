/- True motion of the pulled graph with all old periodic marks and their
low rays retained. Its base complement lies in the physical cluster region. -/
module
public import GeneralMultibrot.ActualMultiStarPulledMotion
public import GeneralMultibrot.ActualParameterTrimmedGraph
public import GeneralMultibrot.ActualClusterStar
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualMultiStarGraph GeneralMultibrot.ActualMultiStarMarks
open GeneralMultibrot.ActualClusterStar GeneralMultibrot.ActualDividingPeriodicPhases GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.Slod
namespace GeneralMultibrot.ActualMultiStarTrimmedGraph
set_option maxHeartbeats 2000000

def multiRetainedLow {d:ℕ}(hd:2≤d)(A:Set ℂ)(q:ℕ)(R:ℝ)(Y:ℂ→ℂ→ℂ)(c:ℂ)(k:ℕ):Set ℂ:=
  (fun u=>Y u c) '' A∪{z|∃u∈A,∃t:ℝ,0<t∧t<R/(d:ℝ)^k∧
    actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q t=z}

def multiTrimmedGraph {d:ℕ}(hd:2≤d)(A:Set ℂ)(q:ℕ)(R:ℝ)(Y:ℂ→ℂ→ℂ)(c:ℂ)(k:ℕ):Set ℂ:=
  multiPulledGraph hd A q R Y c k\multiRetainedLow hd A q R Y c k

lemma base_periodic_ray_eq {d q:ℕ}(hd:2≤d){a:ℂ}(ha:a∈multibrotSet d)(u:ℂ)(t:ℝ):
    actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) a u q t=
      DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u t:=by
  unfold actualPeriodicRay
  rw [dif_pos ha]

theorem actual_marked_vertex_of_label {d Q:ℕ}(hd:2≤d){a:ℂ}(ha:a∈multibrotSet d)
    {A:Set ℂ}(hA:A=dividingPhases d hd a Q){Y:ℂ→ℂ→ℂ}
    (hLand:∀u∈A,Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) a u Q) (𝓝[>]0) (𝓝 (Y u a)))
    {u:ℂ}(hu:u∈A):Y u a∈markedVertices d hd a Q:=by
  have huA:u∈dividingPhases d hd a Q:=hA ▸ hu
  refine ⟨u,huA,⟨huA.1.1,?_⟩⟩
  have he:actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) a u Q=DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u:=funext (base_periodic_ray_eq hd ha u)
  simpa only [he] using hLand u hu

theorem actual_multi_trim_complement_subset_cluster {d Q:ℕ}(hd:2≤d)(hQ:0<Q)
    {a:ℂ}(ha:a∈RepellingInfinite d){A:Set ℂ}(hA:A=dividingPhases d hd a Q)
    {Y:ℂ→ℂ→ℂ}(hLand:∀u∈A,Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) a u Q) (𝓝[>]0) (𝓝 (Y u a)))
    {R:ℝ}(hR:0<R)(k:ℕ):
    (multiTrimmedGraph hd A Q R Y a k)ᶜ⊆clusterRegion hd a Q R k:=by
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let C:=globalChart d hd
  have hPer:A⊆eventualPhaseSet d 0 Q:=by rw [hA];exact fun _ hu=>hu.1
  intro z hz
  by_cases hp:z∈multiPulledGraph hd A Q R Y a k
  · have hr:z∈multiRetainedLow hd A Q R Y a k:=by
      by_contra h;exact hz ⟨hp,h⟩
    rcases hr with ⟨u,hu,rfl⟩|⟨v,hv,t,ht,htR,he⟩
    · exact vertex_mem_clusterRegion hd hQ ha (actual_marked_vertex_of_label hd ha.1 hA hLand hu) hR k
    · have hvA:v∈dividingPhases d hd a Q:=hA ▸ hv
      rw [base_periodic_ray_eq hd ha.1] at he
      have hG:greenPotential d a z=t:=by rw [←he,ray_green hd C ha.1 hvA.1.1 ht]
      refine ⟨?_,?_⟩
      · change greenPotential d a z<R/(d:ℝ)^k
        rwa [hG]
      · rintro ⟨u,hu,⟨s,hs,huEq⟩|hL⟩
        · have hS:greenPotential d a z=s:=by rw [←huEq,ray_green hd C ha.1 hu.1.1 hs]
          have hst:s=t:=hS.symm.trans hG
          have hE:=congrArg (fun w=>globalPhi d hd a w) (huEq.trans he.symm)
          rw [show globalPhi d hd a (DynamicalRays.rayPt χ a u s)=(Real.exp s:ℂ)*u from ray_phi hd C ha.1 hu.1.1 hs,
            show globalPhi d hd a (DynamicalRays.rayPt χ a v t)=(Real.exp t:ℂ)*v from ray_phi hd C ha.1 hvA.1.1 ht,hst] at hE
          exact hu.2 ((mul_left_cancel₀ (ofReal_ne_zero.2 (Real.exp_pos _).ne') hE).symm ▸ hvA)
        · have hzK:z∈filledJuliaSet d a:=(isClosed_filledJuliaSet hd a).frontier_subset (landing_mem_boundary hd C ha.1 hu.1.1 hL)
          rw [greenPotential_zero_of_mem_filled hd hzK] at hG
          linarith
  · have hReg:z∈puzzleRegion hd a (pulledPhases d k A) (R/(d:ℝ)^k):=by
      rw [actual_multi_pulled_graph_base_eq hd ha.1 hPer hLand] at hp
      exact not_not.mp hp
    refine ⟨hReg.1,?_⟩
    rintro ⟨u,hu,hL⟩
    exact hReg.2 ⟨u,hA.symm ▸ hu.1,hL⟩

theorem actual_multi_trimmed_motion {d q:ℕ}(hd:2≤d){A:Set ℂ}{R:ℝ}{Y:ℂ→ℂ→ℂ}
    {a c μ:ℂ}(ha:a∈multibrotSet d)(M:Motion)
    (hMark:∀u∈A,M.H μ (Y u a)=Y u c)
    (hRay:∀u∈A,∀t:ℝ,0<t→
      M.H μ (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
        actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q t)(k:ℕ)
    (hG:M.H μ '' multiPulledGraph hd A q R Y a k=multiPulledGraph hd A q R Y c k):
    M.H μ '' multiTrimmedGraph hd A q R Y a k=multiTrimmedGraph hd A q R Y c k:=by
  have hL:M.H μ '' multiRetainedLow hd A q R Y a k=multiRetainedLow hd A q R Y c k:=by
    let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
    apply subset_antisymm
    · rintro _ ⟨z,hz,rfl⟩
      rcases hz with ⟨u,hu,rfl⟩|⟨u,hu,t,ht,htR,he⟩
      · rw [hMark u hu];exact Or.inl (mem_image_of_mem _ hu)
      · rw [base_periodic_ray_eq hd ha] at he
        rw [←he,hRay u hu t ht]
        exact Or.inr ⟨u,hu,t,ht,htR,rfl⟩
    · intro z hz
      rcases hz with ⟨u,hu,rfl⟩|⟨u,hu,t,ht,htR,he⟩
      · exact ⟨Y u a,Or.inl (mem_image_of_mem _ hu),hMark u hu⟩
      · exact ⟨DynamicalRays.rayPt χ a u t,Or.inr ⟨u,hu,t,ht,htR,base_periodic_ray_eq hd ha u t⟩,
          (hRay u hu t ht).trans he⟩
  unfold multiTrimmedGraph
  rw [image_diff (M.H μ).injective,hG,hL]
end GeneralMultibrot.ActualMultiStarTrimmedGraph
