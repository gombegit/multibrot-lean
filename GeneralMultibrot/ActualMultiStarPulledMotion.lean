/- Actual holomorphic motions of the entire pulled physical graphs
over each true parameter puzzle piece. The canonical phase cuts
exclude the critical value through that depth; exact root lifting
then transports all earlier graphs and the genuine dynamics. -/
module
public import GeneralMultibrot.ActualMultiStarBaseFamily
public import GeneralMultibrot.ActualMultiStarGraphAvoidance
public import GeneralMultibrot.ActualParameterPulledGraphAvoidance
public import GeneralMultibrot.ActualParameterGraphIterateLift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualParameterPuzzleGeometry GeneralMultibrot.ActualParameterPuzzleNest
open GeneralMultibrot.ActualParameterInitialGraph
open GeneralMultibrot.ActualParameterPulledGraphAvoidance GeneralMultibrot.ActualParameterGraphLift
open GeneralMultibrot.ActualParameterGraphIterateLift GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.Slod
open GeneralMultibrot.ActualMultiStarBaseFamily GeneralMultibrot.ActualMultiStarGraph
open GeneralMultibrot.ActualMultiStarGraphAvoidance GeneralMultibrot.ActualMultiStarMarks
namespace GeneralMultibrot.ActualMultiStarPulledMotion
set_option maxHeartbeats 2000000

theorem actual_multistar_pulled_motion {d q:ℕ}(hd:2≤d)(hq:0<q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a:ℂ}(ha:a∈RepellingInfinite d){A:Set ℂ}(hQ:A⊆eventualPhaseSet d 0 q)
    (hF:MapsTo (fun z:ℂ=>z^d) A A){R:ℝ}(hR:0<R):
    let U:=fun n:ℕ=>parameterPiece E A (R/(d:ℝ)) a n
    ∃Y:Labels (q:=q) hd A (U 0) a,
      ∀n:ℕ,∃D:DiskCoordinates (U n) a,∃M:Motion,
        (∀j≤n+1,∀c∈U n,
          M.H (D.ψ c) '' multiPulledGraph hd A q R Y.Y a j=multiPulledGraph hd A q R Y.Y c j)∧
        (∀z∈multiPulledGraph hd A q R Y.Y a (n+1),∀c∈U n,
          criticalIter d c (M.H (D.ψ c) z)=M.H (D.ψ c) (criticalIter d a z))∧
        (∀u∈A,∀c∈U n,M.H (D.ψ c) (Y.Y u a)=Y.Y u c)∧
        (∀u∈A,∀t:ℝ,0<t→∀c∈U n,
          M.H (D.ψ c) (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
            actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q t)∧
        ∀u:ℂ,‖u‖=1→∀t:ℝ,R≤t→∀c∈U n,
          M.H (D.ψ c) (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
            DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c u t:=by
  intro U
  obtain ⟨Y,F,hFwd,hComm,hMY,hRay,hHigh⟩:=actual_multistar_base_graph_family hd hq E hE ha hQ hF hR
  let S:=multiInitialGraph hd A q R Y.Y
  have hR':0<R/(d:ℝ):=by positivity
  have hMono:Antitone U:=actual_parameterPiece_antitone hd E hF hR' a
  have hIt(c:ℂ)(j:ℕ):iteratedMarks d S j c=multiPulledGraph hd A q R Y.Y c j:=
    iteratedMarks_eq_preimage d S c j
  refine ⟨Y,?_⟩
  intro n
  have hU0:U n⊆U 0:=hMono (Nat.zero_le n)
  have hGeom:=actual_parameterPiece_geometry hd hq E hE hQ hR' ha n
  have haU:a∈U n:=hGeom.1
  have hUo:IsOpen (U n):=hGeom.2.1
  have hUs:IsSimplyConnected (U n):=hGeom.2.2.1
  have hUb:Bornology.IsBounded (U n):=hGeom.2.2.2.1.isBounded.subset subset_closure
  obtain ⟨D⟩:=actual_disk_coordinates hUo hUs hUb haU
  let G:MovingMarks (U n) a S:={
    g:=F.g
    holo:=fun z hz=>(F.holo z hz).mono hU0
    base:=F.base
    bij:=fun c hc=>F.bij c (hU0 hc)}
  have hAvoid:∀j<n+1,∀c∈U n,c∉iteratedMarks d S j c:=by
    intro j hj c hc
    rw [hIt]
    exact actual_multistar_pulled_graph_avoidance hd hq E hE hQ hF hR Y.periodic Y.land (by omega) hc
  obtain ⟨M,hDepth,hRet,hDin⟩:=actual_iterated_moving_marks_plane_motion hd hUo hUs haU D G
    (fun c hc=>hFwd c (hU0 hc)) (fun z hz c hc=>hComm z hz c (hU0 hc)) (n+1) hAvoid
  refine ⟨D,M,?_,?_,?_,?_,?_⟩
  · intro j hj c hc
    simpa only [hIt] using hDepth j hj c hc
  · intro z hz c hc
    apply hDin z _ c hc
    rw [hIt]
    exact hz
  · intro u hu c hc
    have hxS:Y.Y u a∈S a:=Or.inr (Or.inl (mem_image_of_mem _ hu))
    exact (hRet _ hxS c hc).trans (hMY u hu c (hU0 hc))
  · intro u hu t ht c hc
    let w:=DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u t
    have hAt:actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) a u q t=w:=by
      unfold actualPeriodicRay
      rw [dif_pos ha.1]
    have hw:w∈S a:=Or.inr (Or.inr ⟨u,hu,t,ht,hAt⟩)
    exact (hRet w hw c hc).trans (hRay u hu t ht c (hU0 hc))
  · intro u hu t ht c hc
    let w:=DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u t
    have hT:0<t:=hR.trans_le ht
    have hG:greenPotential d a 0<t:=by rw [greenPotential_zero_of_mem hd ha.1];exact hT
    have hw:w∈S a:=Or.inl (by change R≤greenPotential d a w;rw [ray_green_any (globalChart d hd) hu hG];exact ht)
    exact (hRet w hw c hc).trans (hHigh u hu t ht c (hU0 hc))

end GeneralMultibrot.ActualMultiStarPulledMotion
