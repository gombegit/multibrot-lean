/- Actual holomorphic motions of the entire pulled physical graphs
over each true parameter puzzle piece. The canonical phase cuts
exclude the critical value through that depth; exact root lifting
then transports all earlier graphs and the genuine dynamics. -/
module
public import GeneralMultibrot.ActualParameterBaseGraphFamily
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
open GeneralMultibrot.ActualParameterInitialGraph GeneralMultibrot.ActualParameterBaseGraphFamily
open GeneralMultibrot.ActualParameterPulledGraphAvoidance GeneralMultibrot.ActualParameterGraphLift
open GeneralMultibrot.ActualParameterGraphIterateLift GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.Slod
namespace GeneralMultibrot.ActualParameterPulledMotion
set_option maxHeartbeats 2000000

theorem actual_parameter_pulled_motion {d q:ℕ}(hd:2≤d)(hq:0<q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a x:ℂ}(ha:a∈RepellingInfinite d)(hx:ExactPeriodicPoint d a x 1)
    (hQ:actualLandedPhases d hd a x⊆eventualPhaseSet d 0 q)
    {u₀:ℂ}(hu₀:u₀∈actualLandedPhases d hd a x){R:ℝ}(hR:0<R):
    let A:=actualLandedPhases d hd a x
    let U:=fun n:ℕ=>parameterPiece E A (R/(d:ℝ)) a n
    ∃Y:ℂ→ℂ,AnalyticOnNhd ℂ Y (U 0)∧Y a=x∧
      (∀c∈U 0,ExactPeriodicPoint d c (Y c) 1)∧
      (∀u∈A,∀c∈U 0,Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q)
        (𝓝[>]0) (𝓝 (Y c)))∧
      ∀n:ℕ,∃D:DiskCoordinates (U n) a,∃M:Motion,
        (∀j≤n+1,∀c∈U n,
          M.H (D.ψ c) '' pulledGraph hd A q R Y a j=pulledGraph hd A q R Y c j)∧
        (∀z∈pulledGraph hd A q R Y a (n+1),∀c∈U n,
          criticalIter d c (M.H (D.ψ c) z)=M.H (D.ψ c) (criticalIter d a z))∧
        (∀c∈U n,M.H (D.ψ c) x=Y c)∧
        (∀u∈A,∀t:ℝ,0<t→∀c∈U n,
          M.H (D.ψ c) (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
            actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q t)∧
        ∀u:ℂ,‖u‖=1→∀t:ℝ,R≤t→∀c∈U n,
          M.H (D.ψ c) (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
            DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c u t:=by
  intro A U
  obtain ⟨Y,hY,hY0,hYp,hLand,F,hFwd,hComm,hMY,hRay,hHigh⟩:=
    actual_parameter_base_graph_family hd hq E hE ha hx hQ hu₀ hR
  let S:=initialGraph hd A q R Y
  have hF:MapsTo (fun z:ℂ=>z^d) A A:=actual_fixed_portrait_forward hd ha.1 hx.periodic.2
  have hR':0<R/(d:ℝ):=by positivity
  have hMono:Antitone U:=actual_parameterPiece_antitone hd E hF hR' a
  have hIt(c:ℂ)(j:ℕ):iteratedMarks d S j c=pulledGraph hd A q R Y c j:=
    iteratedMarks_eq_preimage d S c j
  refine ⟨Y,hY,hY0,hYp,hLand,?_⟩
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
    exact actual_parameter_pulled_graph_avoidance hd hq E hE hQ ⟨u₀,hu₀⟩ hF hR hYp hLand (by omega) hc
  obtain ⟨M,hDepth,hRet,hDin⟩:=actual_iterated_moving_marks_plane_motion hd hUo hUs haU D G
    (fun c hc=>hFwd c (hU0 hc)) (fun z hz c hc=>hComm z hz c (hU0 hc)) (n+1) hAvoid
  have hxS:x∈S a:=Or.inr (Or.inl hY0.symm)
  refine ⟨D,M,?_,?_,?_,?_,?_⟩
  · intro j hj c hc
    simpa only [hIt] using hDepth j hj c hc
  · intro z hz c hc
    apply hDin z _ c hc
    rw [hIt]
    exact hz
  · intro c hc
    exact (hRet x hxS c hc).trans (hMY c (hU0 hc))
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

end GeneralMultibrot.ActualParameterPulledMotion
