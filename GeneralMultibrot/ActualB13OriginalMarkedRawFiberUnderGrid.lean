/- The true original finite QC graph comparison carries an
actual raw selected component and its entire finite boundary
rank fiber, at the SAME selected return-time sample
criticalOrbit (t+1). The component is derived from literal
rawSource identity; its closure and actual boundary fiber
then transfer. No filled-Julia transport is used. -/
module
public import GeneralMultibrot.ActualB13OriginalPairedRawFiber
public import GeneralMultibrot.ActualB13OriginalSelectedGridCmp
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCompleteRawStrip
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualCommonMarkedSectorTransfer GeneralMultibrot.ActualRayReturnOrder
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2000000

theorem actual_original_marked_raw_fiber_under_grid {d n t:ℕ}(hd:2≤d)
    {a b x y:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {A B H:ℝ}(hAB:A<B)(hB1:B<A+1)(hH:0<H)
    (hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a x)
    (hA':A∈landingAngles d hd b y)(hB':B∈landingAngles d hd b y)
    {K W K' W':Set ℂ}
    (M:MarkedStrip hd a (n-t) x A B H K W)
    (M':MarkedStrip hd b (n-t) y A B H K' W')
    (hW:W=rawSource hd a x A B H n t)(hW':W'=rawSource hd b y A B H n t)
    (F:ℂ≃ₜℂ)
    (hRay:∀u∈pulledPhases d (n-t) (range (pairPhases A B)),∀s:ℝ,0<s→
      F (rayPt (fun p=>globalChi d hd p.1 p.2) a u s)=
        rayPt (fun p=>globalChi d hd p.1 p.2) b u s)
    {R:ℝ}(hR:0<R)(hRH:R≤H/(d:ℝ)^(n-t))
    (hHigh:∀u:ℂ,‖u‖=1→∀s≥R,F (rayPt (fun p=>globalChi d hd p.1 p.2) a u s)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b u s)
    (hSample:F (criticalOrbit d a (t+1))=criticalOrbit d b (t+1)):
    F '' W=W'∧F '' closure W=closure W'∧F '' range M.x=range M'.x:=by
  let i₀:Fin d:=⟨0,by omega⟩
  have hLeft:W.Nonempty:=by
    have hC:M.x i₀∈closure W:=(M.boundary_fiber ▸ mem_range_self i₀).1
    by_contra h
    rw[not_nonempty_iff_eq_empty] at h
    have he := (congrArg closure h).trans closure_empty
    exact (Set.ext_iff.mp he _).mp hC
  have hRight:W'.Nonempty:=by
    have hC:M'.x i₀∈closure W':=(M'.boundary_fiber ▸ mem_range_self i₀).1
    by_contra h
    rw[not_nonempty_iff_eq_empty] at h
    have he := (congrArg closure h).trans closure_empty
    exact (Set.ext_iff.mp he _).mp hC
  have hWImg:=actual_original_paired_raw_source_image hd ha hb hAB hB1 hH hA hB hA' hB'
    (hW ▸ hLeft) (hW' ▸ hRight) F hRay hR hRH hHigh hSample
  rw[←hW,←hW'] at hWImg
  exact ⟨hWImg.1,hWImg.2,actual_original_raw_rank_fiber_image hd ha hb hA hB hA' hB' M M' F hWImg.2 hRay⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
