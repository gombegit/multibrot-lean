/- The actual original boundary hypothesis supplies the empty interior
of the terminal model filled Julia set. No restriction requiring the
straightened model parameter itself to lie on the parameter boundary. -/
module
public import GeneralMultibrot.ActualAKLSRecurrentEndpointBundle
public import GeneralMultibrot.ActualAKLSModelEmptyInterior
public import GeneralMultibrot.ActualAKLSNoPeriodicFatou
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualPrimitivePrincipalCensus GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualAKLSRecurrentModelOriginalLabels GeneralMultibrot.ActualAKLSModelEmptyInterior
open GeneralMultibrot.ActualAKLSNoPeriodicFatou
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.ActualAKLSRecurrentBoundaryModelTransfer
set_option maxHeartbeats 1700000

theorem actual_recurrent_boundary_model_QC {d n:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (haB:a∈frontier (multibrotSet d))
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)
    {bA bB:NoWanderingDomains.BeltramiCoeff}
    (hA:NoWanderingDomains.IsQCAnalytic C.Ca.J bA)(hB:NoWanderingDomains.IsQCAnalytic C.Cb.J bB)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hαInf:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hβInf:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    (W:ℕ→PrincipalState C 1 1)(hNext:∀i,PrincipalNext (W i) (W (i+1)))
    (hGrowth:∀i,(W 0).1+2*i≤(W i).1):
    ∃P:PhaseFamily C,∃ζ:ℂ,‖ζ‖=1∧ζ^(d-1)=1∧
      (∀m w,w∈physicalFullPulledPhases S.base.left m C.x→P.Hb m w=ζ*P.Ha m w)∧
      ∃M:ℂ→ℂ,∃bM:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic M bM∧M 0=0∧
        (∀z:ℂ,M (criticalIter d C.Ca.a z)=criticalIter d C.Cb.a (M z))∧
        ∀u:ℂ,‖u‖=1→∀t:ℝ,0<t→
          M (rayPt (fun p=>globalChi d hd p.1 p.2) C.Ca.a u t)=
            rayPt (fun p=>globalChi d hd p.1 p.2) C.Cb.a (ζ*u) t:=by
  have hEmptyA:=actual_repellingInfinite_boundary_no_interior hd ha haB
  have hEmpty:=actual_model_empty_interior_from_parent S.base.hn C.Ca hEmptyA
  exact actual_recurrent_model_QC_with_original_labels hd ha hb hCut C hA hB hα hβ hαInf hβInf W hNext hGrowth hEmpty

end GeneralMultibrot.ActualAKLSRecurrentBoundaryModelTransfer
