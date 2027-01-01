/- The real canonical mark obtained from the common continuous
hybrid logarithm has precisely the actual circular phase in a
genuine complete marked-ray dictionary. A distinct co-landing
model ray cannot be substituted. -/
module
public import GeneralMultibrot.ActualB13HybridCommonExteriorLog
public import GeneralMultibrot.ActualDynamicalRayOrder
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1300000

theorem actual_real_log_phase_from_true_transfer {d:ℕ}(hd:2≤d){c a:ℂ}
    {L J:ℂ→ℂ}
    (hExp:∀z∈exteriorLogHalf,exp (L z)=globalPhi d hd a (J (globalChi d hd c (exp z))))
    {A B:ℝ}{v:ℂ}
    (hB:Tendsto (fun t:ℝ=>L ((t:ℂ)+(2*Real.pi*A:ℝ)*I)) (𝓝[>]0) (𝓝 ((2*Real.pi*B:ℝ)*I)))
    (hV:Tendsto (fun t:ℝ=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle A) t)))
      (𝓝[>]0) (𝓝 v)):
    phaseAngle B=v:=by
  have H:=continuous_exp.continuousAt.tendsto.comp hB
  change Tendsto (fun t:ℝ=>exp (L ((t:ℂ)+(2*Real.pi*A:ℝ)*I))) (𝓝[>]0) (𝓝 (phaseAngle B)) at H
  have H':Tendsto (fun t:ℝ=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle A) t)))
      (𝓝[>]0) (𝓝 (phaseAngle B)):=by
    refine H.congr' ?_
    filter_upwards[self_mem_nhdsWithin] with t ht
    have hz:((t:ℂ)+(2*Real.pi*A:ℝ)*I)∈exteriorLogHalf:=by
      change 0<((t:ℂ)+(2*Real.pi*A:ℝ)*I).re
      simpa[add_re,mul_re] using (show 0<t from ht)
    rw[hExp _ hz,exp_add,←ofReal_exp]
    rfl
  exact tendsto_nhds_unique H' hV

end GeneralMultibrot.ActualNormalizedFilledEnd
