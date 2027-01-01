/- The actual phase alignment of the shared rotated model
chart pair extends to EVERY genuinely marked physical rank ray,
not merely the original base-grid rays. This consumes the
same selected global logarithms and their true landed limits. -/
module
public import GeneralMultibrot.ActualB13GeneralSharedModelRayRotation
public import GeneralMultibrot.ActualB13RealLogPhaseIdentification
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000

theorem actual_real_log_gives_true_transfer {d:ℕ}(hd:2≤d){c a:ℂ}{L J:ℂ→ℂ}
    (hExp:∀z∈exteriorLogHalf,exp (L z)=globalPhi d hd a (J (globalChi d hd c (exp z))))
    {A B:ℝ}
    (hB:Tendsto (fun t:ℝ=>L ((t:ℂ)+(2*Real.pi*A:ℝ)*I)) (𝓝[>]0) (𝓝 ((2*Real.pi*B:ℝ)*I))):
    Tendsto (fun t:ℝ=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle A) t)))
      (𝓝[>]0) (𝓝 (phaseAngle B)):=by
  have H:=continuous_exp.continuousAt.tendsto.comp hB
  refine H.congr' ?_
  filter_upwards[self_mem_nhdsWithin] with t ht
  have hz:((t:ℂ)+(2*Real.pi*A:ℝ)*I)∈exteriorLogHalf:=by
    change 0<((t:ℂ)+(2*Real.pi*A:ℝ)*I).re
    simpa[add_re,mul_re] using (show 0<t from ht)
  change exp (L ((t:ℂ)+(2*Real.pi*A:ℝ)*I))= _
  rw[hExp _ hz,exp_add,←ofReal_exp]
  rfl

theorem actual_aligned_all_physical_rank_log_phases {d n:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b n}(D:SharedRelativeCharts S)(P:PhaseFamily D)
    (hAligned:∀m w,w∈physicalFullPulledPhases S.base.left m D.x→P.Ha m w=P.Hb m w)
    (hJ:IsHomeomorph D.Ca.J)(hG:IsHomeomorph D.Cb.J)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInf:Tendsto (fun z:ℂ=>D.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hInG:Tendsto (fun z:ℂ=>D.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    {La Lb:ℂ→ℂ}
    (hExpA:∀z∈exteriorLogHalf,exp (La z)=globalPhi d hd D.Ca.a (D.Ca.J (globalChi d hd a (exp z))))
    (hExpB:∀z∈exteriorLogHalf,exp (Lb z)=globalPhi d hd D.Cb.a (D.Cb.J (globalChi d hd b (exp z))))
    {ι:Type*}(x y:ι→ℂ)(A Ba Bb:ι→ℝ)
    (hx:∀i,x i∈littleFill S.base.left.L)(hy:∀i,y i∈littleFill S.base.right.L)
    (hA:∀i,A i∈landingAngles d hd a (x i))(hB:∀i,A i∈landingAngles d hd b (y i))
    (hBa:∀i,Ba i∈landingAngles d hd D.Ca.a (D.Ca.J (x i)))
    (hBb:∀i,Bb i∈landingAngles d hd D.Cb.a (D.Cb.J (y i)))
    (hLima:∀i,Tendsto (fun t:ℝ=>La ((t:ℂ)+(2*Real.pi*A i:ℝ)*I))
      (𝓝[>]0) (𝓝 ((2*Real.pi*Ba i:ℝ)*I)))
    (hLimb:∀i,Tendsto (fun t:ℝ=>Lb ((t:ℂ)+(2*Real.pi*A i:ℝ)*I))
      (𝓝[>]0) (𝓝 ((2*Real.pi*Bb i:ℝ)*I))):
    ∀i,phaseAngle (Ba i)=phaseAngle (Bb i):=by
  intro i
  have h:=actual_any_common_physical_ray_model_rotation hd ha hb D P hJ hG hα hβ hInf hInG
    (ω:=1) (fun m w hw=>by simpa using (hAligned m w hw).symm)
    (hx i) (hy i) (norm_phaseAngle (A i)) (norm_phaseAngle (Ba i)) (norm_phaseAngle (Bb i))
    (hA i) (hB i) (actual_real_log_gives_true_transfer hd hExpA (hLima i))
    (actual_real_log_gives_true_transfer hd hExpB (hLimb i)) (hBa i) (hBb i)
  simpa using h.symm

end GeneralMultibrot.ActualNormalizedFilledEnd
