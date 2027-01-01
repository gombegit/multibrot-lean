/- Match the actual raw rank lists using the literal model ray
landing and the true return power. Injection is only at the
regular marked point, not of the whole dynamical return.
The circle-phase equality then gives the exact real rank and
its same index in the sorted d-channel list. -/
module
public import GeneralMultibrot.ActualB13RankPhaseOrderAlignment
public import GeneralMultibrot.ActualB13RankAnglePowerCore
public import GeneralMultibrot.ActualLandingPhasePeriod
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1700000

theorem actual_rank_phase_add (a b:ℝ):phaseAngle (a+b)=phaseAngle a*phaseAngle b:=by
  unfold phaseAngle
  rw[←exp_add]
  congr 1
  push_cast
  ring

theorem actual_rank_rotation_fixed_iterate {d:ℕ}(hd:2≤d){ω:ℂ}(hω:ω^(d-1)=1)
    (n:ℕ):ω^(d^n)=ω:=by
  have hd':ω^d=ω:=by
    rw[show d=d-1+1 by omega,pow_succ,hω,one_mul]
  induction n with
  | zero=>simp
  | succ n ih=>rw[pow_succ,pow_mul,ih,hd']

theorem actual_paired_landed_rank_order {d n m:ℕ}(hd:2≤d){b:ℂ}(hb:b∈multibrotSet d)
    {A B α:ℝ}(hAB:B<A+1)(hω:(phaseAngle α)^(d-1)=1)
    (U V:Fin m→ℝ)(k l:Fin m→ℤ)
    (hU:StrictMono U)(hV:StrictMono V)
    (hUB:∀i,U i∈Icc A B)(hVB:∀i,V i∈Icc (A+α) (B+α))
    (hPowU:∀i,(d:ℝ)^n*U i=A+k i)
    (hPowV:∀i,(d:ℝ)^n*V i=A+α+l i)
    (z:Fin m→ℂ)
    (hReg:∀j,cycleMultiplier d b (z j) n≠0)
    (hLand:∀j,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (V j))) (𝓝[>]0) (𝓝 (z j)))
    (hRight:∀i,∃j,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b
      (phaseAngle (U i+α))) (𝓝[>]0) (𝓝 (z j))):
    (∀i,U i+α=V i)∧
      ∀i j,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (U i+α)))
        (𝓝[>]0) (𝓝 (z j))→i=j:=by
  have hU_pow(i:Fin m):(phaseAngle (U i+α))^(d^n)=phaseAngle (A+α):=by
    rw[actual_rank_phase_add,mul_pow,actual_rank_real_deck_power (hPowU i),
      actual_rank_rotation_fixed_iterate hd hω n,←actual_rank_phase_add]
  have hPhase(i j:Fin m)
      (h:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (U i+α)))
        (𝓝[>]0) (𝓝 (z j))):phaseAngle (U i+α)=phaseAngle (V j):=
    landing_power_injective hd (globalChart d hd) hb (hReg j) (norm_phaseAngle _) (norm_phaseAngle _)
      h (hLand j) ((hU_pow i).trans (actual_rank_real_deck_power (hPowV j)).symm)
  have hEq:=actual_rank_phase_order_alignment hAB U V hU hV hUB hVB
    (fun i=>by obtain ⟨j,hj⟩:=hRight i;exact ⟨j,hPhase i j hj⟩)
  refine ⟨hEq,?_⟩
  intro i j h
  apply hV.injective
  rw[←hEq i]
  exact actual_rank_real_phase_unique (show B+α<A+α+1 by linarith)
    ⟨by linarith[(hUB i).1],by linarith[(hUB i).2]⟩ (hVB j) (hPhase i j h)

end GeneralMultibrot.ActualNormalizedFilledEnd
