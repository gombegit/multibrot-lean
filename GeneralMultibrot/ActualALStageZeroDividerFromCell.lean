/- Recover a divider in the actual central little-filled petal
from the fixed, already chosen CellSystem. Its value-phase
anchor need not literally be a central-petal point. The
complementary orbit shift supplies the true central preimage,
preserving every periodic star mark and the exact angle period.
No equality of independently chosen characteristic names.
Recovered source pending fresh checking. -/
module
public import GeneralMultibrot.ActualALH1FromIntrinsicFamily
public import GeneralMultibrot.ActualParentCharacteristicGapTransfer
public import GeneralMultibrot.ActualShortestPortraitSector

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualRelativeChildAllPhasesNoncut
open GeneralMultibrot.ActualParentCharacteristicGapTransfer GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
noncomputable section
open GeneralMultibrot.ActualCharacteristicGapWidth (phaseAngle_ne_of_strict_turn)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2200000

theorem actual_AL_periodic_orbit_range_shift {α:Type*}{f:α→α}{z:α}{p:ℕ}
    (hp:0<p)(hP:IsPeriodicPt f p z)(n:ℕ):
    range (fun i:Fin p=>f^[i.val] (f^[n] z))=range (fun i:Fin p=>f^[i.val] z):=by
  have hSub(z:α)(hP:IsPeriodicPt f p z)(m:ℕ):
      range (fun i:Fin p=>f^[i.val] (f^[m] z))⊆range (fun i:Fin p=>f^[i.val] z):=by
    rintro _ ⟨i,rfl⟩
    refine ⟨⟨(i.val+m)%p,Nat.mod_lt _ hp⟩,?_⟩
    change f^[(i.val+m)%p] z = f^[i.val] (f^[m] z)
    rw [←Function.iterate_add_apply]
    exact hP.iterate_mod_apply _
  apply subset_antisymm (hSub z hP n)
  let w:=f^[n] z
  have hPw:IsPeriodicPt f p w:=by
    change f^[p] (f^[n] z) = f^[n] z
    rw [←Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply]
    exact congrArg (f^[n]) hP
  have hBack:f^[p-n%p] w=z:=by
    change f^[p-n%p] (f^[n] z)=z
    rw [←hP.iterate_mod_apply n,←Function.iterate_add_apply,Nat.sub_add_cancel (Nat.mod_lt _ hp).le]
    exact hP
  simpa only [hBack] using hSub w hPw (p-n%p)

theorem actual_AL_zero_divider_from_cell {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}{X:Set ℂ}
    (Lold:LittleReturn d c p)(L:LittleReturn d c (p*q))
    (S:CellSystem hd c H Lold X)
    (N:CellSystem hd c H L (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y))):
    ∃b:ℂ,b∈littleFill L∧ExactPeriodicPoint d c b p∧
      range (fun i:Fin p=>(criticalIter d c)^[i.val] b)=range (fun i:Fin p=>(criticalIter d c)^[i.val] y)∧
      ∃A B:ℝ,A∈landingAngles d hd c b∧B∈landingAngles d hd c b∧phaseAngle A≠phaseAngle B∧
        (phaseAngle A)^(d^(p*q))=phaseAngle A∧
        (∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p*q≤k):=by
  let f:=criticalIter d c
  have hp:0<p:=hy.1
  have hpq:0<p*q:=Nat.mul_pos hp (by omega)
  obtain ⟨hP,hNY⟩:=actual_next_state_anchor hd hq hy Lold L S N
  have hpLt:p<p*q:=by
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (show 1<q by omega) hp
  have hNYMem:N.y∈X∪range (fun i:Fin p=>f^[i.val] y):=by
    let t:Fin (p*q):=⟨0,hpq⟩
    have he:N.y∈(X∪range (fun i:Fin p=>f^[i.val] y))∩(f^[t.val+1] '' littleFill L):=by
      rw [N.contact t];exact rfl
    exact he.1
  have hNo:N.y∉X:=fun h=>not_le_of_gt hpLt (N.phaseMinimal p hp ((S.oldFullReturn _ h).2 N.A N.gap.1))
  obtain ⟨j,hj⟩:=hNYMem.resolve_left hNo
  let n:=p*q-1
  let b:=f^[n] N.y
  have hb:b∈littleFill L:=by
    obtain ⟨z,hz,hzF⟩:=hNY
    change f^[n] N.y∈littleFill L
    rw [←hzF,←Function.iterate_succ_apply,show n.succ=p*q by dsimp[n];omega]
    exact littleFill_return_invariant L hz
  have hbP:ExactPeriodicPoint d c b p:=exact_periodic_shift hP n
  have hOldOrbit:range (fun i:Fin p=>f^[i.val] N.y)=range (fun i:Fin p=>f^[i.val] y):=by
    rw [←hj]
    exact actual_AL_periodic_orbit_range_shift hp hy.periodic.2 j.val
  have hBOrbit:range (fun i:Fin p=>f^[i.val] b)=range (fun i:Fin p=>f^[i.val] y):=
    (actual_AL_periodic_orbit_range_shift hp hP.periodic.2 n).trans hOldOrbit
  let A:ℝ:=(d:ℝ)^n*N.A
  let B:ℝ:=(d:ℝ)^n*N.B
  have hA:A∈landingAngles d hd c b:=phase_lands_iterate hd hc.1 N.gap.1 n
  have hB:B∈landingAngles d hd c b:=phase_lands_iterate hd hc.1 N.gap.2.1 n
  have hMu:cycleMultiplier d c N.y p≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans (hc.2.1 _ _ hP.periodic)).ne')
  have hNe:phaseAngle A≠phaseAngle B:=by
    intro he
    have e:phaseAngle N.A^(d^n)=phaseAngle N.B^(d^n):=by
      simpa only [A,B,show (d:ℝ)^n=(↑(d^n:ℕ):ℝ) by push_cast;rfl,phaseAngle_pow] using he
    exact phaseAngle_ne_of_strict_turn N.gap.2.2.1 N.gapWidth
      (landing_power_injective hd (globalChart d hd) hc.1
        (periodic_orbit_nonzero_multiplier hd hP.periodic hMu n) (norm_phaseAngle _) (norm_phaseAngle _)
        N.gap.1 N.gap.2.1 e)
  obtain ⟨hFix,hMin⟩:=actual_exact_shifted_phase_period (d:=d) (N:=p*q) (k:=n) (by dsimp[n];omega)
    N.phaseFixed N.phaseMinimal
  have hPhase:phaseAngle A=(phaseAngle N.A)^(d^n):=by
    simp only [A,show (d:ℝ)^n=(↑(d^n:ℕ):ℝ) by push_cast;rfl,phaseAngle_pow]
  rw [←hPhase] at hFix hMin
  exact ⟨b,hb,hbP,hBOrbit,A,B,hA,hB,hNe,hFix,hMin⟩

end GeneralMultibrot.ActualALMeasuredSelection
