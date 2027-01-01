/- Genuine selected ORIGINAL raw bands for every relative value
residue of one literal paired physical Stage. The Stage's actual
characteristic pair is used on both sides, with the exact same
two tracked child fills. The matching raw sample is Nk, so the
one finite QC comparison of return-time marks really applies.
There is no independently reselected shortest pair or symbolic
two-branch assumption. -/
module
public import GeneralMultibrot.ActualB13FixedCharacteristicRawStrips
public import GeneralMultibrot.ActualB13PairedOriginalFullGridRegistry
public import GeneralMultibrot.ActualB13PairedRawStageExactFill
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3400000

theorem actual_original_stage_phase_image_in_base {d N n:ℕ}(hN:0<N)
    {c:ℂ}(K:LittleReturn d c N)(L:LittleReturn d c n)
    (hSub:littleFill L⊆littleFill K)(i:ℕ):
    (criticalIter d c)^[N*(i+1)] ''littleFill L⊆littleFill K:=by
  rintro z ⟨w,hw,rfl⟩
  rw[Function.iterate_mul]
  exact (show MapsTo ((criticalIter d c)^[N]) (littleFill K) (littleFill K) from
    fun _ hz=>littleFill_return_invariant K hz).iterate _ (hSub hw)

theorem actual_original_paired_stage_rank_bands {d N p q M:ℕ}(hd:2≤d)(hN:0<N)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b y:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (S:Stage hd E a (N*p) q)(hbCopy:b∈S.copy)
    (Ka:TrackedReturn d hd a N)(Kb:TrackedReturn d hd b N)
    (La:TrackedReturn d hd a ((N*p)*q))(Lb:TrackedReturn d hd b ((N*p)*q))
    (hSub:littleFill La.L⊆littleFill Ka.L)(hSub':littleFill Lb.L⊆littleFill Kb.L)
    (hYa:S.x∈criticalIter d a ''littleFill La.L)(hYb:y∈criticalIter d b ''littleFill Lb.L)
    (hRayB:S.A∈landingAngles d hd b y)
    {H:ℝ}(hH:0<H)(i:Fin (p*q))(hi:i.val+1≤M):
    ∃B:OriginalRawRankBand hd a Ka.L,∃C:OriginalRankBandMate Kb.L B M,
      B.n=p*q∧B.m=N*(p*q)-(N*(i.val+1)-1)∧
      B.y=S.x∧B.A=S.A∧B.B=S.B∧B.H=H∧C.y=y∧C.t=N*(i.val+1)-1∧C.k=i.val+1∧
      B.F=(criticalIter d a)^[N*(i.val+1)] ''littleFill La.L∧
      C.F=(criticalIter d b)^[N*(i.val+1)] ''littleFill Lb.L∧
      (∃j:Fin d,B.R.x j=(criticalIter d a)^[N*(i.val+1)-1] S.x)∧
      ∃j:Fin d,C.R.x j=(criticalIter d b)^[N*(i.val+1)-1] y:=by
  obtain ⟨z,hz,hzR,hzA,hzB,hzP,hChar,hEx,hAvoid⟩:=S.mark hE ha.1 S.aWake
  have he:z=S.x:=tendsto_nhds_unique hzA S.aLeft
  subst z
  have hbWake:b∈S.wake:=by
    rcases (S.copy_in_wake_or_root hbCopy).2 with h|h
    · exact h
    · exact False.elim ((actual_stage_root_excluded_repelling_infinite S hb) (mem_singleton_iff.1 h))
  obtain ⟨w,hw,hwR,hwA,hwB,hwP,hwChar,hwEx,hwAvoid⟩:=S.mark hE hb.1 hbWake
  have hwY:w=y:=tendsto_nhds_unique hwA hRayB
  subst w
  let n:ℕ:=(N*p)*q
  let t:ℕ:=N*(i.val+1)-1
  have hNpq:n=N*(p*q):=Nat.mul_assoc _ _ _
  have hTPos:0<N*(i.val+1):=Nat.mul_pos hN (by omega)
  have hT:t+1=N*(i.val+1):=by dsimp[t];omega
  have hTlt:t<n:=by
    have hle:N*(i.val+1)≤N*(p*q):=Nat.mul_le_mul_left _ (by have:=i.isLt;omega)
    dsimp[t];omega
  have hAfix:orbitPoint d a S.x n=S.x:=
    (show IsPeriodicPt (criticalIter d a) (N*p) S.x from S.xExact.periodic.2).mul_const q
  have hBfix:orbitPoint d b y n=y:=
    (show IsPeriodicPt (criticalIter d b) (N*p) y from hw.periodic.2).mul_const q
  obtain ⟨R,r,hr⟩:=actual_fixed_characteristic_raw_strips hd S.pos ha La hAfix hYa
    S.AB S.B1 S.aLeft S.aRight S.AP S.AM hChar hEx hAvoid H hH t hTlt
  obtain ⟨R',r',hr'⟩:=actual_fixed_characteristic_raw_strips hd S.pos hb Lb hBfix hYb
    S.AB S.B1 hwA hwB S.AP S.AM hwChar hwEx hwAvoid H hH t hTlt
  have hXa:range R.x⊆littleFill Ka.L:=by
    rw[R.filled_fiber]
    intro z hz
    exact actual_original_stage_phase_image_in_base hN Ka.L La.L hSub i.val (hT ▸ hz.1)
  have hXb:range R'.x⊆littleFill Kb.L:=by
    rw[R'.filled_fiber]
    intro z hz
    exact actual_original_stage_phase_image_in_base hN Kb.L Lb.L hSub' i.val (hT ▸ hz.1)
  have hNe:phaseAngle S.A≠phaseAngle S.B:=by
    intro h
    obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 h
    have hl:(-1:ℝ)<(k:ℝ):=by linarith[S.AB,S.B1]
    have hu:(k:ℝ)<0:=by linarith[S.AB]
    have hl':(-1:ℤ)<k:=by exact_mod_cast hl
    have hu':k<0:=by exact_mod_cast hu
    omega
  let B:OriginalRawRankBand hd a Ka.L:=
    ⟨p*q,by have:=S.pos;omega,n-t,by omega,N*p,S.x,S.xExact,S.A,S.B,H,S.aLeft,S.aRight,hNe,
      by simpa only[←Nat.mul_assoc] using S.AP,
      (criticalIter d a)^[t+1] ''littleFill La.L,rawSource hd a S.x S.A S.B H n t,R,hXa⟩
  let C:OriginalRankBandMate Kb.L B M:=
    ⟨y,hwA,hwB,S.AB,S.B1,hH,t,i.val+1,⟨by omega,hi⟩,hT,
      by change n-t=N*(p*q)-t;rw[hNpq],by change rawSource hd a S.x S.A S.B H n t=rawSource hd a S.x S.A S.B H (N*(p*q)) t;rw[hNpq],
      (criticalIter d b)^[t+1] ''littleFill Lb.L,rawSource hd b y S.A S.B H n t,R',
      by change rawSource hd b y S.A S.B H n t=rawSource hd b y S.A S.B H (N*(p*q)) t;rw[hNpq],hXb⟩
  refine ⟨B,C,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,⟨r,hr⟩,⟨r',hr'⟩⟩
  · change n-t=N*(p*q)-(N*(i.val+1)-1);rw[hNpq]
  · change (criticalIter d a)^[t+1] ''littleFill La.L=_;rw[hT]
  · change (criticalIter d b)^[t+1] ''littleFill Lb.L=_;rw[hT]

end GeneralMultibrot.ActualNormalizedFilledEnd
