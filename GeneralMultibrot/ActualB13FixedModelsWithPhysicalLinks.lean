/-  Both bounded model towers of the SAME physical satellite
tail and SAME fixed normalized hybrid charts. Actual child
returns are transported only after shrinking into a finite
orbit neighborhood in the genuine chart conjugacy domain V0.
No conjugacy on the entire old domain is assumed. -/
module
public import GeneralMultibrot.ActualB13ZeroAnchorAtPairedPhysicalStage
public import GeneralMultibrot.ActualB13ModelStageRetainsPhysicalLink
public import GeneralMultibrot.ActualGRLocalReturnShrink
public import GeneralMultibrot.ActualB13TrackedPhysicalTailOriginFamily
public import GeneralMultibrot.ActualALFixedGlobalModelTower
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualGRModelStageRealization
open GeneralMultibrot.ActualGRArbitraryBaseTower
open GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 8500000

theorem actual_fixed_models_with_physical_links_from_one_paired_physical_tail_shrunk {d N bound:ℕ}(hd:2≤d)(hN:0<N)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (T:PhysicalTower d hd E a b N)(hBound:∀j,T.q j≤bound)
    {A:TrackedReturn d hd a N}{B:TrackedReturn d hd b N}
    (Ca:ModelChart A)(Cb:ModelChart B)(Ja Jb:ℂ≃ₜℂ)(hJa:∀z,Ja z=Ca.J z)(hJb:∀z,Jb z=Cb.J z)
    (Ra:∀j,TrackedReturn d hd a (towerPeriod N T.q j))(Rb:∀j,TrackedReturn d hd b (towerPeriod N T.q j))
    (hA0:littleFill (Ra 0).L=littleFill A.L)(hB0:littleFill (Rb 0).L=littleFill B.L)
    (hNestA:∀j,littleFill (Ra (j+1)).L⊆littleFill (Ra j).L)
    (hNestB:∀j,littleFill (Rb (j+1)).L⊆littleFill (Rb j).L)
    (hRa:∀j,stageZeroSurvivor (T.stage j).S a=littleFill (Ra (j+1)).L)
    (hRb:∀j,stageZeroSurvivor (T.stage j).S b=littleFill (Rb (j+1)).L):
    ∃Ua:BoundedTower hd E Ca.a bound,∃Ub:BoundedTower hd E Cb.a bound,
      Ua.period=towerPeriod 1 T.q∧Ub.period=towerPeriod 1 T.q∧
      Ua.relative=T.q∧Ub.relative=T.q∧
      (∀j,Ua.zero j=Ca.J ''stageZeroSurvivor (T.stage j).S a)∧
      (∀j,Ub.zero j=Cb.J ''stageZeroSurvivor (T.stage j).S b)∧
      ∃Ta:PhysicalTower d hd E Ca.a Ca.a 1,∃Tb:PhysicalTower d hd E Cb.a Cb.a 1,
        Ta.q=Ua.relative∧Tb.q=Ub.relative∧
        (∀j,HEq (Ta.stage j).S (Ua.S j))∧∀j,HEq (Tb.stage j).S (Ub.S j):=by
  classical
  let m:=towerPeriod 1 T.q
  have hPos(j:ℕ):0<m j:=by
    induction j with
    | zero=>exact Nat.one_pos
    | succ j ih=>exact Nat.mul_pos ih (by have:2≤T.q j:=(T.stage j).S.q_ge;omega)
  have hSubA(j:ℕ):littleFill (Ra j).L⊆littleFill A.L:=by
    induction j with
    | zero=>rw[hA0]
    | succ j ih=>exact (hNestA j).trans ih
  have hSubB(j:ℕ):littleFill (Rb j).L⊆littleFill B.L:=by
    induction j with
    | zero=>rw[hB0]
    | succ j ih=>exact (hNestB j).trans ih
  have hCA:∀z∈Ca.V0,Ja ((criticalIter d a)^[N] z)=criticalIter d Ca.a (Ja z):=by
    intro z hz;simpa only[hJa] using Ca.Conj z hz
  have hCB:∀z∈Cb.V0,Jb ((criticalIter d b)^[N] z)=criticalIter d Cb.a (Jb z):=by
    intro z hz;simpa only[hJb] using Cb.Conj z hz
  -- Shrink the SAME original base return once inside each
  -- genuine chart conjugacy neighborhood. The compact little fill,
  -- period, tracked original family and normalized model all stay fixed.
  let PA:MarkedReturnData d N a:=⟨A.L,A.hU,A.hVc,A.hVb,A.hVf,A.hSkip,A.h0⟩
  let PB:MarkedReturnData d N b:=⟨B.L,B.hU,B.hVc,B.hVb,B.hVf,B.hSkip,B.h0⟩
  obtain ⟨PA',hPAFill,_,hPAclose⟩:=actual_little_return_shrink_into_open hd hN PA Ca.Vo Ca.KV
  obtain ⟨PB',hPBFill,_,hPBclose⟩:=actual_little_return_shrink_into_open hd hN PB Cb.Vo Cb.KV
  have hPAU:PA'.L.U⊆Ca.V0:=(subset_closure.trans PA'.L.closureIn).trans (subset_closure.trans hPAclose)
  have hPBU:PB'.L.U⊆Cb.V0:=(subset_closure.trans PB'.L.closureIn).trans (subset_closure.trans hPBclose)
  have hPAC:∀z∈PA'.L.U,Ja ((criticalIter d a)^[N] z)=criticalIter d Ca.a (Ja z):=
    fun z hz=>hCA z (hPAU hz)
  have hPBC:∀z∈PB'.L.U,Jb ((criticalIter d b)^[N] z)=criticalIter d Cb.a (Jb z):=
    fun z hz=>hCB z (hPBU hz)
  have hPAImg:Ja ''littleFill PA'.L=filledJuliaSet d Ca.a:=by
    rw[hPAFill];simpa only[hJa] using Ca.Img
  have hPBImg:Jb ''littleFill PB'.L=filledJuliaSet d Cb.a:=by
    rw[hPBFill];simpa only[hJb] using Cb.Img
  have hEachA(j:ℕ):∃Sa:PhysicalStage d hd E Ca.a Ca.a (m j) (T.q j),
      stageZeroSurvivor Sa.S Ca.a=Ca.J ''stageZeroSurvivor (T.stage j).S a:=by
    let q:=T.q j
    have eOld:towerPeriod N T.q j=N*m j:=(towerPeriod_factor N T.q j).symm
    have eNew:towerPeriod N T.q (j+1)=(N*m j)*q:=by rw[towerPeriod,eOld]
    let O:TrackedReturn d hd a (N*m j):=eOld ▸ Ra j
    let Ch:TrackedReturn d hd a ((N*m j)*q):=eNew ▸ Ra (j+1)
    let W:Stage hd E a (N*m j) q:=actual_origin_stage_cast eOld rfl (T.stage j).S
    have hO:littleFill O.L=littleFill (Ra j).L:=actual_tracked_return_little_fill_period_cast _ _
    have hCh:littleFill Ch.L=littleFill (Ra (j+1)).L:=actual_tracked_return_little_fill_period_cast _ _
    have hW:stageZeroSurvivor W a=littleFill Ch.L:=by
      dsimp only [W]; rw[actual_origin_stage_cast_fill,hCh,hRa]
    obtain ⟨x,hx,hxP,A₀,B₀,hA₀,hB₀,hNe,hPer,hMin⟩:=
      actual_zero_anchor_at_paired_physical_stage hd E hE ha W W.aInCopy Ch hW
    obtain ⟨_,Sa,hSa⟩:=actual_transport_deeper_physical_model_stage hd hN (hPos j) (T.stage j).S.q_ge E hE ha
      PA' (markedReturnOfTracked O) (markedReturnOfTracked Ch)
      (by dsimp only [markedReturnOfTracked]; rw[hO,hPAFill];exact hSubA j) (by dsimp only [markedReturnOfTracked]; rw[hCh,hO];exact hNestA j)
      hx hxP hA₀ hB₀ hNe hPer hMin Ca.ha.1 Ja (by rw[hJa,Ca.J0]) hPAC hPAImg
    exact ⟨Sa,by rw[hSa];dsimp only [markedReturnOfTracked];rw[hCh,←hRa];simp only[hJa]⟩
  have hEachB(j:ℕ):∃Sb:PhysicalStage d hd E Cb.a Cb.a (m j) (T.q j),
      stageZeroSurvivor Sb.S Cb.a=Cb.J ''stageZeroSurvivor (T.stage j).S b:=by
    let q:=T.q j
    have eOld:towerPeriod N T.q j=N*m j:=(towerPeriod_factor N T.q j).symm
    have eNew:towerPeriod N T.q (j+1)=(N*m j)*q:=by rw[towerPeriod,eOld]
    let O:TrackedReturn d hd b (N*m j):=eOld ▸ Rb j
    let Ch:TrackedReturn d hd b ((N*m j)*q):=eNew ▸ Rb (j+1)
    let W:Stage hd E a (N*m j) q:=actual_origin_stage_cast eOld rfl (T.stage j).S
    have hO:littleFill O.L=littleFill (Rb j).L:=actual_tracked_return_little_fill_period_cast _ _
    have hCh:littleFill Ch.L=littleFill (Rb (j+1)).L:=actual_tracked_return_little_fill_period_cast _ _
    have hW:stageZeroSurvivor W b=littleFill Ch.L:=by
      dsimp only [W]; rw[actual_origin_stage_cast_fill,hCh,hRb]
    have hCopy:b∈W.copy:=by
      change b∈(actual_origin_stage_cast eOld rfl (T.stage j).S).copy
      rw[actual_origin_stage_cast_copy]
      exact (T.stage j).bCopy
    obtain ⟨x,hx,hxP,A₀,B₀,hA₀,hB₀,hNe,hPer,hMin⟩:=
      actual_zero_anchor_at_paired_physical_stage hd E hE hb W hCopy Ch hW
    obtain ⟨_,Sb,hSb⟩:=actual_transport_deeper_physical_model_stage hd hN (hPos j) (T.stage j).S.q_ge E hE hb
      PB' (markedReturnOfTracked O) (markedReturnOfTracked Ch)
      (by dsimp only [markedReturnOfTracked]; rw[hO,hPBFill];exact hSubB j) (by dsimp only [markedReturnOfTracked]; rw[hCh,hO];exact hNestB j)
      hx hxP hA₀ hB₀ hNe hPer hMin Cb.ha.1 Jb (by rw[hJb,Cb.J0]) hPBC hPBImg
    exact ⟨Sb,by rw[hSb];dsimp only [markedReturnOfTracked];rw[hCh,←hRb];simp only[hJb]⟩
  choose Sa hSa using hEachA
  choose Sb hSb using hEachB
  let Ua:BoundedTower hd E Ca.a bound:=⟨m,T.q,rfl,fun _=>rfl,fun j=>⟨(T.stage j).S.q_ge,hBound j⟩,fun j=>(Sa j).S⟩
  let Ub:BoundedTower hd E Cb.a bound:=⟨m,T.q,rfl,fun _=>rfl,fun j=>⟨(T.stage j).S.q_ge,hBound j⟩,fun j=>(Sb j).S⟩
  let Ta:PhysicalTower d hd E Ca.a Ca.a 1:=⟨T.q,Sa⟩
  let Tb:PhysicalTower d hd E Cb.a Cb.a 1:=⟨T.q,Sb⟩
  exact ⟨Ua,Ub,rfl,rfl,rfl,rfl,hSa,hSb,Ta,Tb,rfl,rfl,fun _=>HEq.rfl,fun _=>HEq.rfl⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
