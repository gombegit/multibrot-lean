/- Exact model tower for the SAME chosen global normalized hybrid chart of AL3.0, rather than separately choosing an independent controlled model. -/
module
public import GeneralMultibrot.ActualGRArbitraryBaseTower
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualGRModelStageRealization
open GeneralMultibrot.ActualGRStageZeroAnchors GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualGRLocalControlledReturn
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualHybridRepellingInfiniteTransfer
open GeneralMultibrot.ActualGRArbitraryBaseTower
namespace GeneralMultibrot.ActualALFixedGlobalModelTower
set_option maxHeartbeats 2800000
theorem actual_AL_fixed_global_model_tower {d p:ℕ}(hd:2≤d)(hp:0<p)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {c e:ℂ}(hc:c∈RepellingInfinite d){b:ℕ}
    (T:PhysicalTower d hd E c e p)(hB:∀i,T.q i≤b)
    (P:MarkedReturnData d p c)
    (hInit:stageZeroSurvivor (T.stage 0).S c⊆littleFill P.L)
    {a:ℂ}(ha:a∈RepellingInfinite d)(J:ℂ≃ₜℂ)(hJ0:J 0=0)
    (hConj:∀z∈P.L.U,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))
    (hImg:J '' littleFill P.L=filledJuliaSet d a):
    ∃ T':BoundedTower hd E a b,T'.relative=T.q ∧
        T'.period=towerPeriod 1 T.q ∧
        ∀i,T'.zero i=J '' stageZeroSurvivor (T.stage i).S c:=by
  let Q:=P
  have hNest:=actual_arbitrary_base_zero_nested hE T
  have hAll(i:ℕ):stageZeroSurvivor (T.stage i).S c⊆littleFill Q.L:=by
    exact (hNest (Nat.zero_le i)).trans hInit
  have hPrev(i:ℕ):
    ∃ Old:MarkedReturnData d (p*towerPeriod 1 T.q i) c,
      stageZeroSurvivor (T.stage i).S c⊆littleFill Old.L ∧ littleFill Old.L⊆littleFill Q.L:=by
    cases i with
    | zero =>
      have he:p*towerPeriod 1 T.q 0=p:=by simp[towerPeriod]
      let W:MarkedReturnData d (p*towerPeriod 1 T.q 0) c:=he.symm ▸ Q
      have hW:littleFill W.L=littleFill Q.L:=markedReturn_cast_fill_eq he.symm Q
      refine ⟨W,?_ ,?_⟩
      · rw [hW];exact hAll 0
      · rw [hW]
    | succ k =>
      let S:Stage hd E c (towerPeriod p T.q k) (T.q k):=(T.stage k).S
      obtain ⟨R,hR,_⟩:=actual_stage_zero_return_divider hd E hE S
      have hr:towerPeriod p T.q k*T.q k=p*towerPeriod 1 T.q (k+1):=(towerPeriod_factor p T.q (k+1)).symm
      let W:MarkedReturnData d (p*towerPeriod 1 T.q (k+1)) c:=hr ▸ R
      have hW:littleFill W.L=stageZeroSurvivor S c:=(markedReturn_cast_fill_eq hr R).trans hR
      refine ⟨W,?_ ,?_⟩
      · rw [hW];exact hNest (Nat.le_succ k)
      · rw [hW];exact hAll k
  have hEach(i:ℕ):∃ S:Stage hd E a (towerPeriod 1 T.q i) (T.q i),
    stageZeroSurvivor S a=J '' stageZeroSurvivor (T.stage i).S c:=by
    let m:=towerPeriod 1 T.q i
    let q:=T.q i
    have hpm:p*m=towerPeriod p T.q i:=towerPeriod_factor p T.q i
    have hm:0<m:=by
      have h:=((T.stage i).S.xExact.1)
      rw [←hpm] at h
      exact Nat.pos_of_ne_zero (fun he=>by rw [he,mul_zero] at h;omega)
    let C:Stage hd E c (p*m) q:=hpm.symm ▸ (T.stage i).S
    obtain ⟨Child,hChild,x,hx,hPer,A,B,hA,hB,hNe,hAP,hAM⟩:=actual_stage_zero_return_divider hd E hE C
    have hChildEq:littleFill Child.L=stageZeroSurvivor (T.stage i).S c:=
      hChild.trans (stage_cast_parent_survivor_eq hpm.symm (T.stage i).S)
    obtain ⟨Old,hCO₀,hOQ⟩:=hPrev i
    have hCO:littleFill Child.L⊆littleFill Old.L:=hChildEq.symm ▸ hCO₀
    obtain ⟨_,S,hS⟩:=actual_transport_deeper_stage hd hp hm (T.stage i).S.q_ge E hE hc Q Old Child
      hOQ hCO hx hPer hA hB hNe hAP hAM ha.1 J hJ0 hConj hImg
    exact ⟨S,by rwa [hChildEq] at hS⟩
  choose S hS using hEach
  let T':BoundedTower hd E a b:=⟨towerPeriod 1 T.q,T.q,rfl,fun _=>rfl,
    fun i=>⟨(T.stage i).S.q_ge,hB i⟩,S⟩
  exact ⟨T',rfl,rfl,hS⟩

end GeneralMultibrot.ActualALFixedGlobalModelTower
