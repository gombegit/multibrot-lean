/-  The actual inverse-height profile of the SAME retained complete
physical marked system has the verified degree/bound-only GR
exponential majorant. The shift k=n+1 is exact; critical-zero and
critical-value central indices are related by genuine full return
surjectivity, not a chosen height comparison. -/
module
public import GeneralMultibrot.ActualB13CoherentShiftedMarkedSystems
public import GeneralMultibrot.ActualGRPhaseAAlignment
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualALBoundedModelCellTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualGRPhaseAAlignment
open GeneralMultibrot.ActualGRExponentialPeripheralWidth GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.CanonicalDeckStrip (UniversalEnd)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5000000

theorem actual_GR_period_equals_model_period {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    (T:BoundedTower hd E c b)(k:ℕ):T.period k=towerPeriod 1 T.relative k:=by
  induction k with
  | zero=>exact T.first
  | succ k ih=>rw[T.next k,ih,towerPeriod]

theorem actual_markedReturn_cast_literal_L {d p p' : ℕ}{c:ℂ}(e:p=p')(R:MarkedReturnData d p c):
    (e ▸ R : MarkedReturnData d p' c).L=(e ▸ R.L : LittleReturn d c p'):=by cases e;rfl

theorem actual_shifted_marked_GR_data {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    (T:BoundedTower hd E c b)(S:∀n,ControlledStage T n)
    (M:∀n,ShiftedModelMarkedSystem S n)(n:ℕ):
    let i:=actualShiftedModelCentralIndex T n
    ExteriorPair (T.flower (n+1) 0) ((M n).φ i) ((M n).θ i)∧
      UniversalEnd (flowerReservoir T (n+1)) (𝓝ˢ (T.flower (n+1) 0)) ((M n).θ i)
        ((M n).P (some i)) ((M n).h (some i))∧
      IsCompact (T.flower (n+1) 0)∧(T.flower (n+1) 0).Nonempty:=by
  classical
  intro i
  let k:=n+1
  let p:=towerPeriod 1 T.relative (n+1)
  let q:=T.relative (n+1)
  let K:=actualFlower (p:=p) (q:=q) (S (n+1)).P.L
  have hp:p=T.period k:=(actual_GR_period_equals_model_period T k).symm
  have hq:0<q:=by have:2≤q:=(T.bound k).1;omega
  let e:p*q=T.period k*T.relative k:=congrArg (fun m=>m*q) hp
  let R:MarkedReturnData d (T.period k*T.relative k) c:=e ▸ (S (n+1)).P
  have hRL:R.L=(e ▸ (S (n+1)).P.L : LittleReturn d c (T.period k*T.relative k)):=actual_markedReturn_cast_literal_L e (S (n+1)).P
  have hFill:littleFill R.L=T.zero k:=by
    rw[hRL]
    refine (actual_littleFill_period_cast e (S (n+1)).P.L).trans ?_
    exact (S (n+1)).fill
  have hKcast(j:Fin (T.period k)):actualFlower R.L j=K (Fin.cast hp.symm j):=by
    rw[hRL]
    exact actual_flower_parent_period_cast hp (S (n+1)).P.L j
  obtain ⟨⟨j,hj,hCentral⟩,hD⟩:=actual_GR_PhaseA_reservoir_alignment hd T k R hFill
  have hi:Fin.cast hp.symm j=i:=by
    apply Fin.ext
    change j.val=p-1
    omega
  have hK:K i=T.flower k 0:=by
    rw[←hi,←hKcast]
    exact hCentral
  have hUnion:(⋃j:Fin p,K j)=⋃j:Fin (T.period k),actualFlower R.L j:=by
    ext z
    constructor
    · rintro hz
      obtain ⟨j,hz⟩:=mem_iUnion.1 hz
      refine mem_iUnion.2 ⟨Fin.cast hp j,?_⟩
      rw[hKcast]
      simpa using hz
    · rintro hz
      obtain ⟨j,hz⟩:=mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨Fin.cast hp.symm j,(hKcast j) ▸ hz⟩
  have hDom:physicalDomain {z:ℂ|greenPotential d c z<1} K=flowerReservoir T k:=by
    rw[←hD]
    unfold physicalDomain flowerComplement
    rw[hUnion]
    ext z
    simp[ActualOldStarCells.outer,not_le]
  have hExt:ExteriorPair (T.flower k 0) ((M n).φ i) ((M n).θ i):=hK ▸ (M n).ext i
  have hEnd:UniversalEnd (flowerReservoir T k) (𝓝ˢ (T.flower k 0)) ((M n).θ i)
      ((M n).P (some i)) ((M n).h (some i)):=by
    rw[←hDom,←hK]
    exact (M n).Uend i
  have hKc:IsCompact (K i):=isCompact_iUnion fun j=>
    (littleFill_isCompact (S (n+1)).P.L).image (return_continuous d c _)
  have hKn:(K i).Nonempty:=by
    let j:Fin q:=⟨0,hq⟩
    exact ⟨_,mem_iUnion.2 ⟨j,mem_image_of_mem _ (S (n+1)).P.zero⟩⟩
  exact ⟨hExt,hEnd,hK ▸ hKc,hK ▸ hKn⟩

theorem actual_shifted_model_GR_exponential_profile {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    (T:BoundedTower hd E c b)(hE:∀z,E.chart z=parameterPhi d hd z)(hc:c∈RepellingInfinite d)
    (S:∀n,ControlledStage T n)(M:∀n,ShiftedModelMarkedSystem S n):
    ∃B Δ:ℝ,0<B∧1≤Δ∧∀n,actualShiftedModelWidth M n≤B*Δ^n:=by
  obtain ⟨Δ,hΔ,hGR⟩:=actual_bounded_tower_real_exponential_gr_width hd E hE b
  let B:=2*Real.pi/Real.log (6/4:ℝ)
  have hB:0<B:=div_pos (by positivity) (Real.log_pos (by norm_num))
  refine ⟨B*Δ,Δ,mul_pos hB (zero_lt_one.trans_le hΔ),hΔ,?_⟩
  intro n
  obtain ⟨hE',hU,hK,hKn⟩:=actual_shifted_marked_GR_data T S M n
  have hW:=hGR hc T (n+1) hE' hU hK hKn
  change ((M n).h (some (actualShiftedModelCentralIndex T n)))⁻¹ ≤ B*Δ^(n+1) at hW
  exact hW.trans_eq (by rw[pow_succ];ring)

end GeneralMultibrot.ActualNormalizedFilledEnd
