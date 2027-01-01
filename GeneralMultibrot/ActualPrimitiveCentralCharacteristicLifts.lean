/- The first d central characteristic return lifts are genuine
physical original rays. This follows directly from the actual raw
central survivor equality, without selecting a symbolic digit. -/
module
public import GeneralMultibrot.ActualGRLocalReturnShrink
public import GeneralMultibrot.ActualPrimitivePhysicalMarkedLiftCensus
public import GeneralMultibrot.RayPullbackLanding
public import GeneralMultibrot.ActualNarrowChildAnchor
public import GeneralMultibrot.ActualWakeNarrowCopyReturn
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.PowerCovering GeneralMultibrot.RayPullbackLanding
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualNarrowPuzzleRegion GeneralMultibrot.ActualWakeNarrowCopyReturn
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualPrimitiveCentralCharacteristicLifts
set_option maxHeartbeats 2500000

theorem actual_central_characteristic_first_lifts {d p:ℕ}(hd:2≤d)(hp:0<p)
    {c y:ℂ}(hc:c∈multibrotSet d){A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd c y)(hB:B∈landingAngles d hd c y)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A)
    (hY:PeriodicPointOfPeriod d c y p)
    (R:MarkedReturnData d p c)
    (hFill:littleFill R.L={z:ℂ|∀j:ℕ,((criticalIter d c)^[p*j+1]) z∈closure (narrowPuzzle hd c p A B)}):
    let I:={θ:ℂ//θ^d=phaseAngle A}
    Nat.card I=d∧
      ∃z:I→ℂ,(∀i : I, ‖(i:ℂ)‖=1)∧(∀i : I, (i:ℂ)^(d^p)=(phaseAngle A)^(d^(p-1)))∧
        (∀i : I, z i∈littleFill R.L)∧(∀i : I, criticalIter d c (z i)=y)∧
        ∀i : I, Tendsto (rayPt (fun q=>globalChi d hd q.1 q.2) c i) (𝓝[>]0) (𝓝 (z i)):=by
  dsimp only
  let I:={θ:ℂ//θ^d=phaseAngle A}
  have hv0:phaseAngle A≠0:=norm_ne_zero_iff.1 (by rw[norm_phaseAngle];exact one_ne_zero)
  have hCard:Nat.card I=d:=powerFiber_natCard d (by omega) _ hv0
  have hNorm(i:I):‖(i:ℂ)‖=1:=by
    apply (pow_left_inj₀ (norm_nonneg _) (by norm_num:(0:ℝ)≤1) (by omega:d≠0)).1
    rw[←norm_pow,i.2,norm_phaseAngle,one_pow]
  have hPow(i:I):(i:ℂ)^(d^p)=(phaseAngle A)^(d^(p-1)):=by
    rw[show d^p=d*d^(p-1) by rw[←pow_succ',Nat.sub_add_cancel (by omega:1≤p)],pow_mul,i.2]
  have hzSource:(criticalIter d c)^[p] (narrowSample hd c p A B)∈sectorBelow hd c A B 1 y:=
    actual_narrow_sample_in_raw_source hd hc hAB hB1 hA hB hAP
  have hContact:y∈closure (connectedComponentIn (((criticalIter d c)^[p])⁻¹' sectorBelow hd c A B 1 y) (narrowSample hd c p A B)):=
    GeneralMultibrot.ActualNarrowSampleComponent.actual_narrow_sample_contacts_mark hd hc hAB hB1 one_pos hA hB hAP (mem_connectedComponentIn hzSource)
  have hyCl:y∈closure (narrowPuzzle hd c p A B):=by rw[actual_narrow_puzzle_eq_raw_component hd hc hAB hB1 hA hB hAP];exact hContact
  choose z hZ hZJ hLand using fun i:I=>
    ray_landing_pullback hd (globalChart d hd) hc (w:=y) (hNorm i) (by rw[i.2]; exact hA)
  have hzK(i:I):z i∈littleFill R.L:=by
    rw[hFill]
    intro j
    change (criticalIter d c)^[p*j+1] (z i)∈closure (narrowPuzzle hd c p A B)
    rw[iterate_succ_apply,hZ i,iterate_mul]
    have hFix:((criticalIter d c)^[p])^[j] y=y:=(show IsFixedPt ((criticalIter d c)^[p]) y from hY.2).iterate j
    exact hFix.symm ▸ hyCl
  exact ⟨hCard,z,hNorm,hPow,hzK,hZ,hLand⟩

end GeneralMultibrot.ActualPrimitiveCentralCharacteristicLifts
