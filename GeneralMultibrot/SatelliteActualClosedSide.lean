/- SPDX-License-Identifier: Apache-2.0
Complete actual one-side closed-chart and moving boundary mark record,
from the true open Φ-family and its periodic ray landing. Real
parameter restriction is exactly Ioc 0 Q; no root boundary chart is
assumed. Physical return determines normalized boundary periodicity. -/
module
public import GeneralMultibrot.SatelliteClosedBoundaryMarks
public import GeneralMultibrot.SatelliteCriticalClosedChart

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.SatelliteTwoCoords
open GeneralMultibrot.SatelliteNormalizedHalfPlaneModel GeneralMultibrot.SatelliteActualParentReturn
open GeneralMultibrot.SatelliteNegativeMarkQuantitative GeneralMultibrot.SatelliteStageCMarkControls
open GeneralMultibrot.SatelliteFixedClosedChart GeneralMultibrot.SatelliteCriticalClosedChart
open GeneralMultibrot.SatelliteClosedBoundaryMarks
namespace GeneralMultibrot.SatelliteActualClosedSide
noncomputable section
open scoped Classical
set_option maxHeartbeats 2500000

theorem actual_closed_disk_side {d n k m:ℕ}(hd:2≤d)
    {c₀:ℂ}(hc₀:c₀∈attractingPeriodLocus d n)(A:HyperbolicMultiplierChart d n c₀)
    {ξ:ℂ}(hξ:‖ξ‖=1) {Q:ℝ}(hQ:0<Q)(hQ1:Q<1)
    {c μ:ℝ→ℂ}
    (hμC:ContinuousOn μ (Ioc 0 Q))
    (hcμ:∀ q∈Ioc 0 Q,μ q∈ball (0:ℂ) 1 ∧ c q=A.ψ (μ q))
    {Φ:ℝ→ℂ→ℂ}
    (hΦC:ContinuousOn (fun p:ℝ × ℂ=>Φ p.1 p.2) (Ioc 0 Q×ˢHp))
    (hModel:∀ q∈Ioc 0 Q,Conf (Φ q) (fatouComponent d (c q) 0) ∧ Φ q I=0 ∧
      ∀ z∈Hp,(criticalIter d (c q))^[n] (Φ q z)=Φ q (normalizedReturn d ξ (radius q) z))
    {x:ℝ→ℂ}(hxC:ContinuousOn x (Ioc 0 Q))
    (hx:∀ q∈Ioc 0 Q,x q∈frontier (fatouComponent d (c q) 0)∧
      (criticalIter d (c q))^[m] (x q)=x q∧(criticalIter d (c q))^[n*k] (x q)≠x q):
    ∃ Ψ:ℝ→ℂ→ℂ,∃ u:ℝ→ℂ,
      ContinuousOn (fun p:ℝ × ℂ=>Ψ p.1 p.2) (Ioc 0 Q×ˢclosedBall (0:ℂ) 1) ∧
      ContinuousOn u (Ioc 0 Q) ∧
      (∀ q∈Ioc 0 Q,GeneralMultibrot.ActualMotionQuasisymmetry.JordanChart (Ψ q) ∧
        BijOn (Ψ q) (closedBall 0 1) (closure (fatouComponent d (c q) 0)) ∧
        BijOn (Ψ q) (ball 0 1) (fatouComponent d (c q) 0) ∧
        EqOn (Ψ q) (Φ q∘toHalfPlane (radius q)) (ball 0 1) ∧
        ∀ v∈Hp,Φ q v=Ψ q (stageChi q (SatelliteTwoCoords.chi v))) ∧
      ∀ q∈Ioc 0 Q,‖u q‖=1 ∧ x q=Ψ q (u q) ∧
        (diskPhase d ξ (radius q))^[m] (u q)=u q ∧
        (diskPhase d ξ (radius q))^[k] (u q)≠u q := by
  let J:=Ioc (0:ℝ) Q
  let μJ:J→ℂ:=fun q=>μ q
  let ΦJ:J→ℂ→ℂ:=fun q=>Φ q
  let U:J→Set ℂ:=fun q=>fatouComponent d (c q) 0
  let xJ:J→ℂ:=fun q=>x q
  have hμJ:Continuous μJ:=hμC.domRestrict
  have hMem(q:J):μJ q∈ball (0:ℂ) 1:=(hcμ q q.2).1
  have hPhi(q:J):Conf (ΦJ q) (fatouComponent d (A.ψ (μJ q)) 0):=by
    change Conf (Φ q) (fatouComponent d (A.ψ (μ q)) 0)
    rw [←(hcμ q q.2).2]
    exact (hModel q q.2).1
  have hPhi0(q:J):ΦJ q I=0:=(hModel q q.2).2.1
  have hPhiJ:Continuous (fun p:J × Hp=>ΦJ p.1 p.2):=
    hΦC.comp_continuous (f:=fun p:J × Hp=>(p.1.val,p.2.val)) (by fun_prop)
      (fun p=>⟨p.1.2,p.2.2⟩)
  obtain ⟨Ξ,hΞC,hΞ,hΞeq⟩:=actual_component_closed_critical_chart hd hc₀ A hμJ hMem hPhi hPhi0 hPhiJ
  let ΨJ:J→ℂ→ℂ:=fun q=>Ξ q∘stageChi q
  have hChart(q:J):GeneralMultibrot.ActualMotionQuasisymmetry.JordanChart (ΨJ q) ∧
      BijOn (ΨJ q) (closedBall 0 1) (closure (U q)) ∧ BijOn (ΨJ q) (ball 0 1) (U q) ∧
      EqOn (ΨJ q) (ΦJ q∘toHalfPlane (radius q)) (ball 0 1) ∧
      ∀ v∈Hp,ΦJ q v=ΨJ q (stageChi q (SatelliteTwoCoords.chi v)) := by
    have h:=hΞ q
    have hU:U q=fatouComponent d (A.ψ (μJ q)) 0:=by
      change fatouComponent d (c q) 0=_
      rw [(hcμ _ q.2).2]
    rw [hU]
    exact actual_fixed_closed_of_critical q.2.1 (q.2.2.trans_lt hQ1) h.1 h.2.1 h.2.2 (hΞeq q)
  let K:=closedBall (0:ℂ) 1
  let g:J × K→K:=fun p=>⟨stageChi p.1 p.2,stageChi_closed p.1.2.1 (p.1.2.2.trans hQ1.le) p.2.2⟩
  have hg:Continuous g:=by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.2
    intro p
    exact (stageChi_joint_cont p.1.2.1 (p.1.2.2.trans hQ1.le) (mem_closedBall_zero_iff.1 p.2.2)).comp
      (f:=fun p:J × K=>(p.1.val,p.2.val)) (by fun_prop)
  have hΨJ:Continuous (fun p:J × K=>ΨJ p.1 p.2):=hΞC.comp (continuous_fst.prodMk hg)
  have hXJ:Continuous xJ:=hxC.domRestrict
  obtain ⟨uJ,huC,hu⟩:=actual_boundary_coordinate (U:=U) (fun _=>fatouComponent_isOpen _ _ _)
    hΨJ (fun q=>(hChart q).2.1) (fun q=>(hChart q).2.2.1) hXJ (fun q=>(hx q q.2).1)
  let Ψ:ℝ→ℂ→ℂ:=fun q w=>if h:q∈J then ΨJ ⟨q,h⟩ w else 0
  let u:ℝ→ℂ:=fun q=>if h:q∈J then uJ ⟨q,h⟩ else 0
  have hΨeq(q:ℝ)(hq:q∈J)(w:ℂ):Ψ q w=ΨJ ⟨q,hq⟩ w:=by simp [Ψ,hq]
  have hueq(q:ℝ)(hq:q∈J):u q=uJ ⟨q,hq⟩:=by simp [u,hq]
  have hΨC:ContinuousOn (fun p:ℝ × ℂ=>Ψ p.1 p.2) (J×ˢK):=by
    apply continuousOn_iff_continuous_domRestrict.2
    have hC:Continuous (fun p:↑(J×ˢK)=>ΨJ ⟨p.1.1,p.2.1⟩ p.1.2):=
      hΨJ.comp (f:=fun p:↑(J×ˢK)=>(⟨p.1.1,p.2.1⟩,⟨p.1.2,p.2.2⟩))
        (((continuous_fst.comp continuous_subtype_val).subtype_mk (fun p:↑(J×ˢK)=>p.2.1)).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk (fun p:↑(J×ˢK)=>p.2.2)))
    exact hC.congr (fun p=>(hΨeq p.1.1 p.2.1 p.1.2).symm)
  have huC':ContinuousOn u J:=continuousOn_iff_continuous_domRestrict.2
    (huC.congr (fun q=>(hueq q q.2).symm))
  have hChart'(q:ℝ)(hq:q∈J):GeneralMultibrot.ActualMotionQuasisymmetry.JordanChart (Ψ q) ∧
      BijOn (Ψ q) (closedBall 0 1) (closure (fatouComponent d (c q) 0)) ∧
      BijOn (Ψ q) (ball 0 1) (fatouComponent d (c q) 0) ∧
      EqOn (Ψ q) (Φ q∘toHalfPlane (radius q)) (ball 0 1) ∧
      ∀ v∈Hp,Φ q v=Ψ q (stageChi q (SatelliteTwoCoords.chi v)) := by
    rw [show Ψ q=ΨJ ⟨q,hq⟩ from funext (hΨeq q hq)]
    exact hChart ⟨q,hq⟩
  refine ⟨Ψ,u,hΨC,huC',hChart',?_⟩
  intro q hq
  have hData:=hu ⟨q,hq⟩
  have huN:‖u q‖=1:=by rw [hueq q hq];exact hData.1
  have hux:x q=Ψ q (u q):=by rw [hueq q hq,hΨeq q hq];exact hData.2
  have ht:=radius_in q hq.1 (hq.2.trans_lt hQ1)
  have hC:=hChart' q hq
  have hRet:=actual_boundary_return hd hξ hq.1 (hq.2.trans_lt hQ1) hC.1 hC.2.2.2.1 (hModel q hq).2.2
  have hPeriod:=actual_boundary_mark_period (by omega:0<d) hξ ht.1.le ht.2 hC.1 hRet huN hux (hx q hq).2.1 (hx q hq).2.2
  exact ⟨huN,hux,hPeriod⟩

end
end GeneralMultibrot.SatelliteActualClosedSide
