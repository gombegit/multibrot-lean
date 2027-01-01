/- Actual continuous canonical old-mark agreement along a physical
moving parameter cap. This works also for a mixed return through a
second satellite attachment, not only a direct older radial disk. -/
module
public import GeneralMultibrot.ActualOddClampMark
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedParameterChart GeneralMultibrot.ActualOddClampMark
namespace GeneralMultibrot.ActualMixedCapMark
set_option maxHeartbeats 1600000
theorem continuous_moving_simple_periodic_agreement {d p:ℕ}{C:Set ℂ}(hC:IsPreconnected C)
    {Ψ X Y:ℂ→ℂ}(hΨ:ContinuousOn Ψ C)(hX:ContinuousOn X C)(hY:ContinuousOn Y C)
    (hXP:∀c∈C,orbitPoint d (Ψ c) (X c) p=X c)(hYP:∀c∈C,orbitPoint d (Ψ c) (Y c) p=Y c)
    (hNe:∀c∈C,cycleMultiplier d (Ψ c) (Y c) p≠1){a:ℂ}(ha:a∈C)(hEq:X a=Y a):EqOn X Y C:=by
  let S:Set C:={x|X x.1=Y x.1}
  letI:PreconnectedSpace C:=Subtype.preconnectedSpace hC
  have hXC:Continuous (fun x:C=>X x.1):=continuousOn_iff_continuous_restrict.1 hX
  have hYC:Continuous (fun x:C=>Y x.1):=continuousOn_iff_continuous_restrict.1 hY
  have hSc:IsClosed S:=isClosed_eq hXC hYC
  have hSo:IsOpen S:=by
    apply isOpen_iff_mem_nhds.2
    intro x hx
    have hxEq:X x.1=Y x.1:=hx
    have hXT:Tendsto (fun t:C=>X t.1) (𝓝 x) (𝓝 (Y x.1)):=by rw [←hxEq];exact hXC.continuousAt.tendsto
    have hYT:Tendsto (fun t:C=>Y t.1) (𝓝 x) (𝓝 (Y x.1)):=hYC.continuousAt.tendsto
    have hCT:Tendsto (fun t:C=>Ψ t.1) (𝓝 x) (𝓝 (Ψ x.1)):=(continuousOn_iff_continuous_restrict.1 hΨ).continuousAt.tendsto
    have he:∀ᶠ t:C in 𝓝 x,X t.1=Y t.1:=by
      filter_upwards [(hCT.prodMk_nhds (hYT.prodMk_nhds hXT)).eventually (simplePeriodic_unique_near (hNe x.1 x.2))] with t ht
      exact (ht (hYP t.1 t.2) (hXP t.1 t.2)).symm
    exact he
  have hAll:S=univ:=IsClopen.eq_univ ⟨hSc,hSo⟩ ⟨⟨a,ha⟩,hEq⟩
  intro c hc
  have h:⟨c,hc⟩∈S:=by rw [hAll];exact mem_univ _
  exact h


/-- Once the true old radial mark is calibrated at the literal physical
attachment, the exact local child-to-parent coordinate maps the segment
from its designated root to the next actual target; no assumption of
mark equality at that endpoint is made. -/
theorem actual_mixed_cap_mark {d p:ℕ}{c:ℂ}{U:Set ℂ}
    {A F B W Ψ0 Ψ1 J:ℂ→ℂ}{ζ η:ℂ}{ε:ℝ}(hζ:‖ζ‖=1)(hε:0<ε)
    (hF:ContinuousOn F (closedBall (0:ℂ) 1))(hFE:EqOn F A (ball 0 1))
    (hA:ContinuousOn A (ball 0 1))(hB:ContinuousOn B (ball (0:ℂ) 1∪ball ζ ε))
    (hW:ContinuousOn W U)(hAU:A '' ball 0 1⊆U)(hR:F ζ∈U)
    (hBP:∀u∈ball (0:ℂ) 1,ExactPeriodicPoint d (A u) (B u) p)
    (hWP:∀x∈U,ExactPeriodicPoint d x (W x) p)
    (hWR:∀x∈U,1<‖cycleMultiplier d x (W x) p‖)
    (hW0:B 0=W (A 0))
    (hJ:ContinuousOn J (segment ℝ (1:ℂ) η))
    (hΨ1:ContinuousOn Ψ1 (segment ℝ (1:ℂ) η))
    (hJ0:J 1=ζ)(hΨ10:Ψ1 1=F ζ)
    (hJU:MapsTo J (segment ℝ (1:ℂ) η) (ball ζ ε))
    (hSeg:MapsTo Ψ1 (segment ℝ (1:ℂ) η) U)
    (hEq:∀w∈segment ℝ (1:ℂ) η,Ψ0 (J w)=Ψ1 w)
    (hBPcap:∀u∈ball ζ ε,ExactPeriodicPoint d (Ψ0 u) (B u) p):
    B (J η)=W (Ψ1 η):=by
  have hWN:∀x∈U,cycleMultiplier d x (W x) p≠1:=by
    intro x hx he
    have hh:=hWR x hx;rw [he,norm_one] at hh;exact (lt_irrefl _ hh)
  have hWU:ContinuousOn W (U∪A '' ball 0 1):=hW.mono (union_subset subset_rfl hAU)
  have hOld:B ζ=W (F ζ):=actual_odd_old_mark_at_attachment (c:=c) hζ hε hF hFE hA hB hWU hR hBP
    (fun v hv=>hWP v ((union_subset subset_rfl hAU) hv))
    (fun v hv=>hWN v ((union_subset subset_rfl hAU) hv)) hW0
  have hProp:EqOn (B∘J) (W∘Ψ1) (segment ℝ (1:ℂ) η):=
    continuous_moving_simple_periodic_agreement (convex_segment _ _).isPreconnected hΨ1
      ((hB.mono subset_union_right).comp hJ hJU) (hW.comp hΨ1 hSeg)
      (fun w hw=>by
        have h:=(hBPcap (J w) (hJU hw)).periodic.2
        rw [hEq w hw] at h;exact h)
      (fun w hw=>(hWP (Ψ1 w) (hSeg hw)).periodic.2)
      (fun w hw=>hWN (Ψ1 w) (hSeg hw)) (left_mem_segment ℝ _ _)
      (by change B (J 1)=W (Ψ1 1);rw [hJ0,hΨ10];exact hOld)
  exact hProp (right_mem_segment ℝ _ _)
end GeneralMultibrot.ActualMixedCapMark
