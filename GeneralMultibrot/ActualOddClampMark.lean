/- Canonical old divider agrees with the genuinely continued marked
center phase on a connected clamp, through the actual multiplier lift.
No parameter sheet assumed from the identity of its image alone. -/
module
public import GeneralMultibrot.ActualOddClampBudget
public import GeneralMultibrot.UnboundedMarkedAttachmentOrdinary
public import GeneralMultibrot.ActualCanonicalDividerClosedWake
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedCanonicalMarkedMatch GeneralMultibrot.ActualWakeHyperbolicSupport
open GeneralMultibrot.UnboundedParameterChart
namespace GeneralMultibrot.ActualOddClampMark
set_option maxHeartbeats 1800000

/-- Equality propagates over an arbitrary preconnected set, not just an
open wake. Each point is an actual simple periodic root. -/
theorem continuous_simple_periodic_agreement {d p:ℕ}{C:Set ℂ}(hC:IsPreconnected C)
    {X Y:ℂ→ℂ}(hX:ContinuousOn X C)(hY:ContinuousOn Y C)
    (hXP:∀c∈C,orbitPoint d c (X c) p=X c)(hYP:∀c∈C,orbitPoint d c (Y c) p=Y c)
    (hNe:∀c∈C,cycleMultiplier d c (Y c) p≠1){a:ℂ}(ha:a∈C)(hEq:X a=Y a):EqOn X Y C:=by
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
    have hCT:Tendsto (fun t:C=>t.1) (𝓝 x) (𝓝 x.1):=continuous_subtype_val.continuousAt.tendsto
    have he:∀ᶠ t:C in 𝓝 x,X t.1=Y t.1:=by
      filter_upwards [(hCT.prodMk_nhds (hYT.prodMk_nhds hXT)).eventually (simplePeriodic_unique_near (hNe x.1 x.2))] with t ht
      exact (ht (hYP t.1 t.2) (hXP t.1 t.2)).symm
    exact he
  have hAll:S=univ:=IsClopen.eq_univ ⟨hSc,hSo⟩ ⟨⟨a,ha⟩,hEq⟩
  intro c hc
  have h:⟨c,hc⟩∈S:=by rw [hAll];exact mem_univ _
  exact h

/-- Actual old center-phase calibration at the next satellite attachment
via its radial physical parent path. -/
theorem actual_odd_old_mark_at_attachment {d p:ℕ}{c:ℂ}{N:Set ℂ}
    {A:ℂ→ℂ}{B W:ℂ→ℂ}{η:ℂ}(hη:‖η‖=1){ε:ℝ}(hε:0<ε)
    {F:ℂ→ℂ}(hF:ContinuousOn F (closedBall (0:ℂ) 1))(hFE:EqOn F A (ball 0 1))
    (hA:ContinuousOn A (ball (0:ℂ) 1))(hB:ContinuousOn B (ball (0:ℂ) 1∪ball η ε))
    (hWB:ContinuousOn W (N∪A '' ball 0 1))(hR:F η∈N)
    (hBP:∀u∈ball (0:ℂ) 1,ExactPeriodicPoint d (A u) (B u) p)
    (hWP:∀v∈N∪A '' ball 0 1,ExactPeriodicPoint d v (W v) p)
    (hWN:∀v∈N∪A '' ball 0 1,cycleMultiplier d v (W v) p≠1)
    (h0:B 0=W (A 0)):
    B η=W (F η):=by
  have hAgree:EqOn B (W∘A) (ball (0:ℂ) 1):=by
    -- The parameter map is not the identity on the normalized disk;
    -- the same clopen proof with its actual moving physical parameter.
    let D:=ball (0:ℂ) 1
    let S:Set D:={x|B x.1=W (A x.1)}
    letI:PreconnectedSpace D:=Subtype.preconnectedSpace isPreconnected_ball
    have hWC:ContinuousOn (W∘A) D:=hWB.comp hA (fun x hx=>Or.inr ⟨x,hx,rfl⟩)
    have hBC:ContinuousOn B D:=hB.mono subset_union_left
    have hBC':Continuous (fun x:D=>B x.1):=continuousOn_iff_continuous_restrict.1 hBC
    have hWC':Continuous (fun x:D=>W (A x.1)):=continuousOn_iff_continuous_restrict.1 hWC
    have hAC':Continuous (fun x:D=>A x.1):=continuousOn_iff_continuous_restrict.1 hA
    have hSc:IsClosed S:=isClosed_eq hBC' hWC'
    have hSo:IsOpen S:=by
      apply isOpen_iff_mem_nhds.2
      intro x hx
      have hEq:B x.1=W (A x.1):=hx
      have hXT:Tendsto (fun t:D=>B t.1) (𝓝 x) (𝓝 (W (A x.1))):=by rw [←hEq];exact hBC'.continuousAt.tendsto
      have hYT:Tendsto (fun t:D=>W (A t.1)) (𝓝 x) (𝓝 (W (A x.1))):=hWC'.continuousAt.tendsto
      have hCT:Tendsto (fun t:D=>A t.1) (𝓝 x) (𝓝 (A x.1)):=hAC'.continuousAt.tendsto
      have he:∀ᶠ t:D in 𝓝 x,B t.1=W (A t.1):=by
        filter_upwards [(hCT.prodMk_nhds (hYT.prodMk_nhds hXT)).eventually
          (simplePeriodic_unique_near (hWN (A x.1) (Or.inr ⟨x.1,x.2,rfl⟩)))] with t ht
        exact (ht (hWP _ (Or.inr ⟨t.1,t.2,rfl⟩)).periodic.2 (hBP _ t.2).periodic.2).symm
      exact he
    have hAll:S=univ:=IsClopen.eq_univ ⟨hSc,hSo⟩ ⟨⟨0,mem_ball_self one_pos⟩,h0⟩
    intro u hu
    have h:⟨u,hu⟩∈S:=by rw [hAll];exact mem_univ _
    exact h
  have hηB:η∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.2 hη.le
  have hηCl:η∈closure (ball (0:ℂ) 1):=by rwa [closure_ball _ one_ne_zero]
  letI:NeBot (𝓝[ball (0:ℂ) 1] η):=mem_closure_iff_nhdsWithin_neBot.1 hηCl
  have hT:Tendsto F (𝓝[ball (0:ℂ) 1] η) (𝓝 (F η)):=(hF η hηB).mono ball_subset_closedBall
  have hAB:Tendsto A (𝓝[ball (0:ℂ) 1] η) (𝓝 (F η)):=hT.congr' ((show ∀ᶠ x:ℂ in 𝓝[ball 0 1] η,x∈ball 0 1 from self_mem_nhdsWithin).mono hFE)
  have hAwithin:Tendsto A (𝓝[ball (0:ℂ) 1] η) (𝓝[N∪A '' ball 0 1] F η):=tendsto_nhdsWithin_iff.2
    ⟨hAB,(show ∀ᶠ x:ℂ in 𝓝[ball 0 1] η,x∈ball 0 1 from self_mem_nhdsWithin).mono (fun x hx=>Or.inr ⟨x,hx,rfl⟩)⟩
  have hWlim:= (hWB (F η) (Or.inl hR)).tendsto.comp hAwithin
  have hBlim:Tendsto B (𝓝[ball (0:ℂ) 1] η) (𝓝 (B η)):=(hB η (Or.inr (mem_ball_self hε))).mono subset_union_left
  have hEv:(W∘A)=ᶠ[𝓝[ball (0:ℂ) 1] η] B:=(show ∀ᶠ x:ℂ in 𝓝[ball 0 1] η,x∈ball 0 1 from self_mem_nhdsWithin).mono (fun x hx=>(hAgree hx).symm)
  exact tendsto_nhds_unique hBlim (hWlim.congr' hEv)
end GeneralMultibrot.ActualOddClampMark
