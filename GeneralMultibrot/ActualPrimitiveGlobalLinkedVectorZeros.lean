/- The reference strict atlas chart is chosen from the actual finite
compact union cover. Nearby scalar/vector roots remain in that
physical open chart (hence in the union); no assertion that they
remain in the original cutoff-truncated chart is used. -/
module
public import GeneralMultibrot.ActualPrimitiveGlobalLinkedLocalChart
public import GeneralMultibrot.ActualPrimitiveMovingVectorZeroEligible
public import GeneralMultibrot.ActualPrimitiveCommonMovedBoundaryFamily
@[expose] public section
noncomputable section
open GeneralMultibrot.RigidityGlobalTransfer
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartAfterFiniteLimits
open GeneralMultibrot.ActualPrimitiveCommonMovedBoundaryFamily
open GeneralMultibrot.ActualPrimitiveMovingVectorZeroEligible
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveOOOpen
open GeneralMultibrot.ActualPrimitiveGlobalLinkedGraph
open GeneralMultibrot.ActualPrimitiveGlobalLinkedLocalChart
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry (coeffScale)
namespace GeneralMultibrot.ActualPrimitiveGlobalLinkedVectorZeros
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_moved_vector_zeros_in_global_linked_graph
    {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {g:ℂ→ℂ}{K U:Set ℂ}(Xmodel:ModelChart g K U)(σ a:ℂ)(L:ℝ)(Up:Set ℂ)
    (hUp:IsCompact (closure Up))
    {c₀ y:ℂ}(hy:y∈multibrotSet d)
    (hStrict:c₀∈Xmodel.openClass d (n+1) (coeffScale d n σ) L Up a)
    {Y:Set ℂ}{labels:ℕ→ℂ}(hY:∀j,labels j∈Y)(hl:∀j,labels j∈multibrotSet d)
    (hLim:Tendsto labels atTop (𝓝 y))
    {H:ℂ≃ₜℂ}{X:Set ℂ}{q₀:Tan d X}
    {C:CanonicalBoundaryChart d y H X q₀}(M:CommonMovedFamily hd C labels)
    (hXQ:X⊆Xmodel.Q)
    (q:ℂ→Tan d (cap d y H C.s))(hq:ContinuousAt q c₀)(hq₀:q c₀=tanRestrict C.sub q₀)
    (hReturn:∀ᶠ c in 𝓝 c₀,EqOn (fn (q c))
      (normalizedReturn d (n+1) (coeffScale d n σ) c) (closure (cap d y H C.s))):
    ∀ᶠ j in (atTop:Filter ℕ)×ˢ𝓝 c₀,
      M.g j.1 (q j.2)=tanRestrict C.P.sub (q j.2)→
      (j.2,labels j.1)∈GlobalLinkedGraph d (n+1) a Y:=by
  let p₀:=tanRestrict C.sub q₀
  have hOpos:0<C.e:=by
    have hc:0<C.c:=C.aPos.trans (C.lower.trans (C.aH.trans (C.hB.trans C.bC)))
    exact (div_pos hc (by positivity)).trans C.cde
  have hO:IsOpen (cap d y H C.e):=(actual_mated_open_cap hd hy H hOpos).1
  have hBaseRoom:H ''filledJuliaSet d y⊆cap d y H C.e:=by
    rintro _ ⟨z,hz,rfl⟩
    change greenPotential d y (H.symm (H z))<C.e
    rw[H.symm_apply_apply,greenPotential_zero_of_mem_filled hd hz]
    exact hOpos
  let F:Filter (ℕ × Tan d (cap d y H C.s)):=atTop×ˢ𝓝 p₀
  have hR0:Tendsto (fun j:ℕ × Tan d (cap d y H C.s)=>M.R j.1 0) F (𝓝 0):=by
    have h := (M.RJ 0).pt
    rw [M.G0] at h
    exact h.comp tendsto_fst
  have hAnchor:Tendsto (fun j:ℕ × Tan d (cap d y H C.s)=>M.D j (M.R j.1 0)) F (𝓝 0):=by
    have hE:Tendsto (fun j:ℕ × Tan d (cap d y H C.s)=>M.D j (M.R j.1 0)-M.R j.1 0) F (𝓝 0):=by
      rw[Metric.tendsto_nhds]
      intro ε hε
      filter_upwards[M.Dsmall ε hε] with j hj
      simpa[dist_eq_norm] using hj (M.R j.1 0)
    simpa[sub_add_cancel,zero_add] using hE.add hR0
  have hCharts:∀ᶠ j in F,∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧J 0=0∧
      (∀z,J z=M.u j*(M.D j (M.R j.1 z)-M.D j (M.R j.1 0)))∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d (labels j.1)→DifferentiableAt ℂ J z)∧
      EqOn (fn (M.g j.1 j.2)) (conjugateIter d (labels j.1) J) (closure (cap d y H C.e)):=by
    filter_upwards[tendsto_snd.eventually (ball_mem_nhds p₀ M.rPos)] with j hj
    obtain ⟨J,β,L,hQC,h0,hF,hAE,hEq,hL,hHol⟩:=M.data j.1 j.2 hj
    exact ⟨J,β,hQC,h0,hF,hAE,hEq⟩
  have hElig:=actual_moving_vector_zeros_eligible_joint hd hp Xmodel σ L Up
    hUp a c₀ hStrict hY hl hLim hO C.P.sub (C.sub.trans hXQ)
    q hq M.g hReturn M.RJ M.GExt
    (by simpa[hq₀] using M.Dsmall) (by simpa[hq₀] using hAnchor)
    (by simpa[hq₀] using M.uLim) hBaseRoom (by simpa[hq₀] using hCharts)
  filter_upwards[hElig] with j hj hFix
  exact actual_local_eligible_graph_in_global Xmodel σ L Up a Y (hj hFix)
end GeneralMultibrot.ActualPrimitiveGlobalLinkedVectorZeros
