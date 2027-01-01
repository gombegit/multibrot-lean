/- Source-only actual fixed-model chart frontier barrier and first
exit theorem. The degree-only corrected room law is selected before
chart construction. Finite observations of the genuine normalized
return protect the named linked open chart class. -/
module
public import GeneralMultibrot.ActualPrimitiveFiniteJetFrontierSeparation
public import GeneralMultibrot.ActualPrimitiveOOFrontierFirstExit
public import GeneralMultibrot.ActualPrimitiveWeakCopyChartRecoveryReentry
public import GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
public import GeneralMultibrot.ActualPrimitiveOOOpen
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveUniformFixedModelRoomRecovery
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveOOOpen
open GeneralMultibrot.ActualPrimitiveCopyFixedModelRoomLaw
open GeneralMultibrot.ActualPrimitiveWeakCopyChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitiveFiniteJetFrontierSeparation
namespace GeneralMultibrot.ActualPrimitiveCopyOOFrontierJetBarrier
set_option maxHeartbeats 3500000

theorem actual_copy_model_chart_uniform_frontier_jet_barrier
    {d:ℕ}(hd:2≤d){K:Set ℂ}(hK:IsCompact K)(hKc:IsPreconnected K)(hK0:(0:ℂ)∈K)
    {δ b B ρ r C:ℝ}(hLaw:CopyUniformRoomLaw d hd K δ b B ρ r C)
    {G:ℂ→ℂ}(hβ:G 0≠0)
    {U:Set ℂ}(X:ModelChart G ((fun z:ℂ=>G 0*z) ''K) U)
    {Uplus:Set ℂ}(hUplus:IsOpen Uplus)(hUpConn:IsPreconnected Uplus)
    (hUplusc:IsCompact (closure Uplus))(hWUp:closure X.W⊆Uplus)
    (hG:DifferentiableOn ℂ G Uplus)
    (hUfit:MapsTo (fun z:ℂ=>z/G 0) (closure Uplus) (thickening (δ*Metric.diam K) K))
    (hQfit:MapsTo (fun z:ℂ=>z/G 0) (closure X.Q) (thickening (δ*Metric.diam K) K))
    (hTfit:MapsTo (fun z:ℂ=>z/G 0) (closure X.W) (thickening (δ*Metric.diam K) K))
    {L:ℝ}(hCap:‖G 0‖*(C*Metric.diam K)<L/2)
    {aModel:ℂ}{J:ℂ≃ₜℂ}(hJ0:J 0=0)(hJ:J ''K=filledJuliaSet d aModel)
    (hConj:∀z∈K,J (G (G 0*z)/(G 0))=criticalIter d aModel (J z))
    :
    ∃m:ℕ,∀(n:ℕ)(hn:3≤n+1)(σ a c:ℂ),
      Nonempty (PrimitiveCopyMember (p:=n+1) hd a)→
      c∈frontier (X.openClass d (n+1) (coeffScale d n σ) L Uplus a)→
      ∃k<m+1,1/((m:ℝ)+1)≤‖iteratedDeriv k (actualReturn d n σ c) 0-iteratedDeriv k G 0‖:=by
  let I:Type:={x:ℕ × ℂ × ℂ//3≤x.1+1∧Nonempty (PrimitiveCopyMember (p:=x.1+1) hd x.2.2)}
  let n:I→ℕ:=fun i=>i.val.1
  let σ:I→ℂ:=fun i=>i.val.2.1
  let a:I→ℂ:=fun i=>i.val.2.2
  let O:I→Set ℂ:=fun i=>X.openClass d (n i+1) (coeffScale d (n i) (σ i)) L Uplus (a i)
  have hO(i:I):IsOpen (O i):=
    actual_model_openClass_isOpen X d (n i+1) (coeffScale d (n i) (σ i))
      (coeff_scale_continuous _ _ _) L Uplus hUplusc (a i)
  have h0:(0:ℂ)∈Uplus:=hWUp (subset_closure (X.HW (subset_closure X.zero)))
  have hBound:∀i c,c∈frontier (O i)→∀z∈Uplus,‖actualReturn d (n i) (σ i) c z‖≤L/2:=by
    intro i c hc z hz
    obtain ⟨W⟩:=actual_model_chart_weak_of_closure hd i.property.1 X
      (coeffScale d (n i) (σ i)) (coeff_scale_continuous _ _ _) L Uplus (frontier_subset_closure hc)
    exact W.bound z (subset_closure hz)
  have hReenter:∀(w:ℕ→I)(c:ℕ→ℂ),(∀j,c j∈frontier (O (w j)))→
      TendstoLocallyUniformlyOn (fun j=>actualReturn d (n (w j)) (σ (w j)) (c j)) G atTop Uplus→
      ∃j,c j∈O (w j):=by
    intro w c hc hConv
    exact actual_weak_copy_chart_limit_reenters hd hK hKc hK0 hLaw hβ X
      hUplus hUplusc hWUp hG hUfit hQfit hTfit hCap hJ0 hJ hConj
      (n:=n∘w) (σ:=σ∘w) (a:=a∘w) (c:=c)
      (fun j=>(w j).property.1) (fun j=>frontier_subset_closure (hc j))
      (Eventually.of_forall fun j=>(w j).property.2) hConv
  obtain ⟨m,hB⟩:=actual_finite_jet_frontier_separation d n σ O hO
    hUplus hUpConn h0 hG (L/2) hBound hReenter
  refine ⟨m,?_⟩
  intro n₀ hn₀ σ₀ a₀ c₀ hCopy hc₀
  let i:I:=⟨(n₀,σ₀,a₀),hn₀,hCopy⟩
  exact hB i c₀ hc₀

end GeneralMultibrot.ActualPrimitiveCopyOOFrontierJetBarrier
