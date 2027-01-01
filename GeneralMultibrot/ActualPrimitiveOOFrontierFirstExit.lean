/- Source-only actual fixed-model chart frontier barrier and first
exit theorem. The degree-only corrected room law is selected before
chart construction. Finite observations of the genuine normalized
return protect the named linked open chart class. -/
module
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
namespace GeneralMultibrot.ActualPrimitiveOOFrontierFirstExit
set_option maxHeartbeats 3500000

/-- Actual finite chart frontier separation, uniform over absolute
period, coefficient normalization and named defining center.
The observation points stay inside the SAME fixed chart. -/
theorem actual_model_chart_uniform_frontier_barrier
    {d:ℕ}(hd:2≤d){K:Set ℂ}(hK:IsCompact K)(hKc:IsPreconnected K)(hK0:(0:ℂ)∈K)
    {δ b B ρ r C:ℝ}(hLaw:UniformRoomLaw d K δ b B ρ r C)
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
    (q:ℕ→ℂ)(hq:∀i,q i∈Uplus)(hq0:∀i,q i≠0)(hqLim:Tendsto q atTop (𝓝 0)):
    ∃m:ℕ,∀(n:ℕ)(hn:3≤n+1)(σ a c:ℂ),
      c∈frontier (X.openClass d (n+1) (coeffScale d n σ) L Uplus a)→
      ∃k<m+1,1/((m:ℝ)+1)≤‖actualReturn d n σ c (q k)-G (q k)‖:=by
  let I:Type:={x:ℕ × ℂ × ℂ//3≤x.1+1}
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
    obtain ⟨W⟩:=actual_model_chart_weak_of_closure hd i.property X
      (coeffScale d (n i) (σ i)) (coeff_scale_continuous _ _ _) L Uplus (frontier_subset_closure hc)
    exact W.bound z (subset_closure hz)
  have hReenter:∀(w:ℕ→I)(c:ℕ→ℂ),(∀j,c j∈frontier (O (w j)))→
      TendstoLocallyUniformlyOn (fun j=>actualReturn d (n (w j)) (σ (w j)) (c j)) G atTop Uplus→
      ∃j,c j∈O (w j):=by
    intro w c hc hConv
    exact actual_weak_chart_limit_reenters hd hK hKc hK0 hLaw hβ X
      hUplus hUplusc hWUp hG hUfit hQfit hTfit hCap hJ0 hJ hConj
      (n:=n∘w) (σ:=σ∘w) (a:=a∘w) (c:=c)
      (fun j=>(w j).property) (fun j=>frontier_subset_closure (hc j)) hConv
  obtain ⟨m,hB⟩:=actual_finite_observation_frontier_separation d n σ O hO
    hUplus hUpConn h0 hG q hq hq0 hqLim (L/2) hBound hReenter
  refine ⟨m,?_⟩
  intro n₀ hn₀ σ₀ a₀ c₀ hc₀
  let i:I:=⟨(n₀,σ₀,a₀),hn₀⟩
  exact hB i c₀ hc₀

/-- Once an actual sample in the named open class is known, no
connected parameter continuation whose normalized return passes
the finite chart test can leave that actual class. This is the
precise first-exit use of the frontier barrier. -/
theorem actual_finite_observation_no_first_exit
    {d n m:ℕ}{σ:ℂ}{G:ℂ→ℂ}{O N:Set ℂ}
    (hN:IsPreconnected N){seed:ℂ}(hs:seed∈N∩O)
    (q:ℕ→ℂ)
    (hBoundary:∀c∈frontier O,∃k<m+1,
      1/((m:ℝ)+1)≤‖actualReturn d n σ c (q k)-G (q k)‖)
    (hGood:∀c∈N,∀k<m+1,
      ‖actualReturn d n σ c (q k)-G (q k)‖<1/((m:ℝ)+1)):
    N⊆O:=by
  intro c hc
  by_contra hn
  obtain ⟨z,hz,hzFr⟩:=hN.inter_frontier_nonempty
    ⟨seed,hs.1,hs.2⟩ ⟨c,hc,hn⟩
  obtain ⟨k,hk,hb⟩:=hBoundary z hzFr
  exact (not_lt_of_ge hb) (hGood z hz k hk)

end GeneralMultibrot.ActualPrimitiveOOFrontierFirstExit
