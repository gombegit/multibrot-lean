/- One actual moved Banach residual family on the original physical
parameter chart. Its scalar has true vector-zero equivalence (seed
and implicit graph), every vector zero is an actual eligible sample,
and every actual incoming eligible branch is compared cofinally to
the same moved scalar with its canonical multiplicity. The resulting
physical disk and convergence are genuine, without uniform radius
over unrelated moving families. -/
module
public import GeneralMultibrot.ActualPrimitiveUniformMovingScalarVectorZeros
public import GeneralMultibrot.ActualPrimitiveCofinalAllRoots
public import GeneralMultibrot.ActualPrimitiveMovingLabelScalarCompactLimit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
open GeneralMultibrot.ActualPrimitiveFixedLabelMultiplicity
open GeneralMultibrot.ActualPrimitiveUniformMovingScalarVectorZeros
open GeneralMultibrot.ActualPrimitiveCofinalAllRoots
open GeneralMultibrot.ActualPrimitiveMovingLabelScalarCompactLimit
namespace GeneralMultibrot.ActualPrimitiveMovingPhysicalLocalCensus
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_moving_physical_local_census
    {Y:Type*}[TopologicalSpace Y][T2Space Y]
    {Γ:Set (Y × ℂ)}(hΓ:IsClosed Γ){m:Y→ℂ→ℕ}
    {y:Y}{c₀:ℂ}(A:FixedResidual Γ y c₀)
    {labels:ℕ→Y}(hLabels:Tendsto labels atTop (𝓝 y))
    {E F:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E]
    [NormedAddCommGroup F][NormedSpace ℂ F]
    {p₀:E}{ρ B:ℝ}(hρ:0<ρ)(hB:0≤B)
    {q:ℂ→E}(hqa:AnalyticAt ℂ q c₀)(hq₀:q c₀=p₀)
    {R:ℕ→E→F}{α:F→L[ℂ]ℂ}{g₀:E→ℂ}
    (hg₀:AnalyticOnNhd ℂ g₀ (ball p₀ ρ))(hg₀0:g₀ p₀=0)
    (hR:∀j,AnalyticOnNhd ℂ (R j) (ball p₀ ρ))
    (hBound:∀j p,p∈ball p₀ ρ→‖α (R j p)‖≤B)
    (hPt:∀p∈ball p₀ ρ,Tendsto (fun j=>α (R j p)) atTop (𝓝 (g₀ p)))
    (hFixed:A.F=ᶠ[𝓝 c₀]g₀∘q)
    {v:E}(hv:fderiv ℂ g₀ p₀ v≠0)
    {b:ℕ→E}(hb:Tendsto b atTop (𝓝 p₀))
    (hSeed:∀ᶠ j in atTop,∃Fj:E→ℂ,
      AnalyticAt ℂ Fj (b j)∧Fj (b j)=0∧fderiv ℂ Fj (b j)≠0∧
      ∀ᶠ p in 𝓝 (b j),Fj p=0→R j p=0)
    (hLower:∀ᶠ w in (atTop:Filter ℕ)×ˢ𝓝 c₀,R w.1 (q w.2)=0→w.2∈Fiber Γ (labels w.1))
    (hUpperWeight:∀φ:ℕ→ℕ,StrictMono φ→∀c:ℕ→ℂ,Tendsto c atTop (𝓝 c₀)→
      (∀j,c j∈Fiber Γ (labels (φ j)))→
      ∃ψ:ℕ→ℕ,StrictMono ψ∧∀ᶠ j in atTop,
        α (R (φ (ψ j)) (q (c (ψ j))))=0∧
        analyticOrderNatAt (fun w=>α (R (φ (ψ j)) (q w))) (c (ψ j))=
          m (labels (φ (ψ j))) (c (ψ j))):
    ∃r>0,r≤A.r∧∃f:ℕ→ℂ→ℂ,
      TendstoUniformlyOn f A.F atTop (closedBall c₀ r)∧
      ∀ᶠ j in atTop,AnalyticOnNhd ℂ (f j) (closedBall c₀ r)∧
        (∀w∈closedBall c₀ r,f j w=0↔w∈Fiber Γ (labels j))∧
        ∀w∈closedBall c₀ r,w∈Fiber Γ (labels j)→analyticOrderNatAt (f j) w=m (labels j) w:=by
  obtain ⟨s,hs,hsρ,hScalarVec⟩:=actual_moving_scalar_vector_zero_uniform hρ hB hg₀ hg₀0 hR hBound hPt hv hb hSeed
  obtain ⟨P,hP,Q,hQ,hLower'⟩:=eventually_prod_iff.1 hLower
  have hLocal:∀ᶠ c in 𝓝 c₀,AnalyticAt ℂ q c∧q c∈ball p₀ s∧A.F c=g₀ (q c)∧Q c:=by
    have hqRoom:∀ᶠ c in 𝓝 c₀,q c∈ball p₀ s:=by
      apply hqa.continuousAt.tendsto.eventually_mem
      rw[hq₀];exact ball_mem_nhds _ hs
    exact hqa.eventually_analyticAt.and (hqRoom.and (hFixed.and hQ))
  obtain ⟨r₁,hr₁,hRoom⟩:=Metric.eventually_nhds_iff_ball.1 hLocal
  let r:=min (r₁/2) A.r
  have hr:0<r:=lt_min (half_pos hr₁) A.rpos
  have hrA:r≤A.r:=min_le_right _ _
  have hr₁':r<r₁:=(min_le_left _ _).trans_lt (half_lt_self hr₁)
  have hContain:closedBall c₀ r⊆ball c₀ r₁:=closedBall_subset_ball hr₁'
  let f:ℕ→ℂ→ℂ:=fun j c=>α (R j (q c))
  have hFa:∀j,AnalyticOnNhd ℂ (f j) (ball c₀ r₁):=by
    intro j c hc
    have hq:=hRoom c hc
    exact (α.analyticAt _).comp ((hR j _ (ball_subset_ball hsρ hq.2.1)).comp hq.1)
  have hGa:AnalyticOnNhd ℂ A.F (ball c₀ r₁):=by
    intro c hc
    have hq:=hRoom c hc
    have hEq: A.F=ᶠ[𝓝 c]g₀∘q:=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hc) fun x hx=>(hRoom x hx).2.2.1
    exact ((hg₀ _ (ball_subset_ball hsρ hq.2.1)).comp hq.1).congr hEq.symm
  have hFC:∀j c,c∈ball c₀ r₁→‖f j c‖≤B:=fun j c hc=>hBound j _ (ball_subset_ball hsρ (hRoom c hc).2.1)
  have hFP:∀c∈ball c₀ r₁,Tendsto (fun j=>f j c) atTop (𝓝 (A.F c)):=by
    intro c hc
    have hq:=hRoom c hc
    rw[hq.2.2.1]
    exact hPt _ (ball_subset_ball hsρ hq.2.1)
  have hConv:=actual_bounded_pointwise_scalar_compact isOpen_ball
    (isCompact_closedBall c₀ r) hContain hB
    (Eventually.of_forall fun j=>⟨(hFa j).differentiableOn,hFC j⟩) hGa.differentiableOn hFP
  have hUpper:∀ᶠ j in atTop,∀w∈closedBall c₀ r,w∈Fiber Γ (labels j)→
      f j w=0∧analyticOrderNatAt (f j) w=m (labels j) w:=by
    apply actual_cofinal_all_eligible_roots hΓ A hrA hLabels
    intro φ hφ c hc hcG
    exact hUpperWeight φ hφ c hc (fun j=>(hcG j).2)
  refine ⟨r,hr,hrA,f,hConv,?_⟩
  filter_upwards[hScalarVec,hP,hUpper] with j hVec hjP hjUp
  refine ⟨(hFa j).mono hContain,?_,fun w hw hW=>(hjUp w hw hW).2⟩
  intro w hw
  constructor
  · intro hw0
    exact hLower' hjP (hRoom w (hContain hw)).2.2.2
      ((hVec _ (hRoom w (hContain hw)).2.1).1 hw0)
  · exact fun hW=>(hjUp w hw hW).1
end GeneralMultibrot.ActualPrimitiveMovingPhysicalLocalCensus
