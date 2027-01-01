/- Actual Weak-chart extension room at a genuine connected class limit,
without requiring its moving fill to lie in the old smaller fixed H.
The true inverse component captures a compact connected neighborhood
of the limiting core because the whole neighborhood returns strictly
inside the old target Q. This is purely local proper-return geometry. -/
module
public import GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
public import GeneralMultibrot.ActualPrimitiveMovingScaleConvergence
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveMovingScaleConvergence
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
namespace GeneralMultibrot.ActualPrimitiveWeakClassLimitSourceRoom
set_option maxHeartbeats 3500000

/-- The old chart may be centered at G₀, while the actual analytic
limit is a distinct G with a different true core βK. Only actual
strict placement of that core and its image in the old chart domains
is required. In particular H (the smaller chosen trap for G₀) is not
required to contain that new core. -/
theorem actual_weak_class_limit_source_room
    {d:ℕ}{G₀ G:ℂ→ℂ}{K₀ U₀:Set ℂ}(X:ModelChart G₀ K₀ U₀)
    {Lcap:ℝ}{Uplus:Set ℂ}(hUplus:IsOpen Uplus)
    (hG:ContinuousOn G Uplus)(h0:(0:ℂ)∈Uplus)(hβ:G 0≠0)
    {n:ℕ→ℕ}{c σ a:ℕ→ℂ}
    (W:∀j,Weak d (n j+1) (coeffScale d (n j) (σ j))
      (X.nr d (n j+1) (coeffScale d (n j) (σ j))) X.R Lcap Uplus X.Q X.H (closure X.W) (a j) (c j))
    (hConv:TendstoLocallyUniformlyOn (fun j=>actualReturn d (n j) (σ j) (c j)) G atTop Uplus)
    {K:Set ℂ}(hK:IsCompact K)(hKc:IsPreconnected K)(hK0:0∈K)
    (hKUp:((fun z:ℂ=>G 0*z) ''K)⊆Uplus)
    (hKQ:MapsTo G ((fun z:ℂ=>G 0*z) ''K) X.Q):
    ∃N:Set ℂ,IsOpen N∧IsPreconnected N∧K⊆N∧IsCompact (closure N)∧
      MapsTo (fun z:ℂ=>G 0*z) (closure N) Uplus∧
      (∀ᶠ j in atTop,∀z∈N,criticalOrbit d (c j) (n j+1)*z∈(W j).source.E):=by
  let F j:=actualReturn d (n j) (σ j) (c j)
  let A j:=coeffScale d (n j) (σ j) (c j)
  let Z j:=criticalOrbit d (c j) (n j+1)
  let β j:=F j 0
  have hβEq(j:ℕ):β j=A j*Z j:=by
    change actualReturn d (n j) (σ j) (c j) 0=_
    rw[actual_return_at_zero,normalizedCriticalPolynomial_eval]
    rfl
  have hβlim:Tendsto β atTop (𝓝 (G 0)):=hConv.tendsto_at h0
  let S:=(fun z:ℂ=>G 0*z)⁻¹'(Uplus∩G⁻¹'X.Q)
  have hSopen:IsOpen S:=by
    apply IsOpen.preimage (continuous_const.mul continuous_id)
    exact hG.isOpen_inter_preimage hUplus X.Qopen
  have hKS:K⊆S:=fun z hz=>⟨hKUp (mem_image_of_mem _ hz),hKQ (mem_image_of_mem _ hz)⟩
  obtain ⟨B,hBo,hKB,hBS,hBc⟩:=exists_open_between_and_isCompact_closure hK hSopen hKS
  let N:=connectedComponentIn B 0
  have hNo:IsOpen N:=hBo.connectedComponentIn
  have hKN:K⊆N:=hKc.subset_connectedComponentIn hK0 hKB
  have hNcl:IsCompact (closure N):=hBc.of_isClosed_subset isClosed_closure
    (closure_mono (connectedComponentIn_subset _ _))
  have hNS:closure N⊆S:=(closure_mono (connectedComponentIn_subset _ _)).trans hBS
  have hNup:MapsTo (fun z:ℂ=>G 0*z) (closure N) Uplus:=fun z hz=>(hNS hz).1
  have hNSup:MapsTo (fun z:ℂ=>G 0*z) S Uplus:=fun z hz=>hz.1
  have hC:ContinuousOn (fun z:ℂ=>G (G 0*z)) S:=
    hG.comp (continuous_const.mul continuous_id).continuousOn hNSup
  have hMove:TendstoLocallyUniformlyOn (fun j z=>F j (β j*z)) (fun z=>G (G 0*z)) atTop S:=by
    apply actual_joint_local_on hC
    intro z hz
    have h1:Tendsto (fun q:ℕ × ℂ=>β q.1) (atTop×ˢ𝓝 z) (𝓝 (G 0)):=hβlim.comp tendsto_fst
    have h2:Tendsto (fun q:ℕ × ℂ=>β q.1*q.2) (atTop×ˢ𝓝 z) (𝓝 (G 0*z)):=h1.mul tendsto_snd
    exact (actual_joint_of_locally_uniform_on_open hUplus hG hConv _ (hNSup hz)).at tendsto_fst h2
  let C:=(fun z:ℂ=>G (G 0*z)) ''closure N
  have hCc:IsCompact C:=hNcl.image_of_continuousOn (hC.mono hNS)
  have hCQ:C⊆X.Q:=by
    rintro _ ⟨z,hz,rfl⟩
    exact (hNS hz).2
  obtain ⟨ε,hε,hεQ⟩:=hCc.exists_cthickening_subset_open X.Qopen hCQ
  have hUniform:TendstoUniformlyOn (fun j z=>F j (β j*z)) (fun z=>G (G 0*z)) atTop (closure N):=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hNcl).1 (hMove.mono hNS)
  have hInside:∀ᶠ j in atTop,∀z∈N,F j (β j*z)∈X.Q:=by
    filter_upwards[Metric.tendstoUniformlyOn_iff.1 hUniform ε hε] with j hj z hz
    apply hεQ
    exact Metric.mem_cthickening_of_dist_le _ _ _ _
      (mem_image_of_mem _ (subset_closure hz)) (by rw[dist_comm];exact (hj z (subset_closure hz)).le)
  refine ⟨N,hNo,isPreconnected_connectedComponentIn,hKN,hNcl,hNup,?_⟩
  filter_upwards[hInside] with j hj
  let B':=(fun z:ℂ=>Z j*z) ''N
  have hB'co:IsPreconnected B':=isPreconnected_connectedComponentIn.image _
    (continuous_const.mul continuous_id).continuousOn
  have hB'0:(0:ℂ)∈B':=⟨0,hKN hK0,by simp⟩
  have hRet:B'⊆((criticalIter d (c j))^[n j+1])⁻¹'(W j).source.V:=by
    rintro _ ⟨z,hz,rfl⟩
    rw[(W j).targetEq]
    have hh:=hj z hz
    change A j*((criticalIter d (c j))^[n j+1]) (Z j*z)∈X.Q
    change A j*((criticalIter d (c j))^[n j+1]) (β j*z/A j)∈X.Q at hh
    have hAj:A j≠0:=(W j).scale
    rw[hβEq,show A j*Z j*z/A j=Z j*z by field_simp[hAj]] at hh
    exact hh
  rw[(W j).component]
  exact fun z hz=>hB'co.subset_connectedComponentIn hB'0 hRet (mem_image_of_mem _ hz)
end GeneralMultibrot.ActualPrimitiveWeakClassLimitSourceRoom
