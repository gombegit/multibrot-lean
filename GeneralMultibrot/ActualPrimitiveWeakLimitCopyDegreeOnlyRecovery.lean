/- Complete local Weak-class-limit → recovered bounded Taylor frame
adapter. The old chart can be centered at a distinct same-class
model. Each recovered sample carries the same physical original
parameter, selected center, absolute period and coefficient scale,
and retains the true core of the limiting map. -/
module
public import GeneralMultibrot.ActualPrimitiveDegreeOnlyCopyRecoveredFrameLimit
public import GeneralMultibrot.ActualPrimitiveWeakClassLimitSourceRoom
public import GeneralMultibrot.ActualPrimitiveDegreeOnlyRecoveredFrameLimit
public import GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveWeakClassLimitSourceRoom
open GeneralMultibrot.ActualPrimitiveDegreeOnlyRecoveredFrameLimit
open GeneralMultibrot.ActualPrimitiveChartCriticalScaleRecovery
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveDegreeOnlyCopyRecoveredFrameLimit
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
namespace GeneralMultibrot.ActualPrimitiveWeakLimitCopyDegreeOnlyRecovery
set_option maxHeartbeats 4000000

/-- All physical recovery bounds are selected before any model,
chart, absolute period, limiting core or near-class sequence.
The input is the genuine same-class connected germ in old-chart
room, and actual closure of the strict linked class sets. The
output is a cofinal tail with actual extended frame and the exact
same class core, not merely some weak limit of critical values. -/
theorem actual_weak_limit_copy_degree_only_recovery {d:ℕ}(hd:2≤d)
    :
    ∃lo Hi ρ r Bcrit C:ℝ,0<lo∧0<Hi∧0<ρ∧ρ<1∧0<r∧r<1∧0<Bcrit∧0<C∧
    ∀{G₀ G:ℂ→ℂ}{K₀ U₀:Set ℂ}(X:ModelChart G₀ K₀ U₀)
    {Lcap:ℝ}{Uplus:Set ℂ}(hUplus:IsOpen Uplus)(hG:ContinuousOn G Uplus)
    (h0:(0:ℂ)∈Uplus)(hβ:G 0≠0)
    {K:Set ℂ}(hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)
    (hKn:K.Nontrivial)(hK0:0∈K)(hK1:1∈K)
    (hKUp:((fun z:ℂ=>G 0*z) ''K)⊆Uplus)(hKQ:MapsTo G ((fun z:ℂ=>G 0*z) ''K) X.Q)
    {y:ℂ}{J:ℂ≃ₜℂ}(hJ0:J 0=0)(hJ:J ''K=filledJuliaSet d y)
    (hConj:∀z∈K,J (G (G 0*z)/G 0)=criticalIter d y (J z))
    {n:ℕ→ℕ}(hp:∀j,3≤n j+1){c σ a:ℕ→ℂ}
    (hσ:∀j,σ j^(d-1)=(d:ℂ)^(n j))
    (hCopy:∀ᶠ j in atTop,Nonempty (PrimitiveCopyMember (p:=n j+1) hd (a j)))
    (hc:∀j,c j∈closure (X.openClass d (n j+1) (coeffScale d (n j) (σ j)) Lcap Uplus (a j)))
    (hConv:TendstoLocallyUniformlyOn (fun j=>actualReturn d (n j) (σ j) (c j)) G atTop Uplus),
    ∃s:ℕ→ℕ,Tendsto s atTop atTop∧
    (∀j,(coeffScale d (n (s j)) (σ (s j))) (c (s j))≠0)∧(∀j,‖c (s j)‖<4)∧
    ∃S:∀j,ScaledSample d (n (s j)) (c (s j)) (σ (s j))
      (criticalOrbit d (c (s j)) (n (s j)+1)) (a (s j)) K lo Hi ρ r Bcrit C,
    ∃l:Ultrafilter ℕ,(l:Filter ℕ)≤atTop∧∃P:ℂ→ℂ,∃L:Frame d P,
      TendstoLocallyUniformlyOn (fun j=>(S j).f) L.source.φ l (ball 0 1)∧
      TendstoLocallyUniformlyOn (fun j=>(S j).g) L.target.φ l (ball 0 1)∧
      Tendsto (fun j=>(S j).sample.ω) l (𝓝 L.ω)∧
      (deriv L.source.φ 0)^d=L.ω*deriv L.target.φ 0∧
      ((fun z:ℂ=>G 0*z) ''K)⊆L.source.φ ''closedBall (0:ℂ) r∧
      fill L=(fun z:ℂ=>G 0*z) ''K∧EqOn P G (L.U∩Uplus):=by
  classical
  obtain ⟨lo,Hi,ρ,r,Bcrit,C,hlo,hHi,hρ,hρ1,hr,hr1,hBcrit,hC,hRecovery⟩:=
    actual_degree_only_copy_recovered_frame_limit hd
  refine ⟨lo,Hi,ρ,r,Bcrit,C,hlo,hHi,hρ,hρ1,hr,hr1,hBcrit,hC,?_⟩
  intro G₀ G K₀ U₀ X Lcap Uplus hUplus hG h0 hβ K hK hKc hKf hKn hK0 hK1 hKUp hKQ y J hJ0 hJ hConj n hp c σ a hσ hCopy hc hConv
  let A j:=coeffScale d (n j) (σ j)
  let Z j:=criticalOrbit d (c j) (n j+1)
  let β j:=actualReturn d (n j) (σ j) (c j) 0
  have hWeak:∀j,Nonempty (Weak d (n j+1) (A j) (X.nr d (n j+1) (A j)) X.R Lcap Uplus X.Q X.H (closure X.W) (a j) (c j)):=fun j=>
    actual_model_chart_weak_of_closure hd (hp j) X (A j) (coeff_scale_continuous _ _ _) Lcap Uplus (hc j)
  let W j:=Classical.choice (hWeak j)
  let D j:AdmissibleSource d (n j+1) (c j):=(W j).source
  have hD:∀j,Bornology.IsBounded (D j).V∧IsPreconnected (D j).Vᶜ∧
      Linked d (n j+1) (c j) (D j).E (a j):=fun j=>actual_weak_source_full_and_link hd X (A j) (W j)
  have hA:∀j,(scalePolynomial d (n j) (σ j)).eval (c j)≠0:=fun j=>(W j).scale
  obtain ⟨N,hN,hNc,hKN,hNcl,hNup,hRoom⟩:=
    actual_weak_class_limit_source_room X hUplus hG h0 hβ W hConv hK hKc hK0 hKUp hKQ
  have hMap:MapsTo (fun z:ℂ=>G 0*z) N Uplus:=fun z hz=>hNup (subset_closure hz)
  obtain ⟨hZ,hConvZ⟩:=actual_chart_limit_to_critical_value_limit hA hUplus h0 hG hConv hβ hMap
  have hβLim:Tendsto β atTop (𝓝 (G 0)):=hConv.tendsto_at h0
  have hβEq(j:ℕ):β j=A j (c j)*Z j:=by
    change actualReturn d (n j) (σ j) (c j) 0=_
    rw[actual_return_at_zero,normalizedCriticalPolynomial_eval]
    rfl
  obtain ⟨j₀,hj₀⟩:=eventually_atTop.1 (hZ.and hRoom)
  let s:ℕ→ℕ:=fun j=>j+j₀
  have hs:Tendsto s atTop atTop:=tendsto_atTop.2 fun k=>
    (eventually_ge_atTop k).mono fun j hj=>by dsimp[s];omega
  have hZs:∀j,Z (s j)≠0:=fun j=>(hj₀ _ (by dsimp[s];omega)).1
  have hRoomS:∀j z,z∈N→Z (s j)*z∈(D (s j)).E:=fun j z hz=>(hj₀ _ (by dsimp[s];omega)).2 z hz
  let g:ℂ→ℂ:=fun z=>G (G 0*z)/(G 0)
  have hg:ContinuousOn g N:=(hG.comp (continuous_const.mul continuous_id).continuousOn hMap).div_const _
  have hβs:Tendsto (fun j=>(scalePolynomial d (n (s j)) (σ (s j))).eval (c (s j))*Z (s j)) atTop (𝓝 (G 0)):=
    ((hβLim.comp hs).congr fun j=>hβEq (s j))
  have hRel:∀z∈K,G (G 0*z)=G 0*g z:=by
    intro z hz
    dsimp[g]
    field_simp[hβ]
  have hH:TendstoLocallyUniformlyOn (fun j=>returnMap d (n (s j)) (c (s j)) (σ (s j))) G atTop Uplus:=
    actual_locally_uniform_reindex hConv hs
  obtain ⟨j₁,S,l,hl,P,Frame,hf,hg,hω,hJet,hCap,hFill,hEq⟩:=
    hRecovery hK hKc hKf hKn hK0 hK1
      (n:=n∘s) (c:=c∘s) (σ:=σ∘s) (a:=a∘s) (Z:=Z∘s)
      (fun j=>by simp only [Function.comp_apply]; have:=hp (s j);omega) (fun j=>hσ (s j)) (fun j=>hA (s j))
      (fun _=>rfl) hZs (fun j=>D (s j)) (fun j=>(W (s j)).component)
      (fun j=>(hD (s j)).1) (fun j=>(hD (s j)).2.1) hN hNc hKN hRoomS hg
      (actual_locally_uniform_reindex hConvZ hs) hJ0 hJ hConj (fun j=>(hD (s j)).2.2) (hs.eventually hCopy)
      hUplus hG hβ hβs hH hKUp hRel
  let t:ℕ→ℕ:=fun j=>s (j+j₁)
  have ht:Tendsto t atTop atTop:=hs.comp (tendsto_atTop.2 fun k=>
    (eventually_ge_atTop k).mono fun j hj=>by omega)
  exact ⟨t,ht,fun j=>(W (t j)).scale,fun j=>(W (t j)).param,S,l,hl,P,Frame,
    hf,hg,hω,hJet,hCap,hFill,hEq⟩
end GeneralMultibrot.ActualPrimitiveWeakLimitCopyDegreeOnlyRecovery
