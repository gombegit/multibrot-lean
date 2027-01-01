/- Actual §23 hard record limb contraction once the two actual adjacent
component sides and the genuine terminal profiles are known. The strip,
bottom, top, inverse chart, local trapping are all derived, not premises. -/
module
public import GeneralMultibrot.ActualSatelliteClosedLimb
public import GeneralMultibrot.UnboundedSiblingActualHardProfiles
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualHardLimbSideTransfer
open UnboundedHardBarrierCore UnboundedHardBarrierProfiles UnboundedHardStripCrossing
open UnboundedParameterChart (T)
open UnboundedHardCopyAssembly ActualParameterSectorSeparation ActualParameterShiftedModel ParameterRaysCore
set_option maxHeartbeats 2500000

theorem far_coord_cont {P:ℂ→ℂ}{R A:ℝ}(hR:0<R)(hA:0<A)
    (hSmall:2*Real.pi/A≤min (R/4) (1/2))
    (hP:DifferentiableOn ℂ P (ball (1:ℂ) R)):
    ContinuousOn (coord P) {z:ℂ|A≤‖z‖} := by
  intro z hz
  have hN:0<‖z‖:=hA.trans_le hz
  have hz0:z≠0:=norm_pos_iff.1 hN
  have hT:‖T z‖≤min (R/4) (1/2):=by
    rw [T_norm]
    exact (div_le_div_of_nonneg_left (by positivity) hA hz).trans hSmall
  have hMem:Complex.exp (T z)∈ball (1:ℂ) R:=by
    have he:=Complex.norm_exp_sub_one_le (hT.trans ((min_le_right _ _).trans (by norm_num)))
    exact mem_ball_iff_norm.2 (by linarith [hT.trans (min_le_left _ _)])
  have hTc:ContinuousAt T z:=(continuousAt_const.div continuousAt_id hz0)
  have hExp:ContinuousAt (fun w:ℂ=>Complex.exp (T w)) z:=Complex.continuous_exp.continuousAt.comp hTc
  have hComp:ContinuousAt (fun w:ℂ=>P (Complex.exp (T w))) z:=
    ContinuousAt.comp' (f:=fun w:ℂ=>Complex.exp (T w)) (g:=P) (x:=z)
      (hP.continuousOn.continuousAt (isOpen_ball.mem_nhds hMem)) hExp
  exact hComp.continuousWithinAt

theorem exists_local_log_radius {R A:ℝ}(hR:0<R)(hA:0<A):
    ∃ ρ:ℝ,0<ρ∧ρ<R/2∧ρ≤1/2∧
      ∀ w∈closedBall (1:ℂ) ρ,w≠1→
        A≤‖T (Complex.log w)‖∧Complex.exp (T (T (Complex.log w)))=w := by
  have hc:ContinuousAt Complex.log (1:ℂ):=continuousAt_clog (Or.inl (by norm_num))
  have hA':0<2*π/A:=by positivity
  have he:∀ᶠ w in 𝓝 (1:ℂ),Complex.log w∈ball (0:ℂ) (2*π/A):=by
    have h:ball (0:ℂ) (2*π/A)∈𝓝 (Complex.log (1:ℂ)):=by rw [Complex.log_one];exact ball_mem_nhds _ hA'
    exact hc.tendsto.eventually h
  obtain ⟨δ,hδ,hδB⟩:=Metric.mem_nhds_iff.1 he
  let ρ:=min (R/4) (min (δ/2) (1/2:ℝ))
  have hρ:0<ρ:=lt_min (by positivity) (lt_min (half_pos hδ) (by norm_num))
  have hρR:ρ<R/2:= (min_le_left _ _).trans_lt (by linarith)
  have hρ2:ρ≤1/2:=(min_le_right _ _).trans (min_le_right _ _)
  have hρδ:ρ<δ:=((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  refine ⟨ρ,hρ,hρR,hρ2,?_⟩
  intro w hw hne
  obtain ⟨_,hw0,hLog⟩:=log_regular_about_one hρ2 hw
  have hLog0:=hLog hne
  have hArg:‖Complex.log w‖<2*π/A:=mem_ball_zero_iff.1 (hδB (closedBall_subset_ball hρδ hw))
  refine ⟨?_,?_⟩
  · rw [T_norm,le_div_iff₀ (norm_pos_iff.2 hLog0)]
    simpa only [mul_comm A] using ((lt_div_iff₀ hA).1 hArg).le
  · rw [T_twice hLog0,Complex.exp_log hw0]

theorem actual_copy_from_adjacent_component_sides {d n q J₀:ℕ}
    (hd:2≤d)(hn:0<n)(hq:(100:ℝ)≤q)(hJ₀:J₀≤q/2)
    (E:ExteriorData d) {P:ℂ→ℂ} {N Hpar Hcur:Set ℂ}
    (hN:N⊆multibrotSet d)(hNcomp:IsCompact N)(hNconn:IsPreconnected N)
    (hParM:Hpar⊆multibrotSet d)(hCurM:Hcur⊆multibrotSet d)
    (hNPar:Disjoint N Hpar)(hNCur:Disjoint N Hcur)
    (hNoRootN:P 1∉N)(hNoSibling:coord P (q:ℂ)∉N)
    {A U H C θ₀ θ₁ γ:ℝ}{center:ℂ}
    (hA:0<A)(hAq:A≤(q:ℝ)/2)(hU:0≤U)(hUq:U≤(q:ℝ)/100)
    (hH:0≤H)(hC:1≤C)(hCq:Real.logb (d:ℝ) C≤(q:ℝ)/100)(hθ:θ₀≤γ)
    (hland₀:Tendsto (fun t=>parameterStrip E (t,θ₀)) (𝓝[>]0) (𝓝 (P 1)))
    (hland₁:Tendsto (fun t=>parameterStrip E (t,θ₁)) (𝓝[>]0) (𝓝 (P 1)))
    (hlandS:Tendsto (fun t=>parameterStrip E (t,γ)) (𝓝[>]0) (𝓝 (coord P (q:ℂ))))
    (hLower:∀ z:ℂ,A≤‖z‖→z.im<0→coord P z∈Hcur)
    (hUpper:∀ z:ℂ,A≤‖z‖→H<z.im→coord P z∈Hpar)
    (hWake:N⊆connectedComponentIn (actualClosedParameterRay E θ₀ (P 1)∪actualClosedParameterRay E θ₁ (P 1))ᶜ center)
    (hParOut:Disjoint Hpar (connectedComponentIn (actualClosedParameterRay E θ₀ (P 1)∪actualClosedParameterRay E θ₁ (P 1))ᶜ center))
    (hProf:RayProfiles n q J₀ E P A U H C θ₀ θ₁ γ)
    {R ρ D:ℝ}(hR:0<R)(hρ:0<ρ)(hρR:ρ<R/2)(hρhalf:ρ≤1/2)(hD:0≤D)
    (hSmall:2*Real.pi/A≤min (R/4) (1/2))
    (hLog:∀ w∈closedBall (1:ℂ) ρ,w≠1→A≤‖T (Complex.log w)‖∧Complex.exp (T (T (Complex.log w)))=w)
    (hP:DifferentiableOn ℂ P (ball (1:ℂ) R))(hPInj:InjOn P (ball (1:ℂ) R))
    (hDer:∀ w∈closedBall (1:ℂ) ρ,‖deriv P w‖≤D)
    (hρq:12*Real.pi/(q:ℝ)<ρ)(hπq:2*Real.pi≤(q:ℝ)/3)
    {ξ:ℂ}(hξ:ξ∈closedBall (1:ℂ) ρ)(hAttach:P ξ∈N)
    (hRight:3*(q:ℝ)≤(T (Complex.log ξ)).re):
    N⊆P '' closedBall (1:ℂ) (12*Real.pi/(q:ℝ)) ∧
      ∀ x∈N,∀y∈N,‖x-y‖≤24*Real.pi*D/(q:ℝ):=by
  obtain ⟨hInj,hNoRoot⟩:=coord_injective_full_far hR hA hSmall hPInj
  have hCont:=far_coord_cont hR hA hSmall hP
  have hStrip:∀ z:ℂ,A≤‖z‖→coord P z∉multibrotSet d→0≤z.im∧z.im≤H:=by
    intro z hz he
    exact ⟨le_of_not_gt (fun h=>he (hCurM (hLower z hz h))),le_of_not_gt (fun h=>he (hParM (hUpper z hz h)))⟩
  have hBottom:∀ y∈Icc (-1:ℝ) 0,coord P ⟨q,y⟩∉N:=by
    intro y hy
    rcases lt_or_eq_of_le hy.2 with hyneg|rfl
    · have hFar:A≤‖(⟨q,y⟩:ℂ)‖:=hAq.trans (by linarith [Complex.re_le_norm (⟨q,y⟩:ℂ)])
      exact fun he=>Set.disjoint_left.mp hNCur he (hLower _ hFar hyneg)
    · have he:(⟨(q:ℝ),0⟩:ℂ)=(q:ℂ):=by apply Complex.ext <;> simp
      rwa [he]
  have hTop:∀ x∈Icc ((q:ℝ)/2) (2*q),coord P ⟨x,H+1⟩∉
      connectedComponentIn (actualClosedParameterRay E θ₀ (P 1)∪actualClosedParameterRay E θ₁ (P 1))ᶜ center:=by
    intro x hx
    have hFar:A≤‖(⟨x,H+1⟩:ℂ)‖:=by
      have hh:=Complex.re_le_norm (⟨x,H+1⟩:ℂ)
      exact hAq.trans (hx.1.trans hh)
    exact fun h=>Set.disjoint_left.mp hParOut (hUpper _ hFar (by linarith)) h
  have hLocal:∀ w∈closedBall (1:ℂ) ρ,P w∈N→0≤(T (Complex.log w)).im∧(T (Complex.log w)).im≤H:=by
    intro w hw hn
    have hne:w≠1:=fun he=>hNoRootN (he ▸ hn)
    obtain ⟨hFar,hExp⟩:=hLog w hw hne
    have hCoord:coord P (T (Complex.log w))=P w:=by unfold coord;rw [hExp]
    exact ⟨le_of_not_gt (fun h=>Set.disjoint_left.mp hNCur hn (hCoord ▸ hLower _ hFar h)),
      le_of_not_gt (fun h=>Set.disjoint_left.mp hNPar hn (hCoord ▸ hUpper _ hFar h))⟩
  exact actual_hard_copy_shrink_of_source_profiles hd hn hq hJ₀ E hN hNcomp hNconn hNoRootN
    hA hAq hU hUq hH hC hCq hθ hland₀ hland₁ hlandS hCont hInj hNoRoot hStrip hBottom hWake hTop hProf
    hR (half_pos hR) (half_lt_self hR) hρ hρR hρhalf hD hP hPInj hDer hρq hπq hξ hAttach hRight hLocal

end GeneralMultibrot.ActualHardLimbSideTransfer
