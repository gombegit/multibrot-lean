/- A controlled analytic disk embedding creates the true RAW
physical component for every nearby parameter, before the
critical orbit is assumed trapped or little fill connected. -/
module
public import GeneralMultibrot.ActualGRLocalReturnShrink
public import GeneralMultibrot.ActualLittleFillCanonicalEquality
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualReturnAnalyticCollars GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualLittleFillCanonicalEquality GeneralMultibrot.ActualGRLocalReturnShrink
namespace GeneralMultibrot.ActualPrimitiveRawMovingReturn
set_option maxHeartbeats 1500000

/-- Exact raw moving proper return with literal domains and
noncritical skip. No connectedness of its filled set assumed. -/
theorem actual_raw_moving_physical_return {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {c : ℂ}
    {V₀ : Set ℂ} (hVo : IsOpen V₀)
    (D : DiskCoordinates V₀ (orbitPoint d c 0 n))
    {m : ℂ → ℂ} {r ρ s : ℝ} (hr : 1 < r)
    (hρ : 0 < ρ) (hs : 0 < s) (hs1 : s < 1) (hρs : ρ < s^d)
    {ω : ℂ} (hω : ‖ω‖=1)
    (hm : DifferentiableOn ℂ m (ball (0:ℂ) r))
    (hi : InjOn m (ball (0:ℂ) r))
    (hmap : MapsTo m (ball (0:ℂ) r) (ball 0 ρ))
    (hm0 : D.φ (m 0)=0)
    (hPow : ∀ w ∈ closedBall (0:ℂ) 1,
      orbitPoint d c (D.φ (m w)) n=D.φ (ω*((s:ℂ)*w)^d))
    (hSkip : ∀ w∈ball (0:ℂ) 1,∀ j : ℕ,0 < j → j < n → orbitPoint d c (D.φ (m w)) j ≠ 0)
    :
    ∃L:LittleReturn d c n,
      L.U=(D.φ ∘ m) ''ball 0 1∧L.V=D.φ ''ball 0 (s^d)∧
      (0:ℂ)∈L.U∧
      L.U=connectedComponentIn (((criticalIter d c)^[n])⁻¹' L.V) 0∧
      IsPreconnected L.V∧Bornology.IsBounded L.V∧IsPreconnected L.Vᶜ∧
      (∀z∈L.U,∀j:ℕ,0<j→j<n→(criticalIter d c)^[j] z≠0):=by
  let f:ℂ→ℂ:=(criticalIter d c)^[n]
  let ψ:ℂ→ℂ:=D.φ ∘ m
  let U:Set ℂ:=ψ '' ball 0 1
  let V:Set ℂ:=D.φ '' ball 0 (s^d)
  have hsD:s^d∈Ioo (0:ℝ) 1:=⟨pow_pos hs _,pow_lt_one₀ hs.le hs1 (by omega:d≠0)⟩
  have hρ1:ρ<1:=hρs.trans hsD.2
  have hψMap:MapsTo m (ball (0:ℂ) r) (ball 0 1):=fun w hw=>ball_subset_ball hρ1.le (hmap hw)
  have hψd:DifferentiableOn ℂ ψ (ball 0 r):=D.φd.comp hm hψMap
  have hψi:InjOn ψ (ball 0 r):=D.φb.injOn.comp hi hψMap
  have hSub:closedBall (0:ℂ) 1⊆ball 0 r:=closedBall_subset_ball hr
  have hψCont:ContinuousOn ψ (closedBall (0:ℂ) 1):=hψd.continuousOn.mono hSub
  have hUo:IsOpen U:=TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
    (hψd.mono (ball_subset_ball hr.le)) (hψi.mono (ball_subset_ball hr.le))
  have hUc:IsPreconnected U:=(convex_ball (0:ℂ) 1).isPreconnected.image _ (hψCont.mono ball_subset_closedBall)
  have hUcl:closure U=ψ '' closedBall 0 1:=by
    have h:=TauCeti.image_closure_eq_closure_image (F:=ψ) (U:=ball (0:ℂ) 1) isBounded_ball
      (by rw [closure_ball _ one_ne_zero];exact hψCont) (fun _ _=>rfl)
    rw [closure_ball _ one_ne_zero] at h
    exact h.symm
  have hUcomp:IsCompact (closure U):=hUcl.symm ▸ (isCompact_closedBall _ _).image_of_continuousOn hψCont
  have hUfr:frontier U=ψ '' sphere (0:ℂ) 1:=by
    have h:=TauCeti.image_frontier_eq_frontier_image (F:=ψ) isOpen_ball isBounded_ball
      (hψd.mono (ball_subset_ball hr.le)) (hψi.mono (ball_subset_ball hr.le))
      (by rw [closure_ball _ one_ne_zero];exact hψCont) (fun _ _=>rfl)
    rw [frontier_ball _ one_ne_zero] at h
    exact h.symm
  obtain ⟨hV'o,hV'c,hV'comp,hV'cl,hV'V,hV'fr,hV'J,hV'd⟩:=actual_analytic_subdisk D hsD
  have hUV:closure U⊆V:=by
    rw [hUcl]
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨m w,ball_subset_ball hρs.le (hmap (hSub hw)),rfl⟩
  have hMap:MapsTo f U V:=by
    rintro _ ⟨w,hw,rfl⟩
    refine ⟨ω*((s:ℂ)*w)^d,?_,(hPow w (ball_subset_closedBall hw)).symm⟩
    rw [mem_ball_zero_iff,norm_mul,hω,one_mul,norm_pow,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le]
    apply pow_lt_pow_left₀ _ (by positivity) (by omega:d≠0)
    nlinarith [mem_ball_zero_iff.1 hw]
  have hFront : ∀ z∈frontier U, f z∉V:=by
    rw [hUfr]
    rintro z ⟨w,hw,rfl⟩
    intro hF
    have hF' : f (ψ w)=D.φ (ω*((s:ℂ)*w)^d):=hPow w (sphere_subset_closedBall hw)
    obtain ⟨v,hv,hvF⟩:=hF
    have hsph:ω*((s:ℂ)*w)^d∈sphere (0:ℂ) (s^d):=by
      rw [mem_sphere_zero_iff_norm,norm_mul,hω,one_mul,norm_pow,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le,
        mem_sphere_zero_iff_norm.1 hw,mul_one]
    have he:v=ω*((s:ℂ)*w)^d:=D.φb.injOn (ball_subset_ball hsD.2.le hv)
      (closedBall_subset_ball hsD.2 (sphere_subset_closedBall hsph)) (hvF.trans hF')
    have hlt := mem_ball_zero_iff.1 hv
    rw [he,mem_sphere_zero_iff_norm.1 hsph] at hlt
    exact (lt_irrefl _ hlt)
  have h0U:(0:ℂ)∈U:=⟨0,mem_ball_self one_pos,hm0⟩
  have hUeq:U=connectedComponentIn (f⁻¹' V) 0:=by
    refine subset_antisymm (hUc.subset_connectedComponentIn h0U hMap) ?_
    have h0F:0∈f⁻¹' V:=hMap h0U
    apply isPreconnected_connectedComponentIn.subset_of_disjoint_frontier
    · exact disjoint_left.2 (fun z hz hfr=>hFront z hfr (show z∈f⁻¹' V from connectedComponentIn_subset (f⁻¹' V) 0 hz))
    · exact ⟨0,mem_connectedComponentIn h0F,h0U⟩
  have hSkip' : ∀ z∈U, ∀ j : ℕ,0<j → j<n → (criticalIter d c)^[j] z≠0:=by
    rintro z ⟨w,hw,rfl⟩
    exact hSkip w hw
  have hnCrit : ∀ z∈U,z≠0→deriv f z≠0:=by
    intro z hz hz0 he
    change deriv ((criticalIter d c)^[n]) z=0 at he
    rw [deriv_iterate_eq_cycleMultiplier] at he
    obtain ⟨j,hj,hj0⟩ := (cycleMultiplier_eq_zero_iff hd c z n).1 he
    by_cases h:j=0
    · subst j
      exact hz0 (by simpa [orbitPoint] using hj0)
    · exact hSkip' z hz j (Nat.pos_of_ne_zero h) hj hj0
  let L:LittleReturn d c n:=⟨U,V,hUo,hV'o,hUcomp,hUV,hMap,hFront,hnCrit⟩
  have hVf:IsPreconnected Vᶜ:=TauCeti.isPreconnected_compl_of_isPreconnected_frontier hV'o hV'J.isConnected.isPreconnected
  have hVb:Bornology.IsBounded V:=hV'comp.isBounded.subset subset_closure
  exact ⟨L,rfl,rfl,h0U,hUeq,hV'c,hVb,hVf,hSkip'⟩
end GeneralMultibrot.ActualPrimitiveRawMovingReturn
