/- Uniform QC straightening of actual noncollapsed analytic disk
embeddings in a fixed strict frame. Local reference tubing plus
a genuine Montel/Hurwitz argument gives one K for the entire
family, not just one bound per period or parameter. -/
module
public import GeneralMultibrot.ActualGRUniformSewnStraightening
public import GeneralMultibrot.ActualPrimitiveFrameNormalFamily
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualGRUniformSewnStraightening
open GeneralMultibrot.RayNormalFamily GeneralMultibrot.LittleCycleNoLimit
open GeneralMultibrot.QCPowerInvariantHolomorphy
namespace GeneralMultibrot.ActualPrimitiveUniformAnalyticSew
set_option maxHeartbeats 2800000

/-- A genuine bounded analytic disk family with a uniform positive
derivative at its center is sequentially compact in univalent
holomorphic functions (along any ultrafilter). -/
theorem actual_bounded_univalent_disk_limit {ι:Type*}(l:Ultrafilter ι)
    {f:ι→ℂ→ℂ}{r b B:ℝ}(hr:0<r)(hb:0<b)
    (hf:∀ᶠ j in l,DifferentiableOn ℂ (f j) (ball (0:ℂ) r)∧
      InjOn (f j) (ball (0:ℂ) r)∧(∀z∈ball (0:ℂ) r,‖f j z‖≤B)∧b≤‖deriv (f j) 0‖):
    ∃g:ℂ→ℂ,DifferentiableOn ℂ g (ball (0:ℂ) r)∧InjOn g (ball (0:ℂ) r)∧
      TendstoLocallyUniformlyOn f g l (ball (0:ℂ) r)∧∀z∈ball (0:ℂ) r,‖g z‖≤B:=by
  let D:=ball (0:ℂ) r
  have hD0:(0:ℂ)∈D:=mem_ball_self hr
  obtain ⟨g,gd,hConv⟩:=montel (𝒰:=l) (F:=f) (U:=D) isOpen_ball (by
    intro z hz
    obtain ⟨a,ha,hsub⟩:=Metric.isOpen_iff.1 isOpen_ball z hz
    exact ⟨a,ha,B,hf.mono fun j hj=>⟨hj.1.mono hsub,fun w hw=>hj.2.2.1 w (hsub hw)⟩⟩)
  have hDer: Tendsto (fun j=>deriv (f j) 0) l (𝓝 (deriv g 0)):=
    (hConv.deriv (hf.mono fun _ hj=>hj.1) isOpen_ball).tendsto_at hD0
  have hLower:b≤‖deriv g 0‖:=le_of_tendsto_of_tendsto tendsto_const_nhds hDer.norm
    (hf.mono fun _ hj=>hj.2.2.2)
  have hNC:NonconstantOn g D:=by
    rintro ⟨a,ha⟩
    have he:g=ᶠ[𝓝 (0:ℂ)](fun _=>a):=Filter.eventually_of_mem (isOpen_ball.mem_nhds hD0) ha
    have hz:deriv g 0=0:=by rw [he.deriv_eq,deriv_const]
    rw [hz,norm_zero] at hLower;linarith
  have hInj:InjOn g D:=by
    intro x hx y hy he
    by_contra hxy
    obtain ⟨s,hs,hsub⟩:=Metric.isOpen_iff.1 (isOpen_ball.sdiff isClosed_singleton) y
      (show y∈D\{x} from ⟨hy,Ne.symm hxy⟩)
    have hsubD:ball y s⊆D:=fun w hw=>(hsub hw).1
    rcases hurwitz_ne isOpen_ball (convex_ball _ _).isPreconnected (hConv.mono hsubD) (gd.mono hsubD)
      (hConv.tendsto_at hx) (by
        intro w hw
        obtain ⟨a,ha,hWs⟩:=Metric.isOpen_iff.1 isOpen_ball w hw
        refine ⟨a,ha,hf.mono fun j hj=>⟨hj.1.mono (hWs.trans hsubD),?_⟩⟩
        intro u hu e
        exact (hsub (hWs hu)).2 (hj.2.1 (hsubD (hWs hu)) hx e)) with hn | hc
    · exact hn y (mem_ball_self hs) he.symm
    · exact nonconstant_restrict isOpen_ball (convex_ball _ _).isPreconnected gd hNC isOpen_ball
        ⟨y,mem_ball_self hs⟩ hsubD ⟨g x,hc⟩
  exact ⟨g,gd,hInj,hConv,fun z hz=>le_of_tendsto (hConv.tendsto_at hz).norm
    (hf.mono fun j hj=>hj.2.2.1 z hz)⟩

/-- A single uniform QC bound for all actual noncollapsed framed
embeddings in a fixed compact collar geometry. The entire degree-d
straightening with true Green collar and hybrid zero coefficient
is obtained; no fixed external reference embedding is required. -/
theorem actual_uniform_analytic_sew {d:ℕ}(hd:2≤d)
    {s r ρ₀ ρ η δ:ℝ}(hη:0<η)(hs:s∈Ioo (0:ℝ) 1)(hr:1<r)
    (hρ₀:0≤ρ₀)(hρ₀ρ:ρ₀<ρ)(hρs:ρ<s^d)(hδ:0<δ):
    ∃Δ:ℝ,1≤Δ∧∀m:ℂ→ℂ,DifferentiableOn ℂ m (ball (0:ℂ) r)→
      InjOn m (ball (0:ℂ) r)→(∀z∈ball (0:ℂ) r,‖m z‖≤ρ₀)→δ≤‖deriv m 0‖→
      ∀ω:ℂ,‖ω‖=1→
      ∃ H E S:ℂ≃ₜℂ,∃ bE:NoWanderingDomains.BeltramiCoeff,∃ c α:ℂ,
        NoWanderingDomains.IsQCAnalytic E bE ∧ bE.K≤Δ ∧ α≠0 ∧
        (∀z:ℂ,S z=α*(E z-E (m 0))) ∧ S (m 0)=0 ∧
        (∀z∈closedBall (0:ℂ) 1,qcPower d H (m z)=ω*((s:ℂ)*z)^d) ∧
        (∀z:ℂ,S (qcPower d H z)=criticalIter d c (S z)) ∧
        (∀z:ℂ,(∀j:ℕ,(qcPower d H)^[j] z∈m '' ball 0 1)→bE.μ z=0) ∧
        {w|greenPotential d c w<η}⊆S '' (m '' ball 0 1):=by
  classical
  let Good(Δ:ℝ)(m:ℂ→ℂ)(ω:ℂ):Prop:=
      ∃ H E S:ℂ≃ₜℂ,∃ bE:NoWanderingDomains.BeltramiCoeff,∃ c α:ℂ,
        NoWanderingDomains.IsQCAnalytic E bE ∧ bE.K≤Δ ∧ α≠0 ∧
        (∀z:ℂ,S z=α*(E z-E (m 0))) ∧ S (m 0)=0 ∧
        (∀z∈closedBall (0:ℂ) 1,qcPower d H (m z)=ω*((s:ℂ)*z)^d) ∧
        (∀z:ℂ,S (qcPower d H z)=criticalIter d c (S z)) ∧
        (∀z:ℂ,(∀j:ℕ,(qcPower d H)^[j] z∈m '' ball 0 1)→bE.μ z=0) ∧
        {w|greenPotential d c w<η}⊆S '' (m '' ball 0 1)
  change ∃Δ:ℝ,1≤Δ∧∀m:ℂ→ℂ,DifferentiableOn ℂ m (ball (0:ℂ) r)→
      InjOn m (ball (0:ℂ) r)→(∀z∈ball (0:ℂ) r,‖m z‖≤ρ₀)→δ≤‖deriv m 0‖→
      ∀ω:ℂ,‖ω‖=1→Good Δ m ω
  by_contra! hn
  have hBad(j:ℕ):∃m:ℂ→ℂ, DifferentiableOn ℂ m (ball (0:ℂ) r)∧
      InjOn m (ball (0:ℂ) r)∧(∀z∈ball (0:ℂ) r,‖m z‖≤ρ₀)∧δ≤‖deriv m 0‖∧
      ∃ω:ℂ,‖ω‖=1∧¬Good ((j:ℝ)+1) m ω:=hn ((j:ℝ)+1) (by linarith [Nat.cast_nonneg (α:=ℝ) j])
  choose m hm him hbm hδm ω hω hBad' using hBad
  let l:Ultrafilter ℕ:=Ultrafilter.of atTop
  have hl:(l:Filter ℕ)≤atTop:=Ultrafilter.of_le atTop
  obtain ⟨m₀,m₀d,m₀i,hConv,hB⟩:=actual_bounded_univalent_disk_limit l (by linarith) hδ
    (Filter.Eventually.of_forall fun j=>⟨hm j,him j,hbm j,hδm j⟩)
  have hm₀:MapsTo m₀ (ball (0:ℂ) r) (ball 0 ρ):=fun z hz=>mem_ball_zero_iff.2 ((hB z hz).trans_lt hρ₀ρ)
  obtain ⟨r₁,hr₁,ε,hε,Δ,hΔ,hSew⟩:=actual_uniform_sewn_straightening hd hη hs hr
    (hρ₀.trans_lt hρ₀ρ) hρs m₀d m₀i hm₀
  have hsub:closedBall (0:ℂ) r₁⊆ball 0 r:=closedBall_subset_ball hr₁.2
  have hUni:= (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hConv _ hsub (isCompact_closedBall _ _)
  have hDuni:= (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1
    (hConv.deriv (Filter.Eventually.of_forall hm) isOpen_ball) _ hsub (isCompact_closedBall _ _)
  obtain ⟨N,hN⟩:=exists_nat_gt Δ
  have hEventually:∀ᶠ j:ℕ in l,Δ≤(j:ℝ)+1:=by
    filter_upwards [(eventually_ge_atTop N).filter_mono hl] with j hj
    have hNat:(N:ℝ)≤j:=by exact_mod_cast hj
    linarith
  obtain ⟨j,⟨hj,hj'⟩,hJ⟩:=(((Metric.tendstoUniformlyOn_iff.1 hUni) ε hε).and
    ((Metric.tendstoUniformlyOn_iff.1 hDuni) ε hε) |>.and hEventually).exists
  have hmapj:MapsTo (m j) (ball (0:ℂ) r) (ball 0 ρ):=fun z hz=>mem_ball_zero_iff.2 ((hbm j z hz).trans_lt hρ₀ρ)
  obtain ⟨H,E,S,b,c,α,hE,hK,hRest⟩:=hSew (m j) (hm j) (him j) hmapj (fun w hw=>by
    have h1:=hj w hw
    have h2:=hj' w hw
    rw [dist_comm,dist_eq_norm] at h1 h2
    exact ⟨h1.le,h2.le⟩) (ω j) (hω j)
  exact hBad' j ⟨H,E,S,b,c,α,hE,hK.trans hJ,hRest⟩

end GeneralMultibrot.ActualPrimitiveUniformAnalyticSew
