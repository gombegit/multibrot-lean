/- A genuine analytic inward access supplies one compact initial
inverse segment strictly inside its physical repelling neighborhood.
The endpoint relation is exact, not a radial approximation. -/
module
public import GeneralMultibrot.UnboundedSiblingInverseAccessLimit
public import GeneralMultibrot.UnboundedSiblingLocalDiskInverse
public import GeneralMultibrot.UnboundedSiblingPhysicalPathTrap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedSiblingMovingAccess
set_option maxHeartbeats 2000000

structure Access where
  G : ℂ→ℂ
  ψ : ℂ→ℂ
  physical : ℂ→ℂ
  b : ℂ
  z : ℂ
  β : ℝ
  L : ℂ→ℂ
  bnorm : ‖b‖=1
  fix : G b=b
  βgt : 1<β
  LA : AnalyticAt ℂ L 0
  L0 : L 0=b
  LD : deriv L 0≠0
  lin : ∀ᶠ w:ℂ in 𝓝 0,G (L w)=L ((β:ℂ)*w)
  sign : ∀ᶠ w:ℂ in 𝓝 0,‖L w‖<1↔w.im<0
  holo : DifferentiableOn ℂ ψ (ball 0 1)
  bound : ∃ B:ℝ,∀ w∈ball (0:ℂ) 1,‖ψ w‖≤B
  semi : ∀ w∈ball (0:ℂ) 1,physical (ψ w)=ψ (G w)
  land : Tendsto (fun t:ℝ=>ψ (L (-I*(t:ℂ)))) (𝓝[>] (0:ℝ)) (𝓝 z)

theorem Access.seed (D:Access) {r R:ℝ} (hr:0<r) (hR:0<R):
    ∃ γ:ℝ→ℂ,ContinuousOn γ (Icc 0 1) ∧
      (∀ u∈Icc (0:ℝ) 1,γ u∈ball D.b (r/4)∩ball 0 1) ∧
      D.G (γ 1)=γ 0 ∧
      ∀ u∈Icc (0:ℝ) 1,dist (D.ψ (γ u)) D.z<R/4 := by
  have hβ0:0<D.β:=zero_lt_one.trans D.βgt
  have hLin:ContinuousAt D.L 0:=D.LA.continuousAt
  have hNear:∀ᶠ w:ℂ in 𝓝 0,D.L w∈ball D.b (r/4):=by
    have ht:Tendsto D.L (𝓝 0) (𝓝 D.b):=by simpa [D.L0] using hLin.tendsto
    exact ht.eventually (ball_mem_nhds _ (by positivity))
  obtain ⟨δ,hδ,hδall⟩:=Metric.eventually_nhds_iff_ball.1
    (D.LA.eventually_analyticAt.and (D.lin.and (D.sign.and hNear)))
  have hLandEv:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),dist (D.ψ (D.L (-I*(t:ℂ)))) D.z<R/4:=
    Metric.tendsto_nhds.1 D.land _ (by positivity)
  have hLand':∀ᶠ t:ℝ in 𝓝 0,t∈Ioi (0:ℝ)→dist (D.ψ (D.L (-I*(t:ℂ)))) D.z<R/4:=
    eventually_nhdsWithin_iff.1 hLandEv
  obtain ⟨ε,hε,hεall⟩:=Metric.eventually_nhds_iff_ball.1 hLand' 
  let a:ℝ:=min δ ε/2
  have ha:0<a:=by dsimp [a];positivity
  have haδ:a<δ:=(div_lt_iff₀ (by norm_num : (0:ℝ)<2)).2
    ((min_le_left δ ε).trans_lt (by linarith))
  have haε:a<ε:=(div_lt_iff₀ (by norm_num : (0:ℝ)<2)).2
    ((min_le_right δ ε).trans_lt (by linarith))
  let t:ℝ→ℝ:=fun u=>a*(1-u+u/D.β)
  have hT(u:ℝ)(hu:u∈Icc (0:ℝ) 1):0<t u∧t u≤a:=by
    have hS:0<1-u+u/D.β:=by
      rcases eq_or_lt_of_le hu.2 with he|he
      · rw [he];simp;positivity
      · have h:=div_nonneg hu.1 hβ0.le
        linarith
    have hU:u/D.β≤u:=div_le_self hu.1 D.βgt.le
    exact ⟨mul_pos ha hS,mul_le_of_le_one_right ha.le (by linarith)⟩
  let w:ℝ→ℂ:=fun u=>-I*(t u:ℂ)
  have hw(u:ℝ)(hu:u∈Icc (0:ℝ) 1):w u∈ball 0 δ:=by
    rw [mem_ball_zero_iff]
    dsimp [w]
    rw [norm_mul,norm_neg,norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg (hT u hu).1.le]
    exact (hT u hu).2.trans_lt haδ
  let γ:ℝ→ℂ:=fun u=>D.L (w u)
  have hγ:ContinuousOn γ (Icc 0 1):=
    (show ContinuousOn D.L (ball 0 δ) from fun u hu=>(hδall u hu).1.continuousAt.continuousWithinAt).comp
      (show Continuous w by dsimp [w,t];fun_prop).continuousOn hw
  have hγIn(u:ℝ)(hu:u∈Icc (0:ℝ) 1):γ u∈ball D.b (r/4)∩ball 0 1:=by
    refine ⟨(hδall _ (hw u hu)).2.2.2,mem_ball_zero_iff.2 ((hδall _ (hw u hu)).2.2.1.2 ?_)⟩
    dsimp [w]
    simp [Complex.mul_im]
    exact (hT u hu).1
  have hw1:(D.β:ℂ)*w 1=w 0:=by
    dsimp [w,t]
    push_cast
    field_simp [hβ0.ne']
    ring
  have hEnd:D.G (γ 1)=γ 0:=by
    dsimp [γ]
    rw [(hδall _ (hw 1 (by simp))).2.1,hw1]
  have hPhy(u:ℝ)(hu:u∈Icc (0:ℝ) 1):dist (D.ψ (γ u)) D.z<R/4:=by
    have ht:=hT u hu
    apply hεall (t u) _ ht.1
    rw [mem_ball_zero_iff,Real.norm_of_nonneg ht.1.le]
    exact ht.2.trans_lt haε
  exact ⟨γ,hγ,hγIn,hEnd,hPhy⟩

end GeneralMultibrot.UnboundedSiblingMovingAccess
