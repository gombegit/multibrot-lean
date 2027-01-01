/- Strong actual GMap setup with explicit degree-dependent link budget. -/
module
public import GeneralMultibrot.UnboundedActualShortenSetup
public import GeneralMultibrot.UnboundedShortenStrongNumbers
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.UnboundedActualDelayChain
open GeneralMultibrot.UnboundedActualCenterDelayModel GeneralMultibrot.UnboundedActualEq81
namespace GeneralMultibrot.UnboundedShorten
set_option maxHeartbeats 1600000
structure StrongPhysicalSetup (d n:ℕ)(c:ℂ)(G:MarkedPhaseFamily d n c)
    (τ:ℕ)(K C₀ s δ ε₁ ε₂:ℝ)(g:ℕ→ℂ→ℂ) : Prop extends PhysicalSetup d n c G τ K C₀ s δ ε₁ ε₂ g where
  angle_budget:96*ε₁*(8*K+8*(d:ℝ)*τ+40)+8*ε₁≤ε₂
  loop_budget:96*ε₂*(4*(d:ℝ)*τ+14)≤1/2

theorem actual_shorten_setup_strong {d:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀ c,E.chart c=parameterPhi d hd c)
    (C₀:ℝ)(hC₀:1≤C₀):
    ∃ B₀:ℝ,2≤B₀ ∧ ∀ Q:ℕ,2≤Q→∀ n:ℕ,∀ c:ℂ,Chain d Q n c→
      ∀ (hc:IsCenter d c n)(G:MarkedPhaseFamily d n c),
      ∀ K:ℝ,2≤K→∀ τ:ℕ,
      B₀*(Real.log (2*K)+Real.log (Real.log (10*(Q:ℝ))))≤τ→
      ∃ s δ ε₁ ε₂:ℝ,∃ g:ℕ→ℂ→ℂ,
        StrongPhysicalSetup d n c G τ K C₀ s δ ε₁ ε₂ g := by
  obtain ⟨C,hC,hEq81⟩:=actual_eq81_riemann hd E hE
  obtain ⟨B₀,hB₀,hNum⟩:=strong_degree_setup_numbers d hd C₀ C hC₀ hC
  refine ⟨B₀,hB₀,?_⟩
  intro Q hQ n c hChain hc G K hK τ hτ
  let L:=Real.log (10*(Q:ℝ))
  have hL1:1≤Real.log L:=(LL_bounds hQ).1
  have hQR:(2:ℝ)≤Q:=by exact_mod_cast hQ
  have hL0:0<L:=Real.log_pos (by linarith)
  have hn:0<n:=hc.1
  obtain ⟨s,δ,ε₁,ε₂,hτ1,hs,hDep,hδ,he1,he12,he2,hSmall,hGreen,hb,h1,h2⟩:=
    hNum n hn L K τ hL0 hL1 hK hτ
  have hG:∀ j<n,∃ g:ℂ→ℂ,GMap {z|greenPotential d c z<(d:ℝ)^(-s)}
      (orbitPoint d c 0 j) (G.H j) δ g:=by
    intro j hj
    obtain ⟨φ,hφd,hφi,hφim,hφ0,_,hRatio⟩:=hEq81 Q hQ n c hChain hc G j hj s hDep
    obtain ⟨B,hB⟩:=G.chart j hj.le
    have hBd:DifferentiableOn ℂ (G.H j) (ball 0 1):=hB.symm ▸ B.holo
    have hBi:InjOn (G.H j) (ball 0 1):=hB.symm ▸ B.bijInner.injOn
    have hB0:G.H j 0=orbitPoint d c 0 j:=hB.symm ▸ B.base
    have hBΩ:∀ w:ℂ,‖w‖<1→G.H j w∈{z|greenPotential d c z<(d:ℝ)^(-s)}:=by
      intro w hw
      have hInner:B.H w∈fatouComponent d c ((criticalIter d c)^[j] 0):=
        B.bijInner.mapsTo (mem_ball_zero_iff.2 hw)
      have hm:B.H w∈filledJuliaSet d c:=interior_subset (connectedComponentIn_subset _ _ hInner)
      change greenPotential d c (G.H j w)<(d:ℝ)^(-s)
      rw [hB,greenPotential_zero_of_mem_filled hd hm]
      exact level_pos hd s
    have hRa:Real.log (‖deriv φ 0‖/‖deriv (G.H j) 0‖)≤δ:=by
      rw [hδ]
      simpa [L,level,neg_div] using hRatio
    obtain ⟨g,hg⟩:=exists_gmap hφd hφi hφim hBd hBi hBΩ (hφ0.trans hB0.symm) hRa
    rw [hB0] at hg
    exact ⟨g,hg⟩
  choose! g hg using hG
  have hdR:(2:ℝ)≤d:=by exact_mod_cast hd
  have he2pos:0≤ε₂:=he1.le.trans he12
  have h1':96*ε₁*(8*K+4*τ+30)+8*ε₁≤ε₂:=by
    have hle:8*K+4*τ+30≤8*K+8*(d:ℝ)*τ+40:=by nlinarith [Nat.cast_nonneg (α:=ℝ) τ]
    linarith [mul_le_mul_of_nonneg_left hle (show 0≤96*ε₁ by positivity)]
  have h2':96*ε₂*(4*τ+14)≤1/2:=by
    have hle:4*(τ:ℝ)+14≤4*(d:ℝ)*τ+14:=by nlinarith [Nat.cast_nonneg (α:=ℝ) τ]
    exact (mul_le_mul_of_nonneg_left hle (show 0≤96*ε₂ by positivity)).trans h2
  exact ⟨s,δ,ε₁,ε₂,g,⟨hτ1,(by linarith),hC₀,hg,he1,he12,he2,hSmall,hGreen,hb,h1',h2'⟩,h1,h2⟩

end GeneralMultibrot.UnboundedShorten
