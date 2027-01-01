/- The genuine equipotential shortening setup for eventual satellite tails
starting at a fixed physical center after an arbitrary finite renormalization prefix. -/
module
public import GeneralMultibrot.UnboundedActualTailDelay
public import GeneralMultibrot.UnboundedActualShortenStrongSetup
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.UnboundedActualDelayChain
open GeneralMultibrot.UnboundedActualCenterDelayModel GeneralMultibrot.UnboundedActualEq81
open GeneralMultibrot.UnboundedActualTailDelay
namespace GeneralMultibrot.UnboundedActualTailDelay
set_option maxHeartbeats 1800000
/-- A physical tail preserves the center property of its endpoint. -/
theorem Tail.center {d Q p₀ n:ℕ}{c₀ c:ℂ}(h:Tail d Q p₀ c₀ n c):IsCenter d c n:=by
  cases h with
  | base h=>exact h
  | sat _ L _=>exact L.hb

/-- Every physical relative period is at least two, hence a nonbase
endpoint has strictly larger exact period than its fixed starting center. -/
theorem Tail.period_ge {d Q p₀ n:ℕ}{c₀ c:ℂ}(h:Tail d Q p₀ c₀ n c):p₀≤n:=by
  induction h with
  | base _=>exact le_rfl
  | @sat p k a b h L hQ ih=>
    exact ih.trans (Nat.le_mul_of_pos_right p (by have:=L.hk;omega))

theorem Tail.eq_base_of_period_eq {d Q p₀ n:ℕ}{c₀ c:ℂ}(h:Tail d Q p₀ c₀ n c)(he:n=p₀):c=c₀:=by
  cases h with
  | base _=>rfl
  | @sat p k a b h L hQ=>
    have hp:0<p:=L.ha.1
    have hk:2≤k:=L.hk
    have hbase:=h.period_ge
    have hp' : p<p*k := by nlinarith [Nat.mul_le_mul_left p hk]
    omega

theorem Tail.last_link {d Q p₀ n:ℕ}{c₀ c:ℂ}(h:Tail d Q p₀ c₀ n c)(hn:p₀<n):
    ∃p k:ℕ,∃a:ℂ,n=p*k∧Tail d Q p₀ c₀ p a∧Link d p k a c∧k≤Q:=by
  cases h with
  | base _=>exact (lt_irrefl _ hn).elim
  | @sat p k a b h L hQ=>exact ⟨p,k,a,rfl,h,L,hQ⟩

theorem actual_tail_eq81_riemann {d p₀:ℕ} (hd:2≤d) {c₀:ℂ}(hc₀:IsCenter d c₀ p₀)
    (E:ExteriorData d) (hE:∀ c,E.chart c=parameterPhi d hd c):
    ∃ C:ℝ,0<C∧∀ Q:ℕ,2≤Q→∀ n:ℕ,∀ c:ℂ,Tail d Q p₀ c₀ n c→
      ∀ (hc:IsCenter d c n) (G:MarkedPhaseFamily d n c),∀ j < n,∀ s:ℝ,
      C*Real.log (Real.log (10*(Q:ℝ)))≤s/n→
      ∃ φ:ℂ→ℂ,DifferentiableOn ℂ φ (ball 0 1)∧InjOn φ (ball 0 1)∧
        φ '' ball 0 1={z:ℂ|greenPotential d c z<level d s}∧φ 0=orbitPoint d c 0 j∧
        0≤Real.log (‖deriv φ 0‖/‖deriv (G.H j) 0‖)∧
        Real.log (‖deriv φ 0‖/‖deriv (G.H j) 0‖)≤(Real.log (10*(Q:ℝ)))^C*level d (s/n):=by
  obtain ⟨B,C,hB,hC,h⟩:=actual_tail_eq81 hd hc₀ E hE
  let D:=max B C
  refine ⟨D,hB.trans_le (le_max_left _ _),?_⟩
  intro Q hQ n c hCh hc G j hj s hs
  obtain ⟨M₀⟩:=exists_data hd hc
  let M:Data d n c:=⟨hd,G,M₀.A'⟩
  have hLLog:0≤Real.log (Real.log (10*(Q:ℝ))):=by linarith [(LL_bounds hQ).1]
  have hL:1≤Real.log (10*(Q:ℝ)):=by
    by_contra! he
    have hQR:(2:ℝ)≤Q:=by exact_mod_cast hQ
    have hLpos:0<Real.log (10*(Q:ℝ)):=Real.log_pos (by linarith)
    linarith [Real.log_neg hLpos he,(LL_bounds hQ).1]
  have hDep:B*Real.log (Real.log (10*(Q:ℝ)))≤s/n:=
    (mul_le_mul_of_nonneg_right (le_max_left B C) hLLog).trans hs
  have hh:=h Q hQ n c hCh hc M j hj s hDep
  refine ⟨(M.A s j).φ,(M.A s j).φd,(M.A s j).φb.injOn,(M.A s j).φb.image_eq,
    (M.A s j).φ0,M.ups_nonneg hd hc s hj,hh.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL (le_max_right B C)) (level_pos hd _).le

end GeneralMultibrot.UnboundedActualTailDelay

namespace GeneralMultibrot.UnboundedShorten
set_option maxHeartbeats 1800000
theorem actual_tail_shorten_setup {d p₀:ℕ}(hd:2≤d){c₀:ℂ}(hc₀:IsCenter d c₀ p₀)
    (E:ExteriorData d)(hE:∀ c,E.chart c=parameterPhi d hd c)
    (C₀:ℝ)(hC₀:1≤C₀):
    ∃ B₀:ℝ,2≤B₀ ∧ ∀ Q:ℕ,2≤Q→∀ n:ℕ,∀ c:ℂ,Tail d Q p₀ c₀ n c→
      ∀ (hc:IsCenter d c n)(G:MarkedPhaseFamily d n c),
      ∀ K:ℝ,2≤K→∀ τ:ℕ,
      B₀*(Real.log (2*K)+Real.log (Real.log (10*(Q:ℝ))))≤τ→
      ∃ s δ ε₁ ε₂:ℝ,∃ g:ℕ→ℂ→ℂ,
        PhysicalSetup d n c G τ K C₀ s δ ε₁ ε₂ g := by
  obtain ⟨C,hC,hEq81⟩:=actual_tail_eq81_riemann hd hc₀ E hE
  obtain ⟨B₀,hB₀,hNum⟩:=general_degree_setup_numbers C₀ C hC₀ hC
  refine ⟨B₀,hB₀,?_⟩
  intro Q hQ n c hChain hc G K hK τ hτ
  let L:=Real.log (10*(Q:ℝ))
  have hL1:1≤Real.log L:=(LL_bounds hQ).1
  have hQR:(2:ℝ)≤Q:=by exact_mod_cast hQ
  have hL0:0<L:=Real.log_pos (by linarith)
  have hn:0<n:=hc.1
  obtain ⟨s,δ,ε₁,ε₂,hτ1,hs,hDep,hδ,he1,he12,he2,hSmall,hGreen,hb,h1,h2⟩:=
    hNum d n hd hn L K τ hL0 hL1 hK hτ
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
  exact ⟨s,δ,ε₁,ε₂,g,hτ1,(by linarith),hC₀,hg,he1,he12,he2,hSmall,hGreen,hb,h1,h2⟩


theorem actual_tail_shorten_setup_strong {d p₀:ℕ}(hd:2≤d){c₀:ℂ}(hc₀:IsCenter d c₀ p₀)
    (E:ExteriorData d)(hE:∀ c,E.chart c=parameterPhi d hd c)
    (C₀:ℝ)(hC₀:1≤C₀):
    ∃ B₀:ℝ,2≤B₀ ∧ ∀ Q:ℕ,2≤Q→∀ n:ℕ,∀ c:ℂ,Tail d Q p₀ c₀ n c→
      ∀ (hc:IsCenter d c n)(G:MarkedPhaseFamily d n c),
      ∀ K:ℝ,2≤K→∀ τ:ℕ,
      B₀*(Real.log (2*K)+Real.log (Real.log (10*(Q:ℝ))))≤τ→
      ∃ s δ ε₁ ε₂:ℝ,∃ g:ℕ→ℂ→ℂ,
        StrongPhysicalSetup d n c G τ K C₀ s δ ε₁ ε₂ g := by
  obtain ⟨C,hC,hEq81⟩:=actual_tail_eq81_riemann hd hc₀ E hE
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
