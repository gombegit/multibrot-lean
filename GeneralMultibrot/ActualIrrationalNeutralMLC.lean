/-
Actual local connectivity of every Multibrot set at every parameter
with an irrational neutral cycle. All ingredients (analytic
transversality, actual PLY, actual satellite ray persistence, and
compact-continuum crossing) are verified for d≥2.

Topology adapted from Kaarel Kurik, mandelbrot-mlc, MLC/BdD.lean,
pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0).
The original license is in the accompanying reference checkout.
-/
module
public import GeneralMultibrot.ActualIrrationalNeutralCoordinate
public import GeneralMultibrot.ActualNeutralRepellingSmall

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualIrrationalNeutralCoordinate
open GeneralMultibrot.ActualNeutralRepellingSmall
open GeneralMultibrot.ActualParameterCensus GeneralMultibrot.ContinuumBadSet
open GeneralMultibrot.ActualParameterBoettcher
namespace GeneralMultibrot.ActualIrrationalNeutralMLC
set_option maxHeartbeats 2500000

/-- Genuine local connectivity at every actual irrational-neutral
parameter, including Siegel and Cremer cases without knowing which. -/
theorem actual_irrational_neutral_cik {d n:ℕ} (hd:2≤d) {c₀ z₀:ℂ}
    (hc₀:c₀∈multibrotSet d) (hE:ExactPeriodicPoint d c₀ z₀ n)
    (hu:‖cycleMultiplier d c₀ z₀ n‖=1)
    (hirr:∀k:ℕ,0<k→(cycleMultiplier d c₀ z₀ n)^k≠1):
    Cik (multibrotSet d) c₀:=by
  intro δ hδ
  let lam:=cycleMultiplier d c₀ z₀ n
  have h1:cycleMultiplier d c₀ z₀ n≠1:=by simpa using hirr 1 one_pos
  obtain ⟨ρ₀,hρ₀,Ψ,x,hΨ,hΨ₀,hm,hS⟩:=exists_actual_neutral_multiplier_coordinate hd hE hu h1
  let m:ℂ→ℂ:=fun c=>cycleMultiplier d c (x c) n
  change ContinuousOn Ψ (ball lam ρ₀) at hΨ
  change Ψ lam=c₀ at hΨ₀
  have hl0:lam∈ball lam ρ₀:=mem_ball_self hρ₀
  have hCont:ContinuousAt Ψ lam:=hΨ.continuousAt (isOpen_ball.mem_nhds hl0)
  obtain ⟨r₁,hr₁,hR⟩:=Metric.mem_nhds_iff.mp (hCont.preimage_mem_nhds (by rw [hΨ₀];exact ball_mem_nhds c₀ hδ))
  let ρ:=min ρ₀ r₁
  have hρ:0<ρ:=lt_min hρ₀ hr₁
  have hSub:ball lam ρ⊆ball lam ρ₀:=ball_subset_ball (min_le_left _ _)
  have hSρ:=hS ρ (min_le_left _ _) hρ
  let N:=Ψ '' ball lam ρ
  have hNo:IsOpen N:=hSρ.1
  have hNδ:N⊆ball c₀ δ:=by rintro _ ⟨l,hl,rfl⟩;exact hR (ball_subset_ball (min_le_right _ _) hl)
  have hlρ:lam∈ball lam ρ:=mem_ball_self hρ
  have hcN:c₀∈N:=⟨lam,hlρ,hΨ₀⟩
  have hEN:∀ c∈N,ExactPeriodicPoint d c (x c) n:=hSρ.2.1
  have hXN:∀c∈N,ContinuousAt x c:=hSρ.2.2.1
  have hFixN:∀c∈N,∀ᶠ t in 𝓝 c,orbitPoint d t (x t) n=x t:=hSρ.2.2.2
  have hmΨ:∀l∈ball lam ρ,m (Ψ l)=l:=fun l hl=>hm l (hSub hl)
  have hIn(l:ℂ)(hl:l∈ball lam ρ)(hLe:‖l‖≤1):Ψ l∈multibrotSet d:=by
    have hE':=hEN (Ψ l) (mem_image_of_mem Ψ hl)
    rcases hLe.lt_or_eq with hlt|he
    · exact attracting_mem_multibrotSet hd ⟨n,x (Ψ l),hE'.periodic,by change ‖m (Ψ l)‖<1;rwa [hmΨ l hl]⟩
    · exact neutral_mem_multibrotSet hd ⟨n,x (Ψ l),hE'.periodic,by change ‖m (Ψ l)‖=1;rwa [hmΨ l hl]⟩
  let A:=Ψ '' (ball lam ρ∩closedBall (0:ℂ) 1)
  have hA:IsPreconnected A:=((convex_ball _ _).inter (convex_closedBall _ _)).isPreconnected.image _ (hΨ.mono (inter_subset_left.trans hSub))
  have hAs:A⊆multibrotSet d∩N:=by
    rintro _ ⟨l,⟨hl,hl1⟩,rfl⟩
    exact ⟨hIn l hl (mem_closedBall_zero_iff.1 hl1),mem_image_of_mem Ψ hl⟩
  have hcA:c₀∈A:=⟨lam,⟨hlρ,mem_closedBall_zero_iff.2 hu.le⟩,hΨ₀⟩
  let V:=connectedComponentIn (multibrotSet d∩N) c₀
  have hAV:A⊆V:=hA.subset_connectedComponentIn hcA hAs
  have hmem:∀c∈N,‖m c‖≤1→c∈A:=by
    rintro _ ⟨l,hl,rfl⟩ h
    rw [hmΨ l hl] at h
    exact ⟨l,⟨hl,mem_closedBall_zero_iff.2 h⟩,rfl⟩
  refine ⟨V,fun c hc=>⟨(connectedComponentIn_subset _ _ hc).1,hNδ (connectedComponentIn_subset _ _ hc).2⟩,
    isPreconnected_connectedComponentIn,mem_connectedComponentIn ⟨hc₀,hcN⟩,?_⟩
  obtain ⟨η,hη,hC⟩:=Metric.nhds_basis_closedBall.mem_iff.mp (hNo.mem_nhds hcN)
  have hMConn: IsPreconnected (multibrotSet d):=(actual_parameter_chart_bij_and_connected d hd).2.isPreconnected
  by_cases hout:∃b∈multibrotSet d,η≤dist b c₀
  swap
  · push Not at hout
    have hMN:multibrotSet d⊆multibrotSet d∩N:=fun b hb=>⟨hb,hC (mem_closedBall.2 (hout b hb).le)⟩
    exact mem_of_superset self_mem_nhdsWithin (hMConn.subset_connectedComponentIn hc₀ hMN)
  obtain ⟨b,hbM,hbη⟩:=hout
  obtain ⟨ε,hε,hEps⟩:=Metric.mem_nhds_iff.mp (hCont.preimage_mem_nhds (by rw [hΨ₀];exact ball_mem_nhds c₀ hη))
  obtain ⟨κ,hκ,hSmall⟩:=actual_near_irrational_connected_branch_small hd hE.1 hu hirr hε
  have hm₀:m c₀=lam:=by rw [←hΨ₀];exact hmΨ lam hlρ
  have hMC:ContinuousAt m c₀:=(continuous_cycleMultiplier_joint d n).continuousAt.comp (continuousAt_id.prodMk (hXN c₀ hcN))
  have hNear:∀ᶠ c in 𝓝 c₀,‖m c-lam‖<κ:=by
    have h:=hMC.tendsto
    rw [hm₀] at h
    simpa only [Metric.mem_ball,dist_eq_norm] using h.eventually (ball_mem_nhds lam hκ)
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds hNear,
    nhdsWithin_le_nhds (closedBall_mem_nhds c₀ hη)] with c hcM hcm hcη
  by_cases hc1:‖m c‖≤1
  · exact hAV (hmem c (hC hcη) hc1)
  obtain ⟨K,hKM,_,hKc,hcK,hKη,e,heK,he⟩:=WholeCopy.bump
    (isCompact_multibrotSet_of_two_le hd) hMConn
    (u:=fun z=>dist z c₀) (by fun_prop) hcM hbM (mem_closedBall.1 hcη) hbη
  have hKN:K⊆N:=fun z hz=>hC (mem_closedBall.2 (hKη z hz))
  by_cases hk:∃k∈K,‖m k‖≤1
  · obtain ⟨k,hkK,hk1⟩:=hk
    have hV:=hAV (hmem k (hKN hkK) hk1)
    change c∈connectedComponentIn (multibrotSet d∩N) c₀
    rw [connectedComponentIn_eq hV]
    exact hKc.subset_connectedComponentIn hkK (subset_inter hKM hKN) hcK
  · push Not at hk
    exfalso
    have hE' := hSmall K hKc hKM x
      (fun c hc=>hXN c (hKN hc)) (fun c hc=>hEN c (hKN hc))
      hk (fun c hc=>hFixN c (hKN hc)) ⟨c,hcK,hcm⟩ e heK
    obtain ⟨l,hl,rfl⟩:=hKN heK
    change ‖m (Ψ l)-lam‖<ε at hE'
    rw [hmΨ l hl] at hE'
    have h:=hEps (mem_ball_iff_norm.2 hE')
    exact absurd he (mem_ball.1 h).ne

/-- Actual local connectivity in its standard subtype formulation. -/
theorem actual_irrational_neutral_connectedNeighborhoods {d:ℕ} (hd:2≤d) {c:ℂ}
    (hc:c∈multibrotSet d) (hN:IrrationalNeutral d c):
    ConnectedNeighborhoods (⟨c,hc⟩:multibrotSet d):=by
  obtain ⟨n,z,hE,hu,hirr⟩:=hN
  exact (cik_iff_connectedNeighborhoods _).1 (actual_irrational_neutral_cik hd hc hE hu hirr)

/-- Exact remaining global reduction: LC at the actual repelling
infinite-critical-orbit class alone suffices for LC everywhere. The
countable parabolic/preperiodic exceptions are eliminated
topologically, while irrational neutral points are now proved. -/
theorem actual_multibrot_lc_of_repelling_infinite {d:ℕ} (hd:2≤d)
    (h:∀c:ℂ,∀hc:c∈multibrotSet d,
      c∈GeneralMultibrot.RepellingLandingMotion.RepellingInfinite d→ConnectedNeighborhoods (⟨c,hc⟩:multibrotSet d)):
    LocallyConnectedSpace (multibrotSet d):=by
  exact actual_multibrot_lc_of_remaining_classes hd
    (fun c hN=>actual_irrational_neutral_connectedNeighborhoods hd c.2 hN) (fun c hC=>h c c.2 hC)

end GeneralMultibrot.ActualIrrationalNeutralMLC
