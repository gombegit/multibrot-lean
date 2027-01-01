/- True physical periodic Fatou-boundary marks move continuously
with the actual internal circle label throughout the hyperbolic
component, including its superattracting center. This is proved
from local inverse trapping, not a boundary-motion assumption. -/
module
public import GeneralMultibrot.UnboundedActualFamilyAccessData
public import GeneralMultibrot.UnboundedSiblingMovingAccessStability
public import GeneralMultibrot.RepellingRayStability
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.CriticalValueBlaschkeMotion
open UnboundedSiblingMovingAccess RepellingRayStability
open FatouComponentCover
set_option maxHeartbeats 3500000

theorem Family.actual_continuous_internal_mark {d p q:ℕ} (hd:2≤d) (hp:0<p) (hq:0<q)
    {H:Set ℂ}(F:Family d p H){X:Type*}[TopologicalSpace X]
    (C:X→H) (hC:Continuous C) (b:X→ℂ) (hb:Continuous b)
    (hBN:∀ x,‖b x‖=1)
    (hFix:∀ x,(F.returnMap (C x))^[q] (b x)=b x):
    ∃ D:X→Access, Continuous (fun x=>(D x).z) ∧
      ∀ x,(D x).b=b x ∧ (D x).G=(F.returnMap (C x))^[q] ∧
        (D x).ψ=(F.G (C x)).ψ ∧ (D x).physical=(criticalIter d (C x:ℂ))^[p*q] ∧
        (D x).physical (D x).z=(D x).z ∧
        1<‖cycleMultiplier d (C x:ℂ) (D x).z (p*q)‖ ∧
        deriv (D x).G (D x).b=((D x).β:ℂ) ∧
        (D x).z∈closure (fatouComponent d (C x) (C x)) ∧
        (D x).z∉fatouComponent d (C x) (C x) := by
  classical
  have hEx(x:X):= F.exists_access hd hp hq (C x) (hBN x) (hFix x)
  choose D hD using hEx
  refine ⟨D,?_,hD⟩
  have hDb(x:X):(D x).b=b x:=(hD x).1
  have hDG(x:X):(D x).G=(F.returnMap (C x))^[q]:=(hD x).2.1
  have hDψ(x:X):(D x).ψ=(F.G (C x)).ψ:=(hD x).2.2.1
  have hDP(x:X):(D x).physical=(criticalIter d (C x:ℂ))^[p*q]:=(hD x).2.2.2.1
  have hDfix(x:X):(D x).physical (D x).z=(D x).z:=(hD x).2.2.2.2.1
  have hDrep(x:X):1<‖cycleMultiplier d (C x:ℂ) (D x).z (p*q)‖:=(hD x).2.2.2.2.2.1
  have hDder(x:X):deriv (D x).G (D x).b=((D x).β:ℂ):=(hD x).2.2.2.2.2.2.1
  apply continuous_iff_continuousAt.2
  intro x₀
  let s₀:=C x₀
  let b₀:=b x₀
  let z₀:=(D x₀).z
  have hZfix:orbitPoint d (s₀:ℂ) z₀ (p*q)=z₀:=by
    have h:=hDfix x₀
    rw [hDP] at h
    exact h
  have hZrep:1<‖cycleMultiplier d (s₀:ℂ) z₀ (p*q)‖:=hDrep x₀
  have hne:cycleMultiplier d (s₀:ℂ) z₀ (p*q)≠1:=by intro he;rw [he,norm_one] at hZrep;linarith
  obtain ⟨Z,hZ0,hZA,hZper⟩:=exists_analytic_periodic_branch hZfix hne
  obtain ⟨Lphys,hLphys,εphys,hεphys,Rphys,hRphys,hPhys⟩:=
    uniform_repelling_expansion hZrep hZA.continuousAt hZ0 hZper
  have hCT:Tendsto C (𝓝 x₀) (𝓝 s₀):=hC.continuousAt.tendsto
  have hCT':Tendsto (fun x:X=>(C x:ℂ)) (𝓝 x₀) (𝓝 (s₀:ℂ)):=
    continuous_subtype_val.continuousAt.tendsto.comp hCT
  have hZT:Tendsto (fun x:X=>Z (C x)) (𝓝 x₀) (𝓝 z₀):=by
    simpa only [Function.comp_def,hZ0] using hZA.continuousAt.tendsto.comp hCT'
  have hPhysEv:∀ᶠ x in 𝓝 x₀,∀ w∈closedBall (Z (C x)) Rphys,
      Lphys*dist w (Z (C x))≤dist ((D x).physical w) (Z (C x)):=by
    filter_upwards [hCT'.eventually (ball_mem_nhds _ hεphys)] with x hx w hw
    rw [hDP,dist_eq_norm,dist_eq_norm]
    exact hPhys (C x) hx w hw
  let δ:=((D x₀).β-1)/2
  have hδ:0<δ:=by dsimp [δ];linarith [(D x₀).βgt]
  have hδ':1<(D x₀).β-δ:=by dsimp [δ];linarith [(D x₀).βgt]
  obtain ⟨hBC,hDC,hEv⟩:=F.iterate_joint_local hd s₀ (hBN x₀) q
  have hβEq:F.iterateDer s₀ b₀ q=((D x₀).β:ℂ):=by
    rw [←hDder x₀,hDG,hDb]
    exact hEv.self_of_nhds.1.deriv.symm
  have hClose:∀ᶠ y in 𝓝 (s₀,b₀),‖F.iterateDer y.1 y.2 q-((D x₀).β:ℂ)‖<δ:=by
    have ht:Tendsto (fun y:H × ℂ=>F.iterateDer y.1 y.2 q) (𝓝 (s₀,b₀)) (𝓝 ((D x₀).β:ℂ)):=by
      have ht':Tendsto (fun y:H × ℂ=>F.iterateDer y.1 y.2 q) (𝓝 (s₀,b₀)) (𝓝 (F.iterateDer s₀ b₀ q)):=hDC.tendsto
      rwa [hβEq] at ht'
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.1 ht δ hδ
  obtain ⟨r,hr,hLocal⟩:=Metric.eventually_nhds_iff_ball.1 (hEv.and hClose)
  let R:=r/4
  have hR:0<R:=by dsimp [R];positivity
  have hbT:Tendsto b (𝓝 x₀) (𝓝 b₀):=hb.continuousAt.tendsto
  have hNear:∀ᶠ x in 𝓝 x₀,DifferentiableOn ℂ (D x).G (ball (D x).b R) ∧
      (∀ w∈ball (D x).b R,‖deriv (D x).G w-((D x₀).β:ℂ)‖≤δ) ∧
      (∀ w∈ball (D x).b R,(D x).G w∈ball (0:ℂ) 1→w∈ball 0 1):=by
    filter_upwards [hCT.eventually (ball_mem_nhds _ (show 0<r/2 by positivity)),
      hbT.eventually (ball_mem_nhds _ (show 0<r/4 by positivity))] with x hx1 hx2
    have hW(w:ℂ)(hw:w∈ball (D x).b R):(C x,w)∈ball (s₀,b₀) r:=by
      rw [hDb] at hw
      have hh:=dist_triangle w (b x) b₀
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨by linarith [mem_ball.1 hx1],by dsimp [R] at hw;linarith [mem_ball.1 hw,mem_ball.1 hx2]⟩
    refine ⟨?_,?_,?_⟩
    · intro w hw
      rw [hDG]
      exact (hLocal _ (hW w hw)).1.1.differentiableAt.differentiableWithinAt
    · intro w hw
      rw [hDG,(hLocal _ (hW w hw)).1.1.deriv]
      exact (hLocal _ (hW w hw)).2.le
    · intro w hw hInside
      rw [hDG,mem_ball_zero_iff] at hInside
      apply mem_ball_zero_iff.2
      by_contra! he
      rcases eq_or_lt_of_le he with hEq|hGt
      · rw [F.circle_iterate (C x) hEq.symm q] at hInside;linarith
      · exact (not_lt_of_ge ((hLocal _ (hW w hw)).1.2 hGt).le) hInside
  have hGval(w:ℂ)(hw:w∈ball 0 1):
      Tendsto (fun x=>(D x).G w) (𝓝 x₀) (𝓝 ((D x₀).G w)):=by
    simpa only [hDG,Function.comp_def] using (F.disk_iterate_eval_continuous hd q hw).continuousAt.tendsto.comp hCT
  have hChart:TendstoLocallyUniformlyOn (fun x=>(D x).ψ) (D x₀).ψ (𝓝 x₀) (ball 0 1):=by
    have hM: TendstoLocallyUniformlyOn (fun s=>(F.G s).ψ) (F.G s₀).ψ (𝓝 s₀) (ball 0 1):=(F.chart_motion hd s₀).1
    intro U hU x hx
    obtain ⟨S,hS,hOn⟩:=hM U hU x hx
    refine ⟨S,hS,?_⟩
    simpa only [hDψ] using hCT.eventually hOn
  have hbT':Tendsto (fun x=>(D x).b) (𝓝 x₀) (𝓝 (D x₀).b):=by simpa only [hDb] using hbT
  have hEq:=moving_access_stable D (D x₀) hbT' hZT hGval hChart hR hδ' hNear hRphys hLphys hPhysEv
  exact hZT.congr' (hEq.mono fun x hx=>hx.symm)

end GeneralMultibrot.CriticalValueBlaschkeMotion
