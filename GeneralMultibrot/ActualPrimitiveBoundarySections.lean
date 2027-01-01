/- Two distinct true analytic local periodic sections at a primitive
multiplier-one parabolic point on a simply connected actual
parameter side. Exact square ramification is already checked. -/
module
public import GeneralMultibrot.ActualLocalBranchSwitch
public import GeneralMultibrot.ActualBoundaryPowerSection
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ParabolicMultiplicity
open GeneralMultibrot.LocalPeriodicMultiplier GeneralMultibrot.ActualBoundaryPowerSection
namespace GeneralMultibrot.ActualPrimitiveBoundarySections
set_option maxHeartbeats 2000000

theorem actual_primitive_boundary_sections {d p:ℕ}(hd:2 ≤ d){U:Set ℂ}(hUo:IsOpen U)(hUs:IsSimplyConnected U)
    {r b:ℂ}(hr:r∉U)(hb:ExactPeriodicPoint d r b p)(hμ:cycleMultiplier d r b p=1):
    ∃ε>0,∃X Y:ℂ→ℂ,ContinuousOn X (U∩ball r ε)∧ContinuousOn Y (U∩ball r ε)∧
      Tendsto X (𝓝[U]r) (𝓝 b)∧Tendsto Y (𝓝[U]r) (𝓝 b)∧
      Tendsto (fun c=>cycleMultiplier d c (X c) p) (𝓝[U]r) (𝓝 1)∧
      Tendsto (fun c=>cycleMultiplier d c (Y c) p) (𝓝[U]r) (𝓝 1)∧
      ∀c∈U∩ball r ε,ExactPeriodicPoint d c (X c) p∧ExactPeriodicPoint d c (Y c) p∧X c≠Y c:=by
  obtain ⟨γ,hγ0,hγ,hfix,hOrd⟩:=exists_quadratic_parabolic_parameter_branch hd hb hμ
  have hExact:=exact_period_eventually hb (by rw [←hγ0];exact hγ.continuousAt.tendsto)
    (show Tendsto (id:ℂ→ℂ) (𝓝 b) (𝓝 b) from tendsto_id) hfix
  obtain ⟨ρ,Z,hρ,hZ0,hZd,hZ,hMaps,hInj,hPow⟩:=exists_local_root_chart (f:=fun w=>γ w-r) (k:=2)
    (by norm_num) (hγ.sub analyticAt_const) (by simpa using hOrd) hExact
  obtain ⟨G,hGd,hG⟩:=TauCeti.exists_differentiableOn_pow_eq hUs hUo
    (differentiableOn_id.sub_const r)
    (by rintro ⟨c,hc,he⟩;exact hr ((sub_eq_zero.1 he) ▸ hc)) (by norm_num:2≠0)
  let X:=Z∘G
  let Y:=fun c:ℂ=>Z (-(G c))
  have hGlim:Tendsto G (𝓝[U]r) (𝓝 0):=by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (ball_mem_nhds r (pow_pos hδ 2))] with c hc hcd
    have h:G c^2=c-r:=hG hc
    have hN:‖G c‖^2 < δ^2:=by rw [←norm_pow,h,←dist_eq_norm];exact hcd
    rw [dist_zero_right]
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le hN
  have hXlim:Tendsto X (𝓝[U]r) (𝓝 b):=hZ0 ▸ (hZ 0 (mem_ball_self hρ)).continuousAt.tendsto.comp hGlim
  have hYlim:Tendsto Y (𝓝[U]r) (𝓝 b):=by
    have h:= hGlim.neg
    rw [neg_zero] at h
    exact hZ0 ▸ (hZ 0 (mem_ball_self hρ)).continuousAt.tendsto.comp h
  have hPairX:Tendsto (fun c:ℂ=>(c,X c)) (𝓝[U]r) (𝓝 (r,b)):=(show Tendsto (id:ℂ→ℂ) (𝓝[U]r) (𝓝 r) from nhdsWithin_le_nhds).prodMk_nhds hXlim
  have hPairY:Tendsto (fun c:ℂ=>(c,Y c)) (𝓝[U]r) (𝓝 (r,b)):=(show Tendsto (id:ℂ→ℂ) (𝓝[U]r) (𝓝 r) from nhdsWithin_le_nhds).prodMk_nhds hYlim
  have hμX:Tendsto (fun c=>cycleMultiplier d c (X c) p) (𝓝[U]r) (𝓝 1):=
    hμ ▸ ((continuous_cycleMultiplier_joint d p).continuousAt.tendsto.comp hPairX)
  have hμY:Tendsto (fun c=>cycleMultiplier d c (Y c) p) (𝓝[U]r) (𝓝 1):=
    hμ ▸ ((continuous_cycleMultiplier_joint d p).continuousAt.tendsto.comp hPairY)
  obtain ⟨ε,hε,hBall⟩:=Metric.eventually_nhds_iff_ball.1
    (eventually_nhdsWithin_iff.1 (hGlim.eventually (ball_mem_nhds 0 hρ)))
  have hSub:∀c∈U∩ball r ε,G c∈ball 0 ρ:=fun c hc=>hBall c hc.2 hc.1
  have hSubY:∀c∈U∩ball r ε,-G c∈ball 0 ρ:=fun c hc=>by simpa only [mem_ball_zero_iff,norm_neg] using hSub c hc
  refine ⟨ε,hε,X,Y,?_,?_,hXlim,hYlim,hμX,hμY,?_⟩
  · exact hZ.continuousOn.comp (hGd.continuousOn.mono inter_subset_left) hSub
  · exact hZ.continuousOn.comp ((hGd.continuousOn.mono inter_subset_left).neg) hSubY
  · intro c hc
    have hGc:(G c)^2=c-r:=hG hc.1
    have hNeg:(-G c)^2=c-r:=by rw [neg_sq,hGc]
    have hCX:γ (X c)=c:=by have he:=hPow (G c) (hSub c hc);change γ (X c)-r=(G c)^2 at he;rw [hGc] at he;linear_combination he
    have hCY:γ (Y c)=c:=by have he:=hPow (-G c) (hSubY c hc);change γ (Y c)-r=(-G c)^2 at he;rw [hNeg] at he;linear_combination he
    have hx:=hMaps (hSub c hc)
    have hy:=hMaps (hSubY c hc)
    change ExactPeriodicPoint d (γ (X c)) (X c) p at hx
    change ExactPeriodicPoint d (γ (Y c)) (Y c) p at hy
    rw [hCX] at hx
    rw [hCY] at hy
    refine ⟨hx,hy,?_⟩
    intro he
    have hEq:G c=-G c:=hInj (hSub c hc) (hSubY c hc) he
    have hZero:G c=0:=by linear_combination hEq/2
    have hcR:c=r:=by rw [hZero,zero_pow (by norm_num:2≠0)] at hGc;linear_combination -hGc
    exact hr (hcR ▸ hc.1)

end GeneralMultibrot.ActualPrimitiveBoundarySections
