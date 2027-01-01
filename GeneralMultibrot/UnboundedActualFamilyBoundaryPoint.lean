/- Every genuine moving attracting critical-value basin periodic
circle mark has an actual repelling physical boundary point,
with its analytic inward access and exact normalized expansion. -/
module
public import GeneralMultibrot.UnboundedActualFamilyDiskSemi
public import GeneralMultibrot.UnboundedSiblingStrictBoundaryExpansion
public import GeneralMultibrot.UnboundedActualLinearizedBoundaryMark
public import GeneralMultibrot.ActualPositiveBasinMark
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.CriticalValueBlaschkeMotion
open UnboundedPLYLin UnboundedSiblingStrictBoundaryExpansion
open UnboundedActualLinearizedBoundaryMark FatouComponentCover CenterBasinChart
open NearNeutralFixedMark CriticalFatouSheet LittleCycleDynamics
set_option maxHeartbeats 2500000

theorem Family.actual_periodic_boundary_mark {d p q:ℕ} (hd:2≤d) (hp:0<p) (hq:0<q)
    {H:Set ℂ}(F:Family d p H)(s:H) {b:ℂ} (hb:‖b‖=1)
    (hFix:(F.returnMap s)^[q] b=b):
    ∃ z:ℂ, (criticalIter d (s:ℂ))^[p*q] z=z ∧
      z∈closure (fatouComponent d s s) ∧ z∉fatouComponent d s s ∧
      1<‖cycleMultiplier d (s:ℂ) z (p*q)‖ ∧
      ∃ (β:ℝ) (L:ℂ→ℂ),1<β ∧ deriv ((F.returnMap s)^[q]) b=(β:ℂ) ∧
        AnalyticAt ℂ L 0 ∧ L 0=b ∧ deriv L 0≠0 ∧
        (∀ᶠ w:ℂ in 𝓝 0,(F.returnMap s)^[q] (L w)=L ((β:ℂ)*w)) ∧
        (∀ᶠ w:ℂ in 𝓝 0,‖L w‖<1↔w.im<0) ∧
        Tendsto (fun t:ℝ=>(F.G s).ψ (L (-I*(t:ℂ)))) (𝓝[>] (0:ℝ)) (𝓝 z) := by
  let G:ℂ→ℂ:=(F.returnMap s)^[q]
  obtain ⟨hGC,hDC,hEv⟩:=F.iterate_joint_local hd s hb q
  have hNear:∀ᶠ z in 𝓝 b,HasDerivAt G (F.iterateDer s z q) z ∧ (1<‖z‖→1<‖G z‖):=by
    have hC:ContinuousAt (fun z:ℂ=>(s,z)) b:=continuousAt_const.prodMk continuousAt_id
    exact hC.tendsto.eventually hEv
  have hGder:HasDerivAt G (F.iterateDer s b q) b:=hNear.self_of_nhds.1
  obtain ⟨R,hR,hRnear⟩:=Metric.eventually_nhds_iff_ball.1 hNear
  have hGa:AnalyticAt ℂ G b:=by
    have hD:DifferentiableOn ℂ G (ball b R):=fun w hw=>(hRnear w hw).1.differentiableAt.differentiableWithinAt
    exact hD.analyticAt (ball_mem_nhds _ hR)
  have hGh:DifferentiableOn ℂ G (ball 0 1):=(F.disk_holo hd s).iterate (F.disk_maps hd s) q
  have hGm:MapsTo G (ball 0 1) (ball 0 1):=(F.disk_maps hd s).iterate q
  have hB0:=F.disk_zero hd s
  have hG0:G 0=0:=(show IsFixedPt (F.returnMap s) 0 from hB0).iterate q
  have hBd0:HasDerivAt (F.returnMap s) (cycleMultiplier d (s:ℂ) (F.a s) p) 0:=by
    rw [←F.disk_zero_deriv hd s]
    exact ((F.disk_holo hd s).differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have hGd0:‖deriv G 0‖<1:=by
    rw [(HasDerivAt.iterate 0 hBd0 hB0 q).deriv,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (F.a_spec s).2.2 hq.ne'
  have hExp:1<‖deriv G b‖:=strict_boundary_fixed_deriv hGh hGm hG0 hGd0 hb hFix hGa.differentiableAt.hasDerivAt
  have hOuter:∃ᶠ w in 𝓝 b,1<‖w‖ ∧ 1<‖G w‖:=by
    have hF:∃ᶠ w in 𝓝 b,1<‖w‖:=by
      let y:ℕ→ℂ:=fun j=>((1+1/((j:ℝ)+1):ℝ):ℂ)*b
      have ht:Tendsto y atTop (𝓝 b):=by
        have he:Tendsto (fun j:ℕ=>1+1/((j:ℝ)+1)) atTop (𝓝 (1:ℝ)):=by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1:ℝ)
        simpa [y] using (Complex.continuous_ofReal.continuousAt.tendsto.comp he).mul_const b
      exact ht.frequently (Frequently.of_forall fun j=>by
        dsimp [y];rw [norm_mul,hb,mul_one,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
        linarith [show 0<(1:ℝ)/(↑j+1) by positivity])
    exact (hF.and_eventually hNear).mono fun w hw=>⟨hw.1,hw.2.2 hw.1⟩
  obtain ⟨hβ,L,hLA,hL0,⟨a,ha,hLD⟩,hEq,hSign⟩:=boundary_coordinate hGa hb hFix
    (Eventually.of_forall fun w hw=>F.circle_iterate s hw q) hExp hOuter
  let β:ℝ:=‖deriv G b‖
  have hLin:deriv L 0≠0:=by rwa [hLD.deriv]
  have hIn:∀ᶠ w:ℂ in 𝓝 0,(‖L w‖<1↔w.im<0):=by
    filter_upwards [hSign] with w hw
    constructor
    · intro h
      by_contra! h'
      rcases lt_or_eq_of_le h' with ht|he
      · exact (not_lt_of_ge h.le) (hw.1.2 ht)
      · exact h.ne (hw.2.2 he.symm)
    · intro h
      by_contra! h'
      rcases lt_or_eq_of_le h' with ht|he
      · exact (not_lt_of_ge h.le) (hw.1.1 ht)
      · exact h.ne (hw.2.1 he.symm)
  let ψ:ℂ→ℂ:=(F.G s).ψ
  have hImg:ψ '' ball 0 1=fatouComponent d s s:=(F.G s).ψbij.image_eq
  have hK:MapsTo ψ (ball 0 1) (filledJuliaSet d (s:ℂ)):=by
    intro w hw
    exact interior_subset (connectedComponentIn_subset _ _ ((F.G s).ψbij.mapsTo hw))
  obtain ⟨z,hz,hCl,hOut,hBound,hLand⟩:=actual_linearized_boundary_mark hd (Nat.mul_pos hp hq)
    hExp hb hLA hL0 hLin hEq hIn (F.G s).ψholo (F.G s).ψbij.injOn hK (F.disk_iterate_semi hd s q)
  rw [hImg] at hCl hOut
  have hzNotInt:z∉interior (filledJuliaSet d (s:ℂ)):=by
    have hcl:closure (fatouComponent d s s)⊆fatouComponent d s s∪(interior (filledJuliaSet d (s:ℂ)))ᶜ:=by
      simpa [fatouComponent] using CutTopology.closure_comp (X:=ℂ) isOpen_interior.isClosed_compl (s:ℂ)
    exact (hcl hCl).resolve_left hOut
  have hRep:1<‖cycleMultiplier d (s:ℂ) z (p*q)‖:=by
    by_contra! hBad
    rcases lt_or_eq_of_le hBad with hAt|hNeutral
    · exact hzNotInt (ActualPeriodicParameterLanding.attracting_point_interior_filled hd ⟨Nat.mul_pos hp hq,hz⟩ hAt)
    · exact attracting_excludes_neutral hd ⟨p,F.a s,(F.a_spec s).2.1.periodic,(F.a_spec s).2.2⟩
        ⟨p*q,z,⟨Nat.mul_pos hp hq,hz⟩,hNeutral⟩
  exact ⟨z,hz,hCl,hOut,hRep,β,L,hExp,hβ,hLA,hL0,hLin,hEq,hIn,hLand⟩

end GeneralMultibrot.CriticalValueBlaschkeMotion
