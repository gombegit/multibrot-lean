/- Uniform actual marked parent-cycle continuation in the ordinary collar. -/
module
public import GeneralMultibrot.UnboundedCenterMarkedMultiplierGerm
public import GeneralMultibrot.UnboundedAnnularNoncriticality
public import GeneralMultibrot.UnboundedParentSide
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualParentCapMark
open UnboundedMarkedMultiplierCover UnboundedParameterChart
open UnboundedCenterMarkedMultiplierGerm UnboundedGlobalCollar
open UnboundedA2 UnboundedParentLocalInverse UnboundedSatelliteChildChart UnboundedParentChildStrip
set_option maxHeartbeats 2000000

theorem uniform_actual_parent_cap_mark {d : ℕ} (hd : 2≤d) {e : ℝ} (he : 0<e) :
    ∃ δ : ℝ,0<δ ∧ ∀ p k : ℕ,2≤k→∀ c : ℂ,c∈attractingPeriodLocus d p→
      ∀ A : HyperbolicMultiplierChart d p c, ∀ F Ψ : ℂ→ℂ,
      ContinuousOn F (closedBall (0:ℂ) 1)→EqOn F A.ψ (ball 0 1)→
      AnalyticOnNhd ℂ Ψ (ball 0 (1+e))→EqOn Ψ A.ψ (ball 0 1)→
      ∀ ζ z₀ : ℂ,‖ζ‖=1→IsPrimitiveRoot (ζ^(d-1)) k→
      ExactPeriodicPoint d (F ζ) z₀ p→cycleMultiplier d (F ζ) z₀ p=ζ^(d-1)→
      ∃ Z : ℂ→ℂ,AnalyticOnNhd ℂ Z (ball ζ (δ/k)) ∧ Z ζ=z₀ ∧
        ∀ w∈ball ζ (δ/k),ExactPeriodicPoint d (Ψ w) (Z w) p ∧ cycleMultiplier d (Ψ w) (Z w) p=w^(d-1) := by
  obtain ⟨b,hb,hAnn⟩ := actual_uniform_annular_noncriticality hd
  let M := ((d-1:ℕ):ℝ)*2^(d-1)
  have hM : 0<M := by
    have hm : 0<((d-1:ℕ):ℝ) := by exact_mod_cast (show 0<d-1 by omega)
    unfold M
    positivity
  let δ := min e (min (1/2:ℝ) (min (b/(2*M)) (1/(2*M))))
  have hδ : 0<δ := lt_min he (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  have hδe : δ≤e := min_le_left _ _
  have hδ2 : δ≤1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδb : δ≤b/(2*M) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδM : δ≤1/(2*M) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ,hδ,?_⟩
  intro p k hk c hc A F Ψ hF hEq hΨ hΨEq ζ z₀ hζ hPrim hz hμ
  have hk0 : 0<k := by omega
  have hkR : 0<(k:ℝ) := Nat.cast_pos.2 hk0
  have hkR1 : 1≤(k:ℝ) := by exact_mod_cast hk0
  have hr : 0<δ/(k:ℝ) := div_pos hδ hkR
  have hδk : δ/(k:ℝ)≤δ := div_le_self hδ.le hkR1
  have hζA : ζ∈ball (0:ℂ) (1+e) := mem_ball_zero_iff.2 (hζ.trans_lt (by linarith))
  have hζB : ζ∈ball ζ (δ/(k:ℝ)) := mem_ball_self hr
  let U := {μ : ℂ | |‖μ‖-1|<b}\{1}
  let L := fun w : ℂ=>w^(d-1)
  have hW : ball ζ (δ/(k:ℝ))⊆ball (0:ℂ) (1+e) := by
    intro w hw
    have h := norm_add_le (w-ζ) ζ
    rw [sub_add_cancel,hζ] at h
    exact mem_ball_zero_iff.2 (by linarith [(mem_ball_iff_norm.1 hw).trans_le (hδk.trans hδe)])
  have hζM : ζ^(d-1)≠1 := by
    intro he
    exact (by omega : ¬ k≤1) (Nat.le_of_dvd one_pos (hPrim.dvd_of_pow_eq_one 1 (by rw [he,one_pow])))
  have hζDist : 1/(k:ℝ)≤‖ζ^(d-1)-1‖ := by
    by_contra! hlt
    exact hζM (unit_roots_eq_of_close hk0 hPrim.pow_eq_one (one_pow _) (by rw [norm_pow,hζ,one_pow]) norm_one hlt)
  have hLM : MapsTo L (ball ζ (δ/(k:ℝ))) U := by
    intro w hw
    have hwDist := mem_ball_iff_norm.1 hw
    have hwN : ‖w‖≤2 := by have h:=norm_add_le (w-ζ) ζ;rw [sub_add_cancel,hζ] at h;linarith [hwDist.trans_le (hδk.trans hδ2)]
    have hΔ := norm_pow_sub_pow_le_two hwN (hζ.trans_le (by norm_num)) (d-1)
    change ‖L w-L ζ‖≤M*‖w-ζ‖ at hΔ
    have hΔb : ‖L w-L ζ‖<b := by
      have h1 := mul_lt_mul_of_pos_left (hwDist.trans_le (hδk.trans hδb)) hM
      have h2 : M*(b/(2*M))=b/2 := by field_simp <;> ring
      rw [h2] at h1
      linarith
    have hΔk : ‖L w-L ζ‖<1/(k:ℝ) := by
      have h1 := hΔ.trans_lt (mul_lt_mul_of_pos_left hwDist hM)
      have h2 : M*(δ/(k:ℝ))≤1/(2*(k:ℝ)) := by
        rw [←mul_div_assoc]
        have hh := mul_le_mul_of_nonneg_left hδM hM.le
        have heq : M*(1/(2*M))=1/2 := by field_simp
        rw [heq] at hh
        exact (div_le_div_of_nonneg_right hh hkR.le).trans_eq (by ring)
      exact (h1.trans_le h2).trans (by rw [show 1/(2*(k:ℝ))=(1/2)/(k:ℝ) by ring]; exact div_lt_div_of_pos_right (by norm_num) hkR)
    refine ⟨?_,?_⟩
    · change |‖L w‖-1|<b
      have h := abs_norm_sub_norm_le (L w) (L ζ)
      have hLn : ‖L ζ‖=1 := by unfold L;rw [norm_pow,hζ,one_pow]
      rw [hLn] at h
      exact h.trans_lt hΔb
    · intro hw1
      change L w=1 at hw1
      rw [hw1,norm_sub_rev] at hΔk
      exact (not_lt_of_ge hζDist) hΔk
  have hcrit : ∀ v∈exactMarkedLocus d p U,∀ γ : ℂ→ℂ,γ v.1=v.2→AnalyticAt ℂ γ v.1→
      (∀ᶠ a in 𝓝 v.1,orbitPoint d a (γ a) p=γ a)→deriv (fun a=>cycleMultiplier d a (γ a) p) v.1≠0 :=
    fun v hv γ hγ0 hγ hf=>hAnn p hz.1 v hv γ hγ0 hγ hf
  have hLa : AnalyticOnNhd ℂ L (ball ζ (δ/(k:ℝ))) := fun w _=>analyticAt_id.pow _
  obtain ⟨C,Z,hC,hZ,hC0,hZ0,hMark⟩ := actual_mark_lift_on_convex hd hz.1 (show (1:ℂ)∉U from by simp [U]) hcrit
    isOpen_ball (convex_ball _ _) hLa hLM hζB hz hμ
  obtain ⟨γ,hγ0,hγ,hγfix⟩ := exists_analytic_periodic_branch hz.periodic.2 (by rwa [hμ])
  have hΓP : ExactPeriodicPoint d (F ζ) (γ (F ζ)) p := hγ0.symm ▸ hz
  have hΓμ : cycleMultiplier d (F ζ) (γ (F ζ)) p=ζ^(d-1) := by rw [hγ0,hμ]
  have hGerm := actual_parent_multiplier_marked_germ hd hc A hF hEq hζ hζM (hΨ ζ hζA) hΨEq hγ hΓP hΓμ hγfix
  have hΨ0 : Ψ ζ=F ζ := by
    obtain ⟨z,γ₀,Q,r,hr,hz',hγ₀0,hγ₀,hper,hLd,hQ0,hQd,hQ,hmul,hQMatch⟩ :=
      nonparabolic_boundary_analytic_extension hd hc A hF hEq hζ hζM
    have hGermEq : Ψ=ᶠ[𝓝 ζ] Q := boundary_cap_germs_eq hζ (hΨ ζ hζA) (hQ ζ (mem_ball_self hr)) hr
      (fun w hw=>(hΨEq hw.2).trans (hQMatch hw).symm)
    exact hGermEq.self_of_nhds.trans hQ0
  let g := fun c=>cycleMultiplier d c (γ c) p
  have hg : AnalyticAt ℂ g (F ζ) := analyticAt_branch_multiplier hγ
  have hgd : deriv g (F ζ)≠0 := Levin.nonrepelling_periodic_multiplier_branch_deriv_ne_zero hd hz hγ0 hγ hγfix
    (by rw [hμ];exact hPrim.ne_zero hk0.ne') (by rwa [hμ]) (by rw [hμ,norm_pow,hζ,one_pow])
  have hCt : Tendsto C (𝓝 ζ) (𝓝 (F ζ)) := hC0 ▸ (hC ζ hζB).continuousAt.tendsto
  have hZt : Tendsto Z (𝓝 ζ) (𝓝 z₀) := hZ0 ▸ (hZ ζ hζB).continuousAt.tendsto
  have hΨt : Tendsto Ψ (𝓝 ζ) (𝓝 (F ζ)) := hΨ0 ▸ (hΨ ζ hζA).continuousAt.tendsto
  have hγCt : Tendsto (fun w=>γ (C w)) (𝓝 ζ) (𝓝 z₀) := hγ0 ▸ hγ.continuousAt.tendsto.comp hCt
  have heNear := (hCt.prodMk_nhds (hZt.prodMk_nhds hγCt)).eventually (simplePeriodic_unique_near (by rwa [hμ]))
  have hLocal : C=ᶠ[𝓝 ζ] Ψ := by
    have hleft := hg.hasStrictDerivAt.eventually_left_inverse hgd
    filter_upwards [heNear,hCt.eventually hγfix,hCt.eventually hleft,hΨt.eventually hleft,hGerm,isOpen_ball.eventually_mem hζB] with w hn hf hLC hLΨ hG hw
    have hZΓ : Z w=γ (C w) := hn (hMark w hw).1.periodic.2 hf
    have hgEq : g (C w)=g (Ψ w) := by
      unfold g
      rw [←hZΓ,(hMark w hw).2,hG]
    exact hLC.symm.trans ((congrArg (hg.hasStrictDerivAt.localInverse g (deriv g (F ζ)) (F ζ) hgd) hgEq).trans hLΨ)
  have hEqAll := hC.eqOn_of_preconnected_of_eventuallyEq (hΨ.mono hW) (convex_ball _ _).isPreconnected hζB hLocal
  exact ⟨Z,hZ,hZ0,fun w hw=>by rw [←hEqAll hw];exact hMark w hw⟩

end GeneralMultibrot.UnboundedActualParentCapMark
