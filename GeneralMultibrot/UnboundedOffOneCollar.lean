/-
Private GeneralMultibrot research development.
Genuine marked inverse multiplier extension about arbitrary unit
multipliers different from one, with normalized chart bounds.
-/
module
public import GeneralMultibrot.UnboundedRamifiedChart

@[expose] public section
noncomputable section
open Filter Topology Set Function Metric Complex
namespace GeneralMultibrot.UnboundedOffOneCollar
open UnboundedMarkedMultiplierCover UnboundedParameterChart UnboundedCenterOmission UnboundedChartDistortion

/-- Actual analytic marked multiplier lift on a disk avoiding
multiplier one has everywhere nonzero parameter derivative. -/
theorem actual_mark_lift_regular {d n : ℕ} {U : Set ℂ} (hU : IsOpen U) (hU1 : (1:ℂ)∉U)
    {P Z : ℂ→ℂ} (hP : AnalyticOnNhd ℂ P U) (hZ : AnalyticOnNhd ℂ Z U)
    (hmark : ∀ μ∈U,ExactPeriodicPoint d (P μ) (Z μ) n ∧ cycleMultiplier d (P μ) (Z μ) n=μ) :
    ∀ μ∈U,deriv P μ≠0 := by
  intro μ hμ
  have hm1 : cycleMultiplier d (P μ) (Z μ) n≠1 := by
    rw [(hmark μ hμ).2];exact fun h=>hU1 (h ▸ hμ)
  obtain ⟨γ,hγ0,hγ,hfix⟩ := exists_analytic_periodic_branch (hmark μ hμ).1.periodic.2 hm1
  let L := fun a : ℂ=>cycleMultiplier d a (γ a) n
  have hL : AnalyticAt ℂ L (P μ) := analyticAt_branch_multiplier hγ
  have hc := (hP μ hμ).continuousAt
  have hz := (hZ μ hμ).continuousAt
  have hγlim : Tendsto (fun w=>γ (P w)) (𝓝 μ) (𝓝 (Z μ)) := hγ0 ▸ hγ.continuousAt.tendsto.comp hc.tendsto
  have hnear := (hc.tendsto.prodMk_nhds (hz.tendsto.prodMk_nhds hγlim)).eventually (simplePeriodic_unique_near hm1)
  have heq : (fun w=>L (P w))=ᶠ[𝓝 μ] id := by
    filter_upwards [hnear,hc.tendsto.eventually hfix,hU.eventually_mem hμ] with w hw hf hwu
    have he := hw (hmark w hwu).1.periodic.2 hf
    unfold L
    rw [← he]
    exact (hmark w hwu).2
  intro hn
  have h1 := hL.differentiableAt.hasDerivAt.comp μ (hP μ hμ).differentiableAt.hasDerivAt
  have h2 := (h1.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_id μ)
  rw [hn,mul_zero] at h2
  exact zero_ne_one h2

/-- At any multiplier disk centered at a unit value, every actual
periodic mark whose multiplier modulus is close to one omits the
inner conformal center disk, using the genuine center repulsion gap. -/
theorem actual_off_one_chart_omits_inner_center {d n : ℕ} (hd : 2≤d) {c : ℂ}
    (A : HyperbolicMultiplierChart d n c) {η R : ℝ} (hη : 0<η)
    (hRsmall : R≤1/2) (hRgap : 1+R≤Real.exp (Real.log (1+η)/3))
    (hCenter : ∀ z : ℂ,ExactPeriodicPoint d (A.ψ 0) z n →
      1<‖cycleMultiplier d (A.ψ 0) z n‖→1+η≤‖cycleMultiplier d (A.ψ 0) z n‖)
    {κ : ℂ} (hκ : ‖κ‖=1) {P : ℂ→ℂ}
    (hMarks : ∀ μ∈ball κ R,∃ z : ℂ,ExactPeriodicPoint d (P μ) z n ∧ cycleMultiplier d (P μ) z n=μ) :
    ∀ μ∈ball κ R,P μ∉A.ψ '' ball (0:ℂ) (1/2) := by
  intro μ hμ h
  obtain ⟨w,hw,he⟩ := h
  have hwN : ‖w‖<1/2 := mem_ball_zero_iff.1 hw
  have hw1 : w∈ball (0:ℂ) 1 := mem_ball_zero_iff.2 (by linarith)
  have hH : P μ∈connectedComponentIn (hyperbolicLocus d) c := he ▸ A.ψ_maps hw1
  obtain ⟨z,hz,hzμ⟩ := hMarks μ hμ
  have hcH : P μ∈hyperbolicLocus d := connectedComponentIn_subset _ _ hH
  have hμN : ‖μ‖≠1 := by
    rw [← hzμ]
    exact no_unit_multiplier_on_hyperbolic hd hcH hz.periodic
  have hμnear : ‖μ-κ‖<R := mem_ball_iff_norm.1 hμ
  have hμupper : ‖μ‖<1+R := by
    have hh := norm_add_le (μ-κ) κ
    rw [sub_add_cancel,hκ] at hh
    linarith
  have hμlower : (1/2:ℝ)<‖μ‖ := by
    have hh := norm_sub_le μ (μ-κ)
    rw [show μ-(μ-κ)=κ by ring,hκ] at hh
    linarith
  rcases lt_or_gt_of_ne hμN with hμat | hμrep
  · have hat : ‖cycleMultiplier d (P μ) z n‖<1 := by rw [hzμ];exact hμat
    have hnorm := attractingMultiplier_eq_of_exact_attracting hd hz hat
    have hpowmu : w^(d-1)=μ := (A.normalize w hw1).symm.trans (by rw [he];exact hnorm.trans hzμ)
    have hp : ‖w^(d-1)‖≤‖w‖ := by
      rw [norm_pow]
      simpa using pow_le_pow_of_le_one (norm_nonneg w) (by linarith : ‖w‖≤1) (show 1≤d-1 by omega)
    rw [hpowmu] at hp
    linarith
  · have hz' : ExactPeriodicPoint d (A.ψ w) z n := he.symm ▸ hz
    have hrep : 1<‖cycleMultiplier d (A.ψ w) z n‖ := by rw [he,hzμ];exact hμrep
    have hgap := actual_repelling_center_gap_transfer hd A hη hCenter hwN.le hz' hrep
    rw [he,hzμ] at hgap
    exact (not_le_of_gt hμupper) (hRgap.trans hgap)

/-- Off-one unit multiplier: true marked lift through the actual
component, analytically continued to a full disk and normalized
with an upper bound independent of component and period. Radius R
and the repelling-center gap are explicit inputs. -/
theorem actual_off_one_component_chart {d n : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈attractingPeriodLocus d n) (A : HyperbolicMultiplierChart d n c)
    {η R : ℝ} (hη : 0<η) (hR : 0<R) (hRsmall : R≤1/2)
    (hRgap : 1+R≤Real.exp (Real.log (1+η)/3))
    (hCenter : ∀ z : ℂ,ExactPeriodicPoint d (A.ψ 0) z n →
      1<‖cycleMultiplier d (A.ψ 0) z n‖→1+η≤‖cycleMultiplier d (A.ψ 0) z n‖)
    {ζ : ℂ} (hζ : ‖ζ‖=1) (hAvoid : (1:ℂ)∉ball (ζ^(d-1)) R)
    (hcrit : ∀ v∈exactMarkedLocus d n (ball (ζ^(d-1)) R),∀ γ : ℂ→ℂ,
      γ v.1=v.2→AnalyticAt ℂ γ v.1 →
      (∀ᶠ a in 𝓝 v.1,orbitPoint d a (γ a) n=γ a) →
      deriv (fun a=>cycleMultiplier d a (γ a) n) v.1≠0) :
    let B := ((d-1:ℕ):ℝ)*2^(d-1)
    let r := min (1/2:ℝ) (R/(4*B))
    let δ := min (1/4:ℝ) (R/(8*B))
    let K := Real.exp (((2-δ)/δ)*(1-Real.log (1/4:ℝ)))
    ∃ P Z : ℂ→ℂ,AnalyticOnNhd ℂ P (ball (ζ^(d-1)) R) ∧
      AnalyticOnNhd ℂ Z (ball (ζ^(d-1)) R) ∧
      (∀ μ∈ball (ζ^(d-1)) R,ExactPeriodicPoint d (P μ) (Z μ) n ∧ cycleMultiplier d (P μ) (Z μ) n=μ) ∧
      (∀ μ∈ball (ζ^(d-1)) R,deriv P μ≠0) ∧
      EqOn (fun w : ℂ=>P (w^(d-1))) A.ψ (ball ζ r∩ball 0 1) ∧
      (∀ μ : ℂ,‖μ-ζ^(d-1)‖≤R/2→
        ‖P μ-A.ψ 0‖≤‖deriv A.ψ 0‖*Real.exp (5*(1+Real.log K-Real.log (1/8:ℝ)))) := by
  dsimp
  let κ := ζ^(d-1)
  have hκ : ‖κ‖=1 := by unfold κ;rw [norm_pow,hζ,one_pow]
  let B : ℝ := ((d-1:ℕ):ℝ)*2^(d-1)
  have hB : 0<B := by unfold B;have hh : 0<((d-1:ℕ):ℝ) := Nat.cast_pos.2 (by omega);positivity
  let r := min (1/2:ℝ) (R/(4*B))
  let δ := min (1/4:ℝ) (R/(8*B))
  let K := Real.exp (((2-δ)/δ)*(1-Real.log (1/4:ℝ)))
  have hr : 0<r := lt_min (by norm_num) (div_pos hR (by positivity))
  have hδ : 0<δ := lt_min (by norm_num) (div_pos hR (by positivity))
  have hδ4 : δ≤1/4 := min_le_left _ _
  have hδr : δ<r := by
    apply lt_min
    · linarith
    · exact (min_le_right _ _).trans_lt (div_lt_div_of_pos_left hR (by positivity : 0<4*B) (by linarith))
  let b := ((1-δ:ℝ):ℂ)*ζ
  have hbN : ‖b‖=1-δ := by unfold b;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith),hζ,mul_one]
  have hbD : ‖b-ζ‖=δ := by
    unfold b
    rw [show ((1-δ:ℝ):ℂ)*ζ-ζ=(-((δ:ℝ):ℂ))*ζ by push_cast;ring,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ,hζ,mul_one]
  have hb0 : b≠0 := norm_ne_zero_iff.1 (by rw [hbN];linarith)
  have hb01 : b∈ball (0:ℂ) 1 := mem_ball_zero_iff.2 (by rw [hbN];linarith)
  let V := ball ζ r∩ball (0:ℂ) 1
  have hV : IsOpen V := isOpen_ball.inter isOpen_ball
  have hVc : IsPreconnected V := ((convex_ball ζ r).inter (convex_ball (0:ℂ) 1)).isPreconnected
  have hb : b∈V := ⟨mem_ball_iff_norm.2 (hbD ▸ hδr),hb01⟩
  let u := b^(d-1)
  have huD : ‖u-κ‖≤R/8 := by
    have he := norm_pow_sub_pow_le_two (show ‖b‖≤2 by rw [hbN];linarith) (show ‖ζ‖≤2 by rw [hζ];norm_num) (d-1)
    rw [hbD] at he
    calc
      _≤B*δ := he
      _≤B*(R/(8*B)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB.le
      _=R/8 := by field_simp
  let U := ball κ R
  have hu : u∈U := mem_ball_iff_norm.2 (by linarith)
  have hC : connectedComponentIn (hyperbolicLocus d) c⊆attractingPeriodLocus d n := by
    obtain ⟨z,hz,hm⟩ := hc
    have hcH : c∈hyperbolicLocus d := ⟨n,z,hz.periodic,hm⟩
    exact attractingPeriod_constant_on_preconnected hd isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) (mem_connectedComponentIn hcH) ⟨z,hz,hm⟩
  obtain ⟨z0,hz0,hm0⟩ := hC (A.ψ_maps hb01)
  have hmu : cycleMultiplier d (A.ψ b) z0 n=u :=
    (attractingMultiplier_eq_of_exact_attracting hd hz0 hm0).symm.trans (A.normalize b hb01)
  obtain ⟨P,Z,hP,hZ,hP0,hZ0,hMarks⟩ := actual_mark_lift_on_convex hd hz0.1 hAvoid hcrit
    (W:=U) isOpen_ball (convex_ball _ _) (L:=id) analyticOnNhd_id (fun _ h=>h) hu hz0 hmu
  have hPne := actual_mark_lift_regular isOpen_ball hAvoid hP hZ hMarks
  have hPow : ∀ w∈ball ζ r,w^(d-1)∈U := by
    intro w hw
    have hwN : ‖w‖≤2 := by
      have hh := norm_add_le (w-ζ) ζ
      rw [sub_add_cancel,hζ] at hh
      have hwr := mem_ball_iff_norm.1 hw
      have hrl : r≤1/2 := min_le_left _ _
      linarith
    have hh := norm_pow_sub_pow_le_two hwN (by rw [hζ];norm_num) (d-1)
    have hh' := mem_ball_iff_norm.1 hw
    have hr4 : r≤R/(4*B) := min_le_right _ _
    apply mem_ball_iff_norm.2
    exact hh.trans_lt (calc
      _< B*r := mul_lt_mul_of_pos_left hh' hB
      _≤B*(R/(4*B)) := mul_le_mul_of_nonneg_left hr4 hB.le
      _=R/4 := by field_simp
      _<R := by linarith)
  let Q := fun w : ℂ=>P (w^(d-1))
  have hQan : AnalyticOnNhd ℂ Q V := fun w hw=>
    (hP _ (hPow w hw.1)).comp_of_eq (analyticAt_id.fun_pow (d-1)) rfl
  have hQ0 : Q b=A.ψ b := hP0
  let H := connectedComponentIn (hyperbolicLocus d) c
  have hQH : ∀ᶠ w in 𝓝 b,Q w∈H := (hQan b hb).continuousAt.eventually
    (by rw [hQ0];exact (isOpen_hyperbolicComponent d c).mem_nhds (A.ψ_maps hb.2))
  have hQA : ∀ w∈V,attractingMultiplier d n (Q w)=w^(d-1) := by
    intro w hw
    let t := w^(d-1)
    have ht := hPow w hw.1
    have htN : ‖t‖<1 := by unfold t;rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw.2) (by omega)
    have hm := hMarks t ht
    exact (attractingMultiplier_eq_of_exact_attracting hd hm.1 (by rw [hm.2];exact htN)).trans hm.2
  let pow := fun w : ℂ=>w^(d-1)
  have hpow : AnalyticAt ℂ pow b := (analyticAt_id : AnalyticAt ℂ (id:ℂ→ℂ) b).pow (d-1)
  have hpowd : deriv pow b≠0 := by
    rw [show deriv pow b=((d-1:ℕ):ℂ)*b^((d-1)-1) from (hasDerivAt_pow _ b).deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (pow_ne_zero _ hb0)
  let J := hpow.hasStrictDerivAt.localInverse pow (deriv pow b) b hpowd
  have hJleft : ∀ᶠ w in 𝓝 b,J (pow w)=w := hpow.hasStrictDerivAt.eventually_left_inverse hpowd
  have hχ0 : A.χ (Q b)=b := by rw [hQ0];exact A.left_inverse hb.2
  have hχconv : Tendsto (A.χ ∘ Q) (𝓝 b) (𝓝 b) := by
    have hχ : ContinuousAt A.χ (Q b) := A.χ_analytic _ (hQ0.symm ▸ A.ψ_maps hb.2) |>.continuousAt
    have ht := hχ.tendsto.comp (hQan b hb).continuousAt.tendsto
    rwa [hχ0] at ht
  have hLocal : Q=ᶠ[𝓝 b] A.ψ := by
    filter_upwards [hQH,hV.eventually_mem hb,hJleft,hχconv.eventually hJleft] with w hwH hw hJw hJχ
    have hχw := A.χ_maps hwH
    have hpowχ : pow (A.χ (Q w))=pow w := by
      have hh := A.normalize (A.χ (Q w)) hχw
      rw [A.right_inverse hwH,hQA w hw] at hh
      exact hh.symm
    change J (pow (A.χ (Q w)))=A.χ (Q w) at hJχ
    rw [hpowχ,hJw] at hJχ
    exact (A.right_inverse hwH).symm.trans (congrArg A.ψ hJχ.symm)
  have hMatch := hQan.eqOn_of_preconnected_of_eventuallyEq (A.ψ_analytic.mono inter_subset_right) hVc hb hLocal
  have hOm := actual_off_one_chart_omits_inner_center hd A hη hRsmall hRgap hCenter hκ
    (P:=P) (fun t ht=>⟨Z t,hMarks t ht⟩)
  have hInj : InjOn A.ψ (ball (0:ℂ) 1) := fun x hx y hy h=>by rw [← A.left_inverse hx,← A.left_inverse hy,h]
  have hD0 : deriv A.ψ 0≠0 := A.ψ_deriv_ne 0 (mem_ball_self one_pos)
  have hlow : ∀ μ∈U,(1/8:ℝ)*‖deriv A.ψ 0‖≤‖P μ-A.ψ 0‖ := by
    intro μ hμ
    by_contra! hh
    have hsub : ball (0:ℂ) (1/2)⊆ball (0:ℂ) 1 := ball_subset_ball (by norm_num)
    have hquarter := KoebeQuarter.quarter' (by norm_num : 0<(1/2:ℝ)) (A.ψ_analytic.differentiableOn.mono hsub) (hInj.mono hsub)
    apply hOm μ hμ
    apply hquarter
    rw [mem_ball,dist_eq_norm]
    linarith
  have hupper0 : ‖P u-A.ψ 0‖≤K*‖deriv A.ψ 0‖ := by
    have hq := schlicht_difference_upper A.ψ_analytic hInj (show 0≤1-δ by linarith) (show 1-δ<1 by linarith)
      (w:=b) (by rw [hbN])
    change ‖P (b^(d-1))-A.ψ 0‖≤_
    rw [show P (b^(d-1))=A.ψ b from hMatch hb]
    have he : (1+(1-δ))/(1-(1-δ))=(2-δ)/δ := by ring_nf
    rw [he] at hq
    exact hq.trans_eq (mul_comm _ _)
  refine ⟨P,Z,hP,hZ,hMarks,hPne,hMatch,?_⟩
  intro μ hμ
  exact normalized_extension_upper hR (by norm_num : (0:ℝ)<1/8) (by norm_num) (Real.exp_pos _) hD0 hP
    hlow (by linarith : ‖u-κ‖≤R/4) hupper0 hμ

end GeneralMultibrot.UnboundedOffOneCollar
