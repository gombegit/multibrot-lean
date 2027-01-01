/- Rouché multiplicity bound with finite candidate census,
 and analytic extension of a numerator of sufficiently high order.
 Neither requires the limiting class equation to have a simple zero.
 Source-only. -/
module
public import GeneralMultibrot.ActualPrimitiveSimpleLeafZeroLimit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function TauCeti
open scoped Classical
open GeneralMultibrot.ActualPrimitiveSimpleLeafZeroLimit
namespace GeneralMultibrot.ActualPrimitiveFiniteLeafMultiplicity
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_simple_roots_count_le {f:ℂ→ℂ}{c:ℂ}{r:ℝ}
    (hf:AnalyticOnNhd ℂ f (ball c r))(C:Finset ℂ)
    (hC:∀z∈ball c r,f z=0→z∈C)
    (hS:∀z∈ball c r,f z=0→deriv f z≠0):
    (∑ᶠ z∈ball c r,analyticOrderNatAt f z)≤C.card:=by
  simp_rw [finsum_eq_indicator_apply]
  change (∑ᶠ z:ℂ,(ball c r).indicator (analyticOrderNatAt f) z)≤_
  rw[finsum_eq_finsetSum_of_support_subset (s:=C) _]
  · calc
      _ ≤ ∑ z∈C,(1:ℕ):=by
        apply Finset.sum_le_sum
        intro z hz
        by_cases hb:z∈ball c r
        · rw[indicator_of_mem hb]
          by_cases h0:f z=0
          · have hOrd:analyticOrderAt f z=1:=
              (hf z hb).analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 (hS z hb h0)
            simp[analyticOrderNatAt,hOrd]
          · have hOrd:analyticOrderNatAt f z=0:=by
              by_contra hn
              exact h0 (apply_eq_zero_of_analyticOrderNatAt_ne_zero hn)
            simp[hOrd]
        · rw[indicator_of_notMem hb];omega
      _ = C.card:=by simp
  · intro z hz
    have hn:(ball c r).indicator (analyticOrderNatAt f) z≠0:=hz
    by_cases hb:z∈ball c r
    · rw[indicator_of_mem hb] at hn
      exact hC z hb (apply_eq_zero_of_analyticOrderNatAt_ne_zero hn)
    · rw[indicator_of_notMem hb] at hn
      exact (hn rfl).elim

/-- Each isolated boundary zero has order at most m if a nearby
genuine noncenter class has at most m actual simple parameter solutions.
The class may be represented by several rotations; multiplicity one
is not asserted or needed. -/
theorem actual_finite_leaf_multiplicity_limit {f:ℂ→ℂ}{F:ℕ→ℂ→ℂ}{c:ℂ}{r:ℝ}{m:ℕ}
    (hr:0<r)(hf:AnalyticOnNhd ℂ f (closedBall c r))
    (hf0:f c=0)(hfOnly:∀z∈closedBall c r,f z=0→z=c)
    (hConv:TendstoUniformlyOn F f atTop (sphere c r))
    (hCensus:∀ᶠ j in atTop,AnalyticOnNhd ℂ (F j) (closedBall c r)∧
      ∃C:Finset ℂ,C.card≤m∧
       (∀z∈ball c r,F j z=0→z∈C)∧
       (∀z∈ball c r,F j z=0→deriv (F j) z≠0)):
    analyticOrderAt f c≠⊤ ∧ analyticOrderNatAt f c≤m:=by
  have hNe:∀z∈sphere c r,f z≠0:=by
    intro z hz he
    exact ne_of_mem_sphere hz hr.ne' (hfOnly z (sphere_subset_closedBall hz) he)
  obtain ⟨δ,hδ,hδmin⟩:=TauCeti.exists_pos_le_norm_of_mem_sphere
    (hf.continuousOn.mono sphere_subset_closedBall) hNe
  obtain ⟨j,hj,hFa,C,hCm,hCS,hS⟩:=
    (((Metric.tendstoUniformlyOn_iff.1 hConv) δ hδ).and hCensus).exists
  have hR:∀z∈sphere c r,‖f z-F j z‖<‖f z‖:=fun z hz=>
    (show ‖f z-F j z‖<δ by simpa[dist_eq_norm] using hj z hz).trans_le (hδmin z hz)
  have hCount:=TauCeti.rouche hf hFa hR
  rw[actual_only_zero_order_sum (mem_ball_self hr)
    (fun z hz=>hfOnly z (ball_subset_closedBall hz))] at hCount
  refine ⟨analyticOrderAt_ne_top_of_forall_ne_zero hr
    (fun z hz hzc hz0=>hzc (hfOnly z (ball_subset_closedBall hz) hz0)),?_⟩
  exact hCount.le.trans ((actual_simple_roots_count_le (hFa.mono ball_subset_closedBall) C hCS hS).trans hCm)

theorem actual_local_quotient_of_order_le {f g:ℂ→ℂ}{c:ℂ}{n k:ℕ}
    (hf:AnalyticAt ℂ f c)(hg:AnalyticAt ℂ g c)
    (hn:analyticOrderAt f c=n)(hk:analyticOrderAt g c=k)(hnk:n≤k):
    ∃q:ℂ→ℂ, AnalyticAt ℂ q c∧
      (g=ᶠ[𝓝 c] fun z=>q z*f z):=by
  obtain ⟨u,hu,hu0,he⟩:=hf.analyticOrderAt_eq_natCast.1 hn
  obtain ⟨v,hv,hv0,hgE⟩:=hg.analyticOrderAt_eq_natCast.1 hk
  let q:ℂ→ℂ:=fun z=>(z-c)^(k-n)*v z/u z
  have hq:AnalyticAt ℂ q c:=by
    dsimp[q]
    exact (((analyticAt_id.sub analyticAt_const).pow (k-n)).mul hv).div hu hu0
  have hU:∀ᶠ z in 𝓝 c,u z≠0:=hu.continuousAt.eventually_ne hu0
  refine ⟨q,hq,?_⟩
  filter_upwards[he,hgE,hU] with z hz hw hzu
  simp only[smul_eq_mul] at hz hw
  rw[hw,hz];dsimp[q]
  have hpow:(z-c)^k=(z-c)^(k-n)*(z-c)^n:=by
    rw[←pow_add, Nat.sub_add_cancel hnk]
  rw[hpow]
  field_simp
  <;> ring

end GeneralMultibrot.ActualPrimitiveFiniteLeafMultiplicity
