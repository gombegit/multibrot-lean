/-
Resonance and actual local coefficient factorization at a unicritical satellite.
The displacement is divided by the old fixed-point coordinate without ever
dividing a holomorphic function by zero.
-/
module

public import GeneralMultibrot.ParabolicMultiplicity

@[expose] public section

open Set Filter Topology Metric Function Complex
open scoped BigOperators

namespace GeneralMultibrot.SatelliteMultiplicity

/-- Exact initial-point polynomial divided difference (including the diagonal). -/
noncomputable def orbitInitialDifference (d : ℕ) (c u v : ℂ) : ℕ→ℂ
  | 0 => 1
  | n+1 => orbitInitialDifference d c u v n*
      (∑ j∈Finset.range d,(orbitPoint d c u n)^j*(orbitPoint d c v n)^(d-1-j))

theorem orbitPoint_initial_difference (d n : ℕ) (c u v : ℂ) :
    orbitPoint d c u n-orbitPoint d c v n=(u-v)*orbitInitialDifference d c u v n := by
  induction n with
  | zero => simp [orbitInitialDifference]
  | succ n ih =>
    rw [orbitPoint_succ,orbitPoint_succ,orbitInitialDifference]
    have h := geom_sum₂_mul (orbitPoint d c u n) (orbitPoint d c v n) d
    rw [ih] at h
    linear_combination -h

theorem orbitInitialDifference_diag (d n : ℕ) (c z : ℂ) :
    orbitInitialDifference d c z z n=cycleMultiplier d c z n := by
  induction n with
  | zero => simp [orbitInitialDifference]
  | succ n ih =>
    rw [orbitInitialDifference,ih,cycleMultiplier_succ]
    have hsum : (∑ j∈Finset.range d,(orbitPoint d c z n)^j*(orbitPoint d c z n)^(d-1-j))=
        (d:ℂ)*(orbitPoint d c z n)^(d-1) := by
      calc
        _ = ∑ _j∈Finset.range d,(orbitPoint d c z n)^(d-1) := by
          apply Finset.sum_congr rfl
          intro j hj
          have hjd := Finset.mem_range.1 hj
          rw [← pow_add,Nat.add_sub_of_le (by omega : j≤d-1)]
        _ = _ := by simp
    rw [hsum]
    ring

/-- Analyticity under arbitrary jointly analytic inputs. -/
theorem analyticAt_orbitInitialDifference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (d n : ℕ) {x : E} {C U V : E→ℂ} (hC : AnalyticAt ℂ C x)
    (hU : AnalyticAt ℂ U x) (hV : AnalyticAt ℂ V x) :
    AnalyticAt ℂ (fun w=>orbitInitialDifference d (C w) (U w) (V w) n) x := by
  induction n with
  | zero => exact analyticAt_const
  | succ n ih =>
    have ha : AnalyticAt ℂ (fun w=>orbitPoint d (C w) (U w) n) x :=
      AnalyticAt.comp (f:=fun w=>(C w,U w)) (analyticAt_orbitPoint_joint d n (C x,U x)) (hC.prod hU)
    have hb : AnalyticAt ℂ (fun w=>orbitPoint d (C w) (V w) n) x :=
      AnalyticAt.comp (f:=fun w=>(C w,V w)) (analyticAt_orbitPoint_joint d n (C x,V x)) (hC.prod hV)
    change AnalyticAt ℂ (fun w=>orbitInitialDifference d (C w) (U w) (V w) n*
      (∑ j∈Finset.range d,(orbitPoint d (C w) (U w) n)^j*(orbitPoint d (C w) (V w) n)^(d-1-j))) x
    exact ih.fun_mul (Finset.analyticAt_fun_sum _ fun j _=>(ha.pow j).fun_mul (hb.pow _))

/-- Actual return in the centered dynamical coordinate. -/
def centeredReturn (d p : ℕ) (c z w : ℂ) : ℂ := orbitPoint d c (z+w) p-z

/-- Auxiliary holomorphic factor of the fixed-point displacement at the old fixed point. -/
noncomputable def displacementFactor (d n : ℕ) (c z w : ℂ) : ℂ :=
  orbitInitialDifference d c (z+w) z n-1

theorem centeredReturn_factor {d n : ℕ} {c z : ℂ} (hz : PeriodicPointOfPeriod d c z n) (w : ℂ) :
    centeredReturn d n c z w=w+w*displacementFactor d n c z w := by
  have h := orbitPoint_initial_difference d n c (z+w) z
  rw [hz.2] at h
  unfold centeredReturn displacementFactor
  linear_combination h

theorem centeredReturn_commute (d m n : ℕ) (c z w : ℂ) :
    centeredReturn d m c z (centeredReturn d n c z w)=
      centeredReturn d n c z (centeredReturn d m c z w) := by
  unfold centeredReturn
  have h1 : z+(orbitPoint d c (z+w) n-z)=orbitPoint d c (z+w) n := by ring
  have h2 : z+(orbitPoint d c (z+w) m-z)=orbitPoint d c (z+w) m := by ring
  rw [h1,h2,← orbitPoint_add,← orbitPoint_add,Nat.add_comm m n]

theorem analyticAt_displacementFactor (d n : ℕ) (c z w : ℂ) :
    AnalyticAt ℂ (displacementFactor d n c z) w :=
  (analyticAt_orbitInitialDifference d n analyticAt_const (analyticAt_const.fun_add analyticAt_id)
    analyticAt_const).sub analyticAt_const

/-- The first nonzero term of the satellite return displacement obeys exact resonance:
its displacement order minus one is divisible by the multiplier order. -/
theorem satellite_factor_order_resonant {d p q j : ℕ} (hd : 2≤d)
    {c z : ℂ} (hz : ExactPeriodicPoint d c z p)
    (hq : 0<q) (hμ : IsPrimitiveRoot (cycleMultiplier d c z p) q)
    (horder : analyticOrderAt (displacementFactor d (p*q) c z) 0=(j:ℕ∞)) :
    q∣j := by
  let μ := cycleMultiplier d c z p
  let F := centeredReturn d p c z
  let H := centeredReturn d (p*q) c z
  let G := displacementFactor d (p*q) c z
  let U : ℂ→ℂ := fun w=>orbitInitialDifference d c (z+w) z p
  let D : ℂ→ℂ := fun w=>orbitInitialDifference d c (z+H w) (z+w) p
  have hfixH : PeriodicPointOfPeriod d c z (p*q) :=
    ⟨Nat.mul_pos hz.1 hq,by simpa only [orbitPoint,Function.iterate_mul] using
      Function.iterate_fixed (show (criticalIter d c)^[p] z=z from hz.periodic.2) q⟩
  have hF (w : ℂ) : F w=w*U w := by
    have he := orbitPoint_initial_difference d p c (z+w) z
    rw [hz.periodic.2] at he
    change orbitPoint d c (z+w) p-z=w*orbitInitialDifference d c (z+w) z p
    simpa [add_sub_cancel_left] using he
  have hH (w : ℂ) : H w=w+w*G w := centeredReturn_factor hfixH w
  have hF0 : F 0=0 := by rw [hF,zero_mul]
  have hH0 : H 0=0 := by rw [hH,zero_mul,zero_add]
  have hU0 : U 0=μ := by simp [U,μ,orbitInitialDifference_diag]
  have hD0 : D 0=μ := by simp [D,hH0,μ,orbitInitialDifference_diag]
  have hU : AnalyticAt ℂ U 0 :=
    analyticAt_orbitInitialDifference d p analyticAt_const (analyticAt_const.fun_add analyticAt_id)
      analyticAt_const
  have hFa : AnalyticAt ℂ F 0 := by
    exact ((analyticAt_orbitPoint_joint d p (c,z)).comp_of_eq
      (f:=fun w : ℂ=>(c,z+w)) (analyticAt_const.prod (analyticAt_const.fun_add analyticAt_id))
        (by simp)).sub analyticAt_const
  have hFc := hFa.continuousAt
  have hHa : AnalyticAt ℂ H 0 := by
    exact ((analyticAt_orbitPoint_joint d (p*q) (c,z)).comp_of_eq
      (f:=fun w : ℂ=>(c,z+w)) (analyticAt_const.prod (analyticAt_const.fun_add analyticAt_id))
        (by simp)).sub analyticAt_const
  have hDa : AnalyticAt ℂ D 0 :=
    analyticAt_orbitInitialDifference d p analyticAt_const (analyticAt_const.fun_add hHa)
      (analyticAt_const.fun_add analyticAt_id)
  have hG := analyticAt_displacementFactor d (p*q) c z 0
  obtain ⟨V,hV,hV0,hfactor⟩ := hG.analyticOrderAt_eq_natCast.1 horder
  have hfactor' : ∀ᶠ w in 𝓝 0,G w=w^j*V w := by
    simpa only [sub_zero,smul_eq_mul] using hfactor
  have hfactorF : ∀ᶠ w in 𝓝 0,G (F w)=(F w)^j*V (F w) :=
    (show Tendsto F (𝓝 0) (𝓝 0) by simpa only [hF0] using hFc.tendsto).eventually hfactor'
  have hIdentity (w : ℂ) : (H w-w)*D w=F w*G (F w) := by
    have he := orbitPoint_initial_difference d p c (z+H w) (z+w)
    have he' : F (H w)-F w=(H w-w)*D w := by
      dsimp only [F,D,centeredReturn]
      linear_combination he
    have hc : F (H w)=H (F w) := centeredReturn_commute d p (p*q) c z w
    rw [hc,hH (F w)] at he'
    linear_combination -he'
  have hE : ∀ᶠ w : ℂ in 𝓝[≠] 0,V w*D w=U w^(j+1)*V (F w) := by
    have hn : ∀ᶠ w : ℂ in 𝓝[≠] 0,w≠0 := self_mem_nhdsWithin
    filter_upwards [hfactor'.filter_mono nhdsWithin_le_nhds,hfactorF.filter_mono nhdsWithin_le_nhds,hn] with w hw hfw hw0
    have he := hIdentity w
    rw [hH,hw,hfw,hF] at he
    apply mul_left_cancel₀ (pow_ne_zero (j+1) hw0)
    rw [pow_succ,hF w]
    linear_combination he
  have hL : ContinuousAt (fun w=>V w*D w) 0 := hV.continuousAt.mul hDa.continuousAt
  have hR : ContinuousAt (fun w=>U w^(j+1)*V (F w)) 0 :=
    (hU.continuousAt.pow _).mul (hV.continuousAt.comp_of_eq hFc hF0)
  have he0 := tendsto_nhds_unique
    ((hL.tendsto.mono_left nhdsWithin_le_nhds).congr' hE)
    (hR.tendsto.mono_left nhdsWithin_le_nhds)
  change V 0*D 0=U 0^(j+1)*V (F 0) at he0
  rw [hD0,hU0,hF0] at he0
  have heμ : μ=μ^(j+1) := by
    apply mul_right_cancel₀ hV0
    simpa only [mul_comm μ (V 0)] using he0
  have hμ0 : μ≠0 := hμ.ne_zero hq.ne'
  have hμj : μ^j=1 := by
    apply mul_right_cancel₀ hμ0
    rw [← pow_succ,one_mul]
    exact heμ.symm
  exact (hμ.pow_eq_one_iff_dvd j).1 hμj

end GeneralMultibrot.SatelliteMultiplicity
