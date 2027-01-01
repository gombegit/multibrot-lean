/-
Exact local multiplier branching order at every center, arbitrary d≥2.
The critical-orbit transversality theorem is used at the actual center of the same family.
-/
module

public import GeneralMultibrot.HyperbolicComponents
public import GeneralMultibrot.CenterTransversality
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

open Set Filter Topology Metric Function

namespace GeneralMultibrot

/-- The actual chain rule for parameter motion and moving initial point at once. -/
theorem hasDerivAt_moving_orbitPoint (d n : ℕ) {c : ℂ} {ψ : ℂ → ℂ} {v : ℂ}
    (hψ : HasDerivAt ψ v c) :
    HasDerivAt (fun t : ℂ => orbitPoint d t (ψ t) n)
      (parameterSlope d c (ψ c) n + cycleMultiplier d c (ψ c) n * v) c := by
  induction n with
  | zero => simpa using hψ
  | succ n ih =>
      have hf : (fun t : ℂ => orbitPoint d t (ψ t) (n+1)) =
        (fun t : ℂ => orbitPoint d t (ψ t) n)^d + id := by
        funext t
        simp only [orbitPoint_succ,Pi.pow_apply,Pi.add_apply,id_eq]
      rw [hf,parameterSlope_succ,cycleMultiplier_succ]
      convert (ih.pow d).add (hasDerivAt_id c) using 1; ring

/-- The periodic-point branch through the critical point at an exact center has a simple zero.
This uses the general-d transversality theorem rather than assuming a multiplier chart. -/
theorem deriv_center_periodic_branch_ne_zero {d p : ℕ} (hd : 2 ≤ d) {c : ℂ} {ψ : ℂ → ℂ}
    (hc : IsCenter d c p) (hψ0 : ψ c = 0) (hψ : AnalyticAt ℂ ψ c)
    (hfix : ∀ᶠ t in 𝓝 c, orbitPoint d t (ψ t) p = ψ t) : deriv ψ c ≠ 0 := by
  have hder := hψ.differentiableAt.hasDerivAt
  have he := (hasDerivAt_moving_orbitPoint d p hder).unique
    (hder.congr_of_eventuallyEq hfix)
  rw [hψ0,hc.multiplier_zero hd,zero_mul,add_zero] at he
  have htrans := CenterTransversality.deriv_criticalOrbit_ne_zero_of_center hd
    hc.1 c hc.periodic.2
  rw [deriv_criticalOrbit] at htrans
  rwa [← he]

/-- Every exact center has local multiplier branching order *exactly d−1*, for the actual
single-valued attracting multiplier function on its period locus. -/
theorem analyticOrderAt_attractingMultiplier_center {d p : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (hc : IsCenter d c p) :
    analyticOrderAt (attractingMultiplier d p) c = (↑(d-1) : ℕ∞) := by
  have hmzero := hc.multiplier_zero hd
  have hm1 : cycleMultiplier d c 0 p ≠ 1 := by rw [hmzero]; exact zero_ne_one
  obtain ⟨ψ,hψ0,hψ,hfix⟩ := exists_analytic_periodic_branch hc.periodic.2 hm1
  have hψder := deriv_center_periodic_branch_ne_zero hd hc hψ0 hψ hfix
  have hψord : analyticOrderAt ψ c = 1 :=
    hψ.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hψ0 hψder
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let g (i : ℕ) (t : ℂ) := (d : ℂ) * orbitPoint d t (ψ t) i ^ (d-1)
  have hga (i : ℕ) : AnalyticAt ℂ (g i) c := by
    have hp : AnalyticAt ℂ (fun t : ℂ => (t,ψ t)) c := analyticAt_id.prod hψ
    have ho : AnalyticAt ℂ (fun t : ℂ => orbitPoint d t (ψ t) i) c :=
      AnalyticAt.comp (f := fun t : ℂ => (t,ψ t)) (analyticAt_orbitPoint_joint d i (c,ψ c)) hp
    exact analyticAt_const.mul (ho.pow (d-1))
  have hg0 : analyticOrderAt (g 0) c = (↑(d-1) : ℕ∞) := by
    have he : g 0 = (fun _ : ℂ => (d : ℂ)) * ψ ^ (d-1) := by
      funext t
      simp [g]
    rw [he,analyticOrderAt_const_mul (hψ.pow _),ite_eq_right hd0,analyticOrderAt_pow hψ,hψord]
    simp
  have hgpositive (i : ℕ) (hi : 0 < i) (hip : i < p) : analyticOrderAt (g i) c = 0 := by
    apply (hga i).analyticOrderAt_eq_zero.2
    have hn : orbitPoint d c 0 i ≠ 0 := by
      intro hzero
      have h := (show IsPeriodicPt (criticalIter d c) i 0 from hzero).minimalPeriod_le hi
      rw [hc.2] at h
      exact (not_le_of_gt hip) h
    dsimp [g]
    rw [hψ0]
    exact mul_ne_zero hd0 (pow_ne_zero _ hn)
  have horder (k : ℕ) (hk : k < p) :
      analyticOrderAt (fun t : ℂ => cycleMultiplier d t (ψ t) (k+1)) c =
        (↑(d-1) : ℕ∞) := by
    induction k with
    | zero => simpa [cycleMultiplier_one,g] using hg0
    | succ k ih =>
        have he : (fun t : ℂ => cycleMultiplier d t (ψ t) (k+1+1)) =
            g (k+1) * (fun t : ℂ => cycleMultiplier d t (ψ t) (k+1)) := by
          funext t
          exact cycleMultiplier_succ d t (ψ t) (k+1)
        rw [he,analyticOrderAt_mul (hga _) (analyticAt_branch_multiplier hψ),
          hgpositive (k+1) (by omega) hk,ih (by omega),zero_add]
  have hpred : p-1+1=p := Nat.sub_add_cancel hc.1
  have hord := horder (p-1) (by omega)
  rw [hpred] at hord
  have hcL : c∈attractingPeriodLocus d p := ⟨0,hc,by rw [hmzero,norm_zero]; norm_num⟩
  have hma := analyticAt_branch_multiplier (d:=d) (n:=p) hψ
  have hmem : {u : ℂ | ‖u‖ < 1} ∈ 𝓝 (cycleMultiplier d c (ψ c) p) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp [Set.mem_ofPred_eq,hψ0,hmzero])
  have heq : (fun t : ℂ => cycleMultiplier d t (ψ t) p) =ᶠ[𝓝 c] attractingMultiplier d p := by
    filter_upwards [(isOpen_attractingPeriodLocus d p).mem_nhds hcL,hfix,
      hma.continuousAt.preimage_mem_nhds hmem] with t ht htf htm
    exact (attractingMultiplier_eq_of_attracting hd ht ⟨hc.1,htf⟩ htm).symm
  rwa [analyticOrderAt_congr heq] at hord

end GeneralMultibrot
