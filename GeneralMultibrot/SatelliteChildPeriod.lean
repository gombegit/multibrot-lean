/-
The actual nonold satellite branches near a primitive q-th root have exact
period p*q. Shorter multiples of p are excluded by the nonvanishing initial-point
divided difference; nonmultiples of p are excluded by phase continuity.
-/
module

public import GeneralMultibrot.SatelliteMultiplicity

@[expose] public section

open Set Filter Topology Metric Function Complex
open scoped BigOperators

namespace GeneralMultibrot.SatelliteMultiplicity

theorem continuous_orbitInitialDifference_joint (d n : ℕ) :
    Continuous (fun v : ℂ × (ℂ × ℂ)=>orbitInitialDifference d v.1 v.2.1 v.2.2 n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have ha : Continuous (fun v : ℂ × (ℂ × ℂ)=>orbitPoint d v.1 v.2.1 n) :=
      (continuous_orbitPoint_joint d n).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have hb : Continuous (fun v : ℂ × (ℂ × ℂ)=>orbitPoint d v.1 v.2.2 n) :=
      (continuous_orbitPoint_joint d n).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    change Continuous (fun v : ℂ × (ℂ × ℂ)=>orbitInitialDifference d v.1 v.2.1 v.2.2 n*
      (∑ j∈Finset.range d,(orbitPoint d v.1 v.2.1 n)^j*(orbitPoint d v.1 v.2.2 n)^(d-1-j)))
    exact ih.mul (continuous_finsetSum _ fun j _=>(ha.pow j).mul (hb.pow _))

/-- Actual child-period persistence in the punctured neighborhood, with no arbitrary
choice between old and new branches. All eventual hypotheses concern the original family. -/
theorem satellite_child_exact_period_eventually {d p q : ℕ} (hq : 2≤q) {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) (hμ : IsPrimitiveRoot (cycleMultiplier d c z p) q)
    {ι : Type*} {l : Filter ι} {C X Y : ι→ℂ}
    (hC : Tendsto C l (𝓝 c)) (hX : Tendsto X l (𝓝 z)) (hY : Tendsto Y l (𝓝 z))
    (hfixX : ∀ᶠ u in l,orbitPoint d (C u) (X u) (p*q)=X u)
    (hfixY : ∀ᶠ u in l,orbitPoint d (C u) (Y u) p=Y u)
    (hXY : ∀ᶠ u in l,X u≠Y u) :
    ∀ᶠ u in l,ExactPeriodicPoint d (C u) (X u) (p*q) := by
  have hpq : 0<p*q := Nat.mul_pos hz.1 (by omega)
  have hpair := hC.prodMk_nhds hX
  have htriple := hC.prodMk_nhds (hX.prodMk_nhds hY)
  have hshort : ∀ᶠ u in l,∀ j∈Finset.range (p*q),j≠0 → orbitPoint d (C u) (X u) j≠X u := by
    refine (Filter.eventually_all_finset (Finset.range (p*q))).2 ?_
    intro j hj
    by_cases hj0 : j=0
    · exact Eventually.of_forall (fun _ hn=>False.elim (hn hj0))
    by_cases hdiv : p∣j
    · obtain ⟨k,hk⟩ := hdiv
      have hk0 : k≠0 := by intro he;apply hj0;simp [hk,he]
      have hlt := Finset.mem_range.1 hj
      rw [hk] at hlt
      have hkq : k<q := Nat.lt_of_mul_lt_mul_left hlt
      have hμne : (cycleMultiplier d c z p)^k≠1 := by
        intro he
        have h := (hμ.pow_eq_one_iff_dvd k).1 he
        exact (not_le_of_gt hkq) (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h)
      have hfactor : orbitInitialDifference d c z z j≠1 := by
        rw [orbitInitialDifference_diag,hk,cycleMultiplier_multiple hz.periodic]
        exact hμne
      have hlim : Tendsto (fun u=>orbitInitialDifference d (C u) (X u) (Y u) j) l
          (𝓝 (orbitInitialDifference d c z z j)) :=
        (continuous_orbitInitialDifference_joint d j).continuousAt.tendsto.comp htriple
      have hne1 := hlim.eventually_ne hfactor
      filter_upwards [hfixY,hXY,hne1] with u hy hxy hne _
      intro hx
      have hyj : orbitPoint d (C u) (Y u) j=Y u := by
        rw [hk]
        simpa only [orbitPoint,Function.iterate_mul] using
          (Function.iterate_fixed (show (criticalIter d (C u))^[p] (Y u)=Y u from hy) k)
      have h := orbitPoint_initial_difference d j (C u) (X u) (Y u)
      rw [hx,hyj] at h
      have hc : (X u-Y u)*(orbitInitialDifference d (C u) (X u) (Y u) j-1)=0 := by
        linear_combination -h
      exact hne (sub_eq_zero.mp ((mul_eq_zero.1 hc).resolve_left (sub_ne_zero.mpr hxy)))
    · have hneq : orbitPoint d c z j≠z := by
        intro he
        have h := (show IsPeriodicPt (criticalIter d c) j z from he).minimalPeriod_dvd
        rw [hz.2] at h
        exact hdiv h
      have hlim : Tendsto (fun u=>orbitPoint d (C u) (X u) j) l
          (𝓝 (orbitPoint d c z j)) :=
        (continuous_orbitPoint_joint d j).continuousAt.tendsto.comp hpair
      exact ((hlim.sub hX).eventually_ne (sub_ne_zero.mpr hneq)).mono
        (fun _ hne _=>sub_ne_zero.mp hne)
  filter_upwards [hfixX,hshort] with u hu hdiff
  have hp : IsPeriodicPt (criticalIter d (C u)) (p*q) (X u) := hu
  have hminpos := hp.minimalPeriod_pos hpq
  have hminle := hp.minimalPeriod_le hpq
  refine ⟨hpq,le_antisymm hminle ?_⟩
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  exact hdiff _ (Finset.mem_range.2 hlt') (Nat.ne_of_gt hminpos)
    (iterate_minimalPeriod (f:=criticalIter d (C u)) (x:=X u))

end GeneralMultibrot.SatelliteMultiplicity
