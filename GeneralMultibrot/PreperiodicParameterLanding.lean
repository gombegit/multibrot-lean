module

public import GeneralMultibrot.RepellingRayContinuation
public import GeneralMultibrot.PeriodicParameterLanding

@[expose] public section

/-! All eventually periodic parameter phases land. The finite candidate
set consists of algebraic parabolic-return parameters and the actual
critical-orbit repetition parameters. We do not equate those alternatives
or assert uniqueness of a rational address. -/

open Set Filter Topology Metric Complex Function Polynomial

namespace GeneralMultibrot.PreperiodicParameterLanding
open ActualDynamicalBoettcher ActualParameterBoettcher
open DynamicalBoettcherGlobal DynamicalRays RepellingRayContinuation
open PeriodicParameterExclusion ActualPeriodicParameterLanding
open GeneralMultibrot.RationalRayLanding GeneralMultibrot.RayPullbackLanding

set_option maxHeartbeats 1200000

/-- An actual same-phase parameter cluster must equal the dynamically
persistent landing point, because c itself is on that actual ray at
d times its critical potential. -/
theorem phase_cluster_eq_of_persistent_tail {d : ℕ} (hd : 2≤d)
    {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ) {c₀ z₀ u : ℂ}
    (hc₀ : c₀∈multibrotSet d) (hu : ‖u‖=1)
    (hcl : c₀∈closure (phaseParameters d φ u))
    (hTail : ∀ ε>0,∃ T>0,∀ᶠ c in 𝓝 c₀,∀ t∈Ioc (greenPotential d c 0) T,
      ‖rayPt χ c u t-z₀‖<ε) : c₀=z₀ := by
  let A := phaseParameters d φ u
  have hfilter : (𝓝[A] c₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hgcont := continuous_parameterPotential d hd
  have hg0 : greenPotential d c₀ 0=0 := greenPotential_zero_of_mem hd hc₀
  have hconv : Tendsto (id:ℂ→ℂ) (𝓝[A] c₀) (𝓝 z₀) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨T,hT,hTail'⟩ := hTail ε hε
    have hG : ∀ᶠ c in 𝓝 c₀,(d:ℝ)*greenPotential d c 0<T := by
      have hC : Continuous (fun c:ℂ=>(d:ℝ)*greenPotential d c 0) := continuous_const.mul hgcont
      have hv : (d:ℝ)*greenPotential d c₀ 0<T := by simpa [hg0] using hT
      exact (hC.continuousAt (x:=c₀)).eventually (Iio_mem_nhds hv)
    filter_upwards [self_mem_nhdsWithin,hTail'.filter_mono nhdsWithin_le_nhds,
      hG.filter_mono nhdsWithin_le_nhds] with c hc ht hG'
    have hgpos := greenPotential_pos_of_not_mem hd hc.1
    have hdR : 1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
    have hcrit : greenPotential d c 0<(d:ℝ)*greenPotential d c 0 := by
      simpa [one_mul] using mul_lt_mul_of_pos_right hdR hgpos
    have h := ht _ ⟨hcrit,hG'.le⟩
    change dist c z₀<ε
    rw [dist_eq_norm]
    calc
      ‖c-z₀‖ = ‖rayPt χ c u ((d:ℝ)*greenPotential d c 0)-z₀‖ :=
        congrArg (fun z=>‖z-z₀‖) (phase_parameter_on_ray hd C hu hc)
      _ < ε := h
  exact tendsto_nhds_unique
    (show Tendsto (id:ℂ→ℂ) (𝓝[A] c₀) (𝓝 c₀) from nhdsWithin_le_nhds) hconv

/-- Once the actual critical orbit reaches a point fixed by its n-th
iterate, every later point is periodic under that same iterate. -/
theorem critical_orbit_repetition_from {d k j n : ℕ} {c w : ℂ}
    (hk : criticalOrbit d c k=w) (hw : orbitPoint d c w n=w) (hj : k≤j) :
    criticalOrbit d c (j+n)=criticalOrbit d c j := by
  have he : j-k+k=j := Nat.sub_add_cancel hj
  change orbitPoint d c 0 (j+n)=orbitPoint d c 0 j
  calc
    _ = orbitPoint d c 0 ((j-k)+(n+k)) := by congr 1; omega
    _ = orbitPoint d c (orbitPoint d c (orbitPoint d c 0 k) n) (j-k) := by
      rw [orbitPoint_add,orbitPoint_add]
    _ = orbitPoint d c (orbitPoint d c 0 k) (j-k) := by rw [orbitPoint_at_critical,hk,hw]
    _ = orbitPoint d c 0 j := by rw [← orbitPoint_add,he]

/-- There are only finitely many actual parameters at which fixed
positive-time critical iterates coincide. This uses exact polynomial degrees,
not a numerical approximation to centers. -/
theorem finite_critical_orbit_repetition {d k n : ℕ} (hd : 2≤d) (hk : 0<k) (hn : 0<n) :
    {c : ℂ | criticalOrbit d c (k+n)=criticalOrbit d c k}.Finite := by
  let Q := criticalOrbitPolynomial d (k+n)-criticalOrbitPolynomial d k
  have hdeg1 : (criticalOrbitPolynomial d k).natDegree=d^(k-1) := by
    have h := (monic_degree_criticalOrbitPolynomial hd (k-1)).2
    rwa [show k-1+1=k by omega] at h
  have hdeg2 : (criticalOrbitPolynomial d (k+n)).natDegree=d^(k+n-1) := by
    have h := (monic_degree_criticalOrbitPolynomial hd (k+n-1)).2
    rwa [show k+n-1+1=k+n by omega] at h
  have hQ : Q≠0 := by
    intro he
    have he' := congrArg Polynomial.natDegree (sub_eq_zero.mp he)
    rw [hdeg2,hdeg1] at he'
    have hlt : d^(k-1)<d^(k+n-1) := pow_lt_pow_right₀ (by omega : 1<d) (by omega)
    exact hlt.ne he'.symm
  have hEq : {c : ℂ | criticalOrbit d c (k+n)=criticalOrbit d c k} = Q.rootSet ℂ := by
    ext c
    rw [Polynomial.mem_rootSet_of_ne hQ]
    change criticalOrbit d c (k+n)=criticalOrbit d c k ↔ aeval c Q=0
    rw [Polynomial.coe_aeval_eq_eval,show Q=criticalOrbitPolynomial d (k+n)-criticalOrbitPolynomial d k from rfl,
      Polynomial.eval_sub,eval_criticalOrbitPolynomial,eval_criticalOrbitPolynomial,sub_eq_zero]
  rw [hEq]
  exact Polynomial.rootSet_finite Q ℂ

/-- Every cluster of an eventually periodic parameter phase is a member
of one of two genuine finite algebraic loci: multiplier-one return or
critical orbit repetition at times m+1, m+n+1. -/
theorem eventual_phase_cluster_finite_alternatives {d : ℕ} (hd : 2≤d)
    {c₀ u : ℂ} (hc₀ : c₀∈multibrotSet d) (hu : ‖u‖=1)
    {m n : ℕ} (hn : 0<n) (hphase : (u^(d^m))^(d^n)=u^(d^m))
    (hcl : c₀∈closure (phaseParameters d (fun p=>globalPhi d hd p.1 p.2) u)) :
    (∃ w : ℂ,PeriodicPointOfPeriod d c₀ w n ∧ cycleMultiplier d c₀ w n=1) ∨
      criticalOrbit d c₀ (m+1+n)=criticalOrbit d c₀ (m+1) := by
  let φ := fun p : ℂ × ℂ=>globalPhi d hd p.1 p.2
  let χ := fun p : ℂ × ℂ=>globalChi d hd p.1 p.2
  let C := globalChart d hd
  have hv : ‖u^(d^m)‖=1 := by simp [norm_pow,hu]
  obtain ⟨w,hfix,hJ,hland⟩ := periodic_ray_lands hd C hc₀ hv hn hphase
  have hfix' : PeriodicPointOfPeriod d c₀ w n := ⟨hn,hfix⟩
  have hsnail := PeriodicRaySnail.periodic_ray_snail hd C hc₀ hv hn hphase hland
  have he : deriv ((criticalIter d c₀)^[n]) w = cycleMultiplier d c₀ w n := (hasDerivAt_orbitPoint d c₀ w n).deriv
  rw [he] at hsnail
  rcases hsnail with hm|hrep
  · exact Or.inl ⟨w,hfix',hm⟩
  · right
    obtain ⟨z,hz,hzJ,hzland⟩ := ray_landing_pullback_iterate hd C hc₀ hu m hland
    have hz' : orbitPoint d c₀ z m=w := hz
    by_cases hmul : cycleMultiplier d c₀ z m=0
    · obtain ⟨i,hi,hiz⟩ := (cycleMultiplier_eq_zero_iff hd c₀ z m).1 hmul
      have he : m-i+i=m := Nat.sub_add_cancel hi.le
      have hw : criticalOrbit d c₀ (m-i)=w := by
        have h := hz'
        rw [← he,orbitPoint_add,hiz,orbitPoint_at_critical] at h
        exact h
      exact critical_orbit_repetition_from hw hfix (by omega)
    · have hTail := periodic_ray_persistent_tail hd C hc₀ hv hn hphase hfix hrep hland
      have hTail' := noncritical_pullback_persistent_tail hd C hc₀ hu hz' hmul hzland hTail
      have hcz := phase_cluster_eq_of_persistent_tail hd C hc₀ hu hcl hTail'
      have hc1 : criticalOrbit d c₀ 1=c₀ := criticalOrbit_one_of_pos (by omega : 0<d) c₀
      have hw : criticalOrbit d c₀ (m+1)=w := by
        change orbitPoint d c₀ 0 (m+1)=w
        rw [orbitPoint_add,orbitPoint_at_critical,hc1]
        exact (congrArg (fun b=>orbitPoint d c₀ b m) hcz).trans hz'
      exact critical_orbit_repetition_from hw hfix (by omega)

/-- Every eventually periodic actual external parameter phase lands,
for every degree, with the finite algebraic alternatives stated above. -/
theorem eventual_parameter_ray_lands {d : ℕ} (hd : 2≤d)
    (E : ParameterRaysCore.ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {u : ℂ} (hu : ‖u‖=1) {m n : ℕ} (hn : 0<n)
    (hphase : (u^(d^m))^(d^n)=u^(d^m)) :
    ∃ c : ℂ,c∈multibrotSet d ∧
      ((∃ w : ℂ,PeriodicPointOfPeriod d c w n ∧ cycleMultiplier d c w n=1) ∨
        criticalOrbit d c (m+1+n)=criticalOrbit d c (m+1)) ∧
      Tendsto (ParameterRaysCore.rayPt E u) (𝓝[>] 0) (𝓝 c) := by
  let S₁ := {c : ℂ | ∃ z : ℂ,PeriodicPointOfPeriod d c z n ∧ cycleMultiplier d c z n=1}
  let S₂ := {c : ℂ | criticalOrbit d c (m+1+n)=criticalOrbit d c (m+1)}
  have hS : (S₁∪S₂).Finite :=
    (finite_parameters_of_period_multiplier hd hn 1).union
      (finite_critical_orbit_repetition hd (by omega : 0<m+1) hn)
  have hcluster : closure (phaseParameters d (fun p=>globalPhi d hd p.1 p.2) u) ∩ multibrotSet d ⊆ S₁∪S₂ :=
    fun c hc=>eventual_phase_cluster_finite_alternatives hd hc.2 hu hn hphase hc.1
  obtain ⟨c,hc,hland⟩ := parameter_ray_lands_of_finite_phase_cluster hd E hE hu hS hcluster
  exact ⟨c,ParameterRaysCore.ray_landing_mem hd E hu hland,hc,hland⟩


/-- The actual single normalized exterior chart, chosen once independently
of the angle. -/
noncomputable def canonicalExteriorData (d : ℕ) (hd : 2≤d) : ParameterRaysCore.ExteriorData d :=
  Classical.choose (actual_exteriorData d hd)

theorem canonicalExteriorData_eq (d : ℕ) (hd : 2≤d) :
    ∀ c,(canonicalExteriorData d hd).chart c=parameterPhi d hd c :=
  (Classical.choose_spec (actual_exteriorData d hd)).1

/-- Actual all-degree rational external parameter-ray landing. Both the
normalized chart and the actual finite landing point are constructed
without any MLC hypothesis. The two algebraic candidate alternatives are
retained rather than asserted to coincide. -/
theorem actual_rational_parameter_ray_lands (d : ℕ) (hd : 2≤d)
    (a : ℤ) {q : ℕ} (hq : 0<q) :
    ∃ c : ℂ,c∈multibrotSet d ∧
      Tendsto (ParameterRaysCore.rayPt (canonicalExteriorData d hd) (rationalPhase a q))
      (𝓝[>] 0) (𝓝 c) ∧
      ∃ m n : ℕ,0<n ∧
        ((∃ w : ℂ,PeriodicPointOfPeriod d c w n ∧ cycleMultiplier d c w n=1) ∨
          criticalOrbit d c (m+1+n)=criticalOrbit d c (m+1)) := by
  let u := rationalPhase a q
  have huQ : u^q=1 := rationalPhase_pow hq
  have hu : ‖u‖=1 := by
    have h := congrArg norm huQ
    rw [norm_pow,norm_one] at h
    apply (pow_left_inj₀ (norm_nonneg _) (zero_le_one : (0:ℝ)≤1) hq.ne').mp
    simpa using h
  obtain ⟨m,n,hn,hphase⟩ := root_of_unity_eventually_periodic d hq huQ
  obtain ⟨c,hc,hclass,hland⟩ := eventual_parameter_ray_lands hd (canonicalExteriorData d hd)
    (canonicalExteriorData_eq d hd) hu hn hphase
  exact ⟨c,hc,hland,m,n,hn,hclass⟩

end GeneralMultibrot.PreperiodicParameterLanding
