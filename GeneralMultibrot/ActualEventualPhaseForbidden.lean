/-
A finite physical forbidden cut for simultaneous actual eventually
periodic ray lifting. It uses ALL phases of bounded angular preperiod
and a given return period, and all relevant algebraic critical
relations. No hyperbolicity or local-connectivity assumption.
-/
module
public import GeneralMultibrot.ActualFiniteCutPeriodicLamination
public import GeneralMultibrot.ActualPeriodicLandingJointEndpoint

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.PeriodicParameterExclusion GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.PreperiodicParameterLanding GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ExteriorCovering GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.Levin GeneralMultibrot.ActualParameterBoettcher
namespace GeneralMultibrot.ActualEventualPhaseForbidden
set_option maxHeartbeats 2400000

/-- All true phases of preperiod at most m and return period dividing n. -/
def eventualPhaseSet (d m n:ℕ):Set ℂ:={u | ‖u‖=1 ∧
  (u^(d^m))^(d^n)=u^(d^m)}

theorem eventualPhaseSet_finite {d m n:ℕ} (hd:2≤d) (hn:0<n):
    (eventualPhaseSet d m n).Finite:=by
  let D:=d^m*(d^n-1)
  have hdm:0<d^m:=pow_pos (by omega) _
  have hdn:1<d^n:=one_lt_pow₀ (by omega:1<d) hn.ne'
  have hD:0<D:=Nat.mul_pos hdm (by omega)
  refine (finite_preimage_finset (d:=D) hD 0 (finite_singleton (1:ℂ))).subset ?_
  intro u hu
  have hU:u≠0:=norm_ne_zero_iff.1 (by rw [hu.1];norm_num)
  change criticalIter D 0 u∈({1}:Set ℂ)
  rw [mem_singleton_iff,criticalIter,add_zero]
  have he:(u^(d^m))^(d^n-1+1)=u^(d^m):=by rw [Nat.sub_add_cancel hdn.le,hu.2]
  rw [pow_succ] at he
  have hE:(u^(d^m))^(d^n-1)=1:=
    mul_right_cancel₀ (pow_ne_zero _ hU) (by simpa using he)
  rw [pow_mul]
  exact hE

theorem eventualPhaseSet_pow_forward {d m n:ℕ} {u:ℂ}
    (hu:u∈eventualPhaseSet d m n) (j:ℕ):
    u^(d^j)∈eventualPhaseSet d m n:=by
  refine ⟨by simp [norm_pow,hu.1],?_⟩
  have he:=congrArg (fun z:ℂ=>z^(d^j)) hu.2
  simpa only [←pow_mul, mul_assoc, mul_left_comm, mul_comm] using he

theorem eventualPhaseSet_of_early_periodicity {d m n j:ℕ} {u:ℂ}
    (hj:j≤m) (hu:‖u‖=1) (hP:(u^(d^j))^(d^n)=u^(d^j)):
    u∈eventualPhaseSet d m n:=by
  refine ⟨hu,?_⟩
  have he:=congrArg (fun z:ℂ=>z^(d^(m-j))) hP
  change (u^(d^m))^(d^n)=u^(d^m)
  rw [show m=j+(m-j) by omega,pow_add,pow_mul]
  simpa only [←pow_mul,mul_assoc,mul_left_comm,mul_comm] using he

/-- Finite critical-repetition exceptions needed either at an endpoint
of an m-iterate lift or a landing of a forbidden phase ray. -/
def eventualCriticalExceptions (d m n:ℕ):Set ℂ:=
  parabolicReturnParameters d n ∪ ⋃ j:Fin (m+1),
    {c | criticalOrbit d c ((j.val+1)+n)=criticalOrbit d c (j.val+1)}

theorem eventualCriticalExceptions_finite {d m n:ℕ} (hd:2≤d) (hn:0<n):
    (eventualCriticalExceptions d m n).Finite:=
  (parabolicReturnParameters_finite hd hn).union
    (finite_iUnion fun j:Fin (m+1)=>finite_critical_orbit_repetition hd (Nat.succ_pos j.val) hn)

theorem eventualCriticalExceptions_avoids_repelling {d m n:ℕ} (hd:2≤d) (hn:0<n)
    {c:ℂ}(hc:c∈RepellingInfinite d):c∉eventualCriticalExceptions d m n:=by
  rintro (h|h)
  · obtain ⟨z,hz,hμ⟩:=h
    have hR:=hc.2.1 z n hz
    rw [hμ,norm_one] at hR
    exact (lt_irrefl 1) hR
  · obtain ⟨j,hj⟩:=mem_iUnion.mp h
    exact (by omega:((j.val+1)+n)≠(j.val+1)) (hc.2.2 hj)

/-- True forbidden physical cut including the actual phase ray
closures. No arbitrary wake labeling is involved. -/
def eventualForbidden (d:ℕ) (hd:2≤d) (m n:ℕ):Set ℂ:=
  eventualCriticalExceptions d m n ∪ ⋃u:eventualPhaseSet d m n,
    closure (phaseParameters d (fun p=>globalPhi d hd p.1 p.2) (u:ℂ))

theorem eventualForbidden_closed {d m n:ℕ} (hd:2≤d) (hn:0<n):
    IsClosed (eventualForbidden d hd m n):=by
  classical
  letI:Finite (eventualPhaseSet d m n):=(eventualPhaseSet_finite (m:=m) hd hn).to_subtype
  exact (eventualCriticalExceptions_finite (m:=m) hd hn).isClosed.union
    (isClosed_iUnion_of_finite fun _=>isClosed_closure)

theorem eventualForbidden_on_M {d m n:ℕ} (hd:2≤d) (hn:0<n):
    multibrotSet d∩eventualForbidden d hd m n⊆eventualCriticalExceptions d m n:=by
  intro c hc
  rcases hc.2 with h|h
  · exact h
  · obtain ⟨u,hu⟩:=mem_iUnion.mp h
    rcases eventual_phase_cluster_finite_alternatives hd hc.1 u.2.1 hn u.2.2 hu with h|h
    · exact Or.inl h
    · exact Or.inr (mem_iUnion.mpr ⟨⟨m,Nat.lt_succ_self m⟩,h⟩)

theorem eventualForbidden_finite_on_M {d m n:ℕ} (hd:2≤d) (hn:0<n):
    (multibrotSet d∩eventualForbidden d hd m n).Finite:=
  (eventualCriticalExceptions_finite hd hn).subset (eventualForbidden_on_M hd hn)

theorem eventualForbidden_avoids_repelling {d m n:ℕ} (hd:2≤d) (hn:0<n)
    {c:ℂ} (hc:c∈RepellingInfinite d):c∉eventualForbidden d hd m n:=fun h=>
  eventualCriticalExceptions_avoids_repelling (m:=m) hd hn hc
    (eventualForbidden_on_M hd hn ⟨hc.1,h⟩)

theorem phaseAllowed_of_eventualForbidden_avoid {d m n:ℕ} (hd:2≤d)
    {c u:ℂ} (hu:u∈eventualPhaseSet d m n) (hc:c∉eventualForbidden d hd m n):
    PhaseAllowed d (fun p=>globalPhi d hd p.1 p.2) c u:=by
  intro i hi
  apply hc
  exact Or.inr (mem_iUnion.mpr ⟨⟨u^(d^i),eventualPhaseSet_pow_forward hu i⟩,subset_closure hi⟩)

theorem periodicLandingDomain_of_eventualForbidden_avoid {d m n:ℕ} (hd:2≤d)
    {c v:ℂ} (hv:‖v‖=1) (hP:v^(d^n)=v)
    (hc:c∉eventualForbidden d hd m n):
    c∈LandingDomain d (fun p=>globalPhi d hd p.1 p.2) v n:=by
  refine ⟨phaseAllowed_of_eventualForbidden_avoid hd
      (eventualPhaseSet_of_early_periodicity (j:=0) (Nat.zero_le m) hv (by simpa using hP)) hc,
    fun h=>hc (Or.inl (Or.inl h))⟩

/-- A periodic endpoint avoids every actual positive critical value
of an m-iterate, using the genuine finite-repetition exclusion. -/
theorem periodic_endpoint_avoids_critical_values {d m n:ℕ} (hd:2≤d)
    {c w:ℂ} (hc:c∉eventualForbidden d hd m n)
    (hFix:orbitPoint d c w n=w):
    w∉criticalValueSet d c m:=by
  apply not_mem_criticalValueSet_iff.mpr
  intro j hj hjm he
  have hR:criticalOrbit d c (j+n)=criticalOrbit d c j:=by
    change orbitPoint d c 0 (j+n)=orbitPoint d c 0 j
    rw [Nat.add_comm,orbitPoint_add,orbitPoint_at_critical,←he,hFix]
  have hj':j-1+1=j:=by omega
  have hF: c∈eventualCriticalExceptions d m n:=by
    refine Or.inr (mem_iUnion.mpr ⟨⟨j-1,by omega⟩,?_⟩)
    change criticalOrbit d c (j-1+1+n)=criticalOrbit d c (j-1+1)
    rwa [hj']
  exact hc (Or.inl hF)

/-- A true periodic ray, at positive potential, avoids all actual
critical values of the m-iterate on the forbidden-cut complement.
If an escaping ray met a critical orbit value, its high Böttcher
coordinate would force the parameter phase into the finite
eventualPhaseSet excluded above. -/
theorem periodic_positive_ray_avoids_critical_values {d m n:ℕ} (hd:2≤d) (hn:0<n)
    {c v:ℂ} (hv:‖v‖=1) (hP:v^(d^n)=v)
    (hc:c∉eventualForbidden d hd m n) {t:ℝ} (ht:0<t):
    actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c v n t∉criticalValueSet d c m:=by
  let C:=globalChart d hd
  have hAllow:PhaseAllowed d (fun p=>globalPhi d hd p.1 p.2) c v:=
    (periodicLandingDomain_of_eventualForbidden_avoid hd hv hP hc).1
  apply not_mem_criticalValueSet_iff.mpr
  intro j hj hjm he
  have hG:=actualPeriodicRay_green hd C hv hn hP hAllow ht
  rw [he,greenPotential_criticalOrbit d hd] at hG
  by_cases hcM:c∈multibrotSet d
  · rw [greenPotential_zero_of_mem hd hcM,mul_zero] at hG
    exact ht.ne' hG.symm
  · have hCrit:0<greenPotential d c 0:=greenPotential_pos_of_not_mem hd hcM
    have hHigh:greenPotential d c 0<t:=by
      rw [←hG]
      exact lt_mul_of_one_lt_left hCrit (one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hj.ne')
    have hRayEq:=actualPeriodicRay_eq_high hd C hv hn hP hAllow hHigh
    have hΦ:=ray_phi_any C hv hHigh
    change globalPhi d hd c (rayPt (fun p=>globalChi d hd p.1 p.2) c v t)=((Real.exp t:ℝ):ℂ)*v at hΦ
    rw [←hRayEq,he] at hΦ
    let ζ:ℂ:=globalPhi d hd c c/((Real.exp ((d:ℝ)*greenPotential d c 0):ℝ):ℂ)
    have hExp:((Real.exp ((d:ℝ)*greenPotential d c 0):ℝ):ℂ)≠0:=ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have hζEq:globalPhi d hd c c=((Real.exp ((d:ℝ)*greenPotential d c 0):ℝ):ℂ)*ζ:=by
      dsimp [ζ]
      field_simp
    have hCG:greenPotential d c c=(d:ℝ)*greenPotential d c 0:=by
      simpa [criticalIter,zero_pow (show d≠0 by omega)] using greenPotential_step d hd c 0
    have hcHigh:greenPotential d c 0<greenPotential d c c:=by
      rw [hCG]
      exact lt_mul_of_one_lt_left hCrit (by exact_mod_cast (show 1<d by omega))
    have hζ:‖ζ‖=1:=by
      have hN:=C.phi_norm (c,c) hcHigh
      change ‖globalPhi d hd c c‖=Real.exp (greenPotential d c c) at hN
      rw [hCG] at hN
      dsimp [ζ]
      rw [norm_div,hN,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,div_self (Real.exp_pos _).ne']
    have hIt:criticalOrbit d c j=orbitPoint d c c (j-1):=by
      calc
        criticalOrbit d c j = orbitPoint d c 0 ((j-1)+1):=by
          change orbitPoint d c 0 j=orbitPoint d c 0 ((j-1)+1);rw [Nat.sub_add_cancel (by omega:1≤j)]
        _ = orbitPoint d c (orbitPoint d c 0 1) (j-1):=orbitPoint_add d c 0 (j-1) 1
        _ = orbitPoint d c c (j-1):=by
          rw [orbitPoint_at_critical,criticalOrbit_one_of_pos (by omega:0<d)]
    have hPhiIt:globalPhi d hd c (criticalOrbit d c j)=
        (globalPhi d hd c c)^(d^(j-1)):=by
      rw [hIt]
      exact globalPhi_iterate d hd hcHigh (j-1)
    have hPow:((Real.exp ((d:ℝ)*greenPotential d c 0):ℝ):ℂ)^(d^(j-1))=
        ((Real.exp t:ℝ):ℂ):=by
      rw [←ofReal_pow,←Real.exp_nat_mul,←hG]
      congr 2
      rw [Nat.cast_pow]
      calc
        (d:ℝ)^(j-1)*((d:ℝ)*greenPotential d c 0)=
          (d:ℝ)^(j-1+1)*greenPotential d c 0:=by rw [pow_succ];ring
        _=(d:ℝ)^j*greenPotential d c 0:=by rw [show j-1+1=j by omega]
    rw [hPhiIt,hζEq,mul_pow,hPow] at hΦ
    have hPhase:ζ^(d^(j-1))=v:=mul_left_cancel₀ (ofReal_ne_zero.mpr (Real.exp_pos t).ne') hΦ
    have hζP:(ζ^(d^(j-1)))^(d^n)=ζ^(d^(j-1)):=by rw [hPhase,hP]
    have hζS:=eventualPhaseSet_of_early_periodicity (m:=m) (by omega:j-1≤m) hζ hζP
    exact hc (Or.inr (mem_iUnion.mpr ⟨⟨ζ,hζS⟩,subset_closure ⟨hcM,hζEq⟩⟩))

end GeneralMultibrot.ActualEventualPhaseForbidden
