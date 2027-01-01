/-
Private GeneralMultibrot research development.
Connect actual unicritical exact periods to the verified general-d
cusp source statements. No dynamic transport is assumed: actual
bounded and large isolation transport are consequences of the
genuine cusp chart/area inputs and proved source cost geometry.
-/
module
public import GeneralMultibrot.UnboundedCuspLargeTransport
public import GeneralMultibrot.UnboundedCuspBoundedTransport
public import GeneralMultibrot.UnboundedLargeIsolationUniform
public import GeneralMultibrot.UnboundedBoundedIsolationUniformIdentity

@[expose] public section
noncomputable section
namespace GeneralMultibrot.UnboundedActualCuspTransport
open Set Filter Function Topology Metric Complex
open scoped Real BigOperators
open GeneralMultibrot.Levin GeneralMultibrot.ActualShortestPortraitSector
open UnboundedCuspTheory UnboundedCuspOrbitGeometry UnboundedLargeIsolationReturn
open UnboundedLargeIsolationTransport UnboundedLargeIsolationUniform
open UnboundedBoundedIsolationCoefficients
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

theorem actual_source_cycle {d p : ℕ} (hd : 2≤d) {c z : ℂ}
    (hp : ExactPeriodicPoint d c z p) :
    @Cycle ⟨d,hd⟩ c p (fun i=>orbitPoint d c z i) := by
  letI : CuspDegree := ⟨d,hd⟩
  change Cycle c p (fun i=>orbitPoint d c z i)
  refine ⟨hp.1,fun i=>orbitPoint_succ d c z i,?_,?_⟩
  · intro i
    rw [orbitPoint_add,hp.periodic.2]
  · intro i hi j hj h
    have hh : (⟨i,hi⟩ : Fin p)=⟨j,hj⟩ := orbitPoint_fin_injective hp h
    exact congrArg Fin.val hh

theorem actual_source_moduli {d p : ℕ} {c z : ℂ}
    (hp : ExactPeriodicPoint d c z p) {R : ℝ} (hR : MinPair d p c z R) :
    Moduli p (fun i=>orbitPoint d c z i) R := by
  refine ⟨by simpa using hR.nonzero,?_,?_,?_⟩
  · intro i
    rw [orbitPoint_zero,orbitPoint_mod_period hp.periodic i]
    exact hR.minimum _ (Nat.mod_lt _ hp.1)
  · obtain ⟨j,hj,hj0,hjr⟩ := hR.attained
    exact ⟨j,hj0,hj,hjr⟩
  · intro j hj0 hj
    exact hR.second j hj hj0

theorem actual_source_mult {d p : ℕ} (hd : 2≤d) {c z : ℂ} :
    @mult ⟨d,hd⟩ p (fun i=>orbitPoint d c z i)=cycleMultiplier d c z p := rfl

theorem actual_source_orb {d p : ℕ} {c z : ℂ} :
    (orb p (fun i=>orbitPoint d c z i):Set ℂ)=marks d p c z := by
  ext w
  simp only [orb,Finset.mem_coe,Finset.mem_image,Finset.mem_range,marks,Set.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩;exact ⟨⟨i,hi⟩,rfl⟩
  · rintro ⟨i,rfl⟩;exact ⟨i,i.isLt,rfl⟩

/-- Actual large modulus ratio yields the genuine geometry, with
the same polynomial, degree, marked phase and physical disks.
This is precisely the source input of the complete downstream
large-isolation stationary contradiction. -/
theorem actual_large_isolation_geometry_from_ratio (hU : Uniformization)
    {d : ℕ} (hd : 2≤d) {T : ℝ} (hT : 1≤T) :
    ∃ L≥1,∀ (p : ℕ) (c z : ℂ) (R : ℝ),
      ExactPeriodicPoint d c z p→2≤p→MinPair d p c z R→
      ‖cycleMultiplier d c z p‖≤2→L≤R/‖z‖→LargeIsolationGeometry d p c z T := by
  letI : CuspDegree := ⟨d,hd⟩
  obtain ⟨L,hL,hP⟩ := prop_2_6_quant hU hT
  refine ⟨L,hL,?_⟩
  intro p c z R hp hp2 hR hm hRatio
  let b := fun i=>orbitPoint d c z i
  have hC := actual_source_cycle hd hp
  have hM := actual_source_moduli hp hR
  have hm' : ‖mult p b‖≤2 := by rw [actual_source_mult hd];exact hm
  have hRatio' : L≤R/‖b 0‖ := by simpa [b] using hRatio
  obtain ⟨hInj,hPrefix⟩ := hP c p b R hC hp2 hM hm' hRatio'
  have h0 : b 0=z := rfl
  have h1 : b 1=orbitPoint d c z 1 := rfl
  have hr0 := norm_pos_iff.2 hR.nonzero
  have hActual (i : ℕ) (v : ℂ) :
      isolationBranch d c z i v=(fun w : ℂ=>w^d+c)^[i]
        (b 1+((‖z‖^d:ℝ):ℂ)*v) := rfl
  have hMem : ∀ v∈ball (0:ℂ) T,
      b 1+((‖z‖^d:ℝ):ℂ)*v∈ball (b 1) (T*‖b 0‖^d) := by
    intro v hv
    rw [h0,mem_ball_iff_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (norm_nonneg z) d),mul_comm T]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hv) (pow_pos hr0 _)
  refine ⟨?_,?_,?_⟩
  · exact hInj
  · intro i hi j hj hij v hv
    have hh := (hPrefix i (by omega)).1 (hMem v hv)
    have hmj := mem_orb hC (i:=j+1)
    have hne : b (j+1)≠b (i+1) := by
      intro he
      have he' : orbitPoint d c z ((j+1)%p)=orbitPoint d c z ((i+1)%p) := by
        rw [←orbitPoint_mod_period hp.periodic (j+1),←orbitPoint_mod_period hp.periodic (i+1)]
        exact he
      have heFin : (⟨(j+1)%p,Nat.mod_lt _ hp.1⟩:Fin p)=⟨(i+1)%p,Nat.mod_lt _ hp.1⟩ :=
        orbitPoint_fin_injective hp he'
      have heMod : (j+1)%p=(i+1)%p := congrArg Fin.val heFin
      have hji : j=i := by
        by_cases h : j+1=p
        · rw [h,Nat.mod_self,Nat.mod_eq_of_lt (by omega : i+1<p)] at heMod;omega
        · rw [Nat.mod_eq_of_lt (by omega : j+1<p),Nat.mod_eq_of_lt (by omega : i+1<p)] at heMod
          omega
      exact hij hji.symm
    have hsp := spacing_le hmj hne
    rw [norm_sub_rev] at hsp
    rw [mem_ball_iff_norm] at hh
    rw [hActual]
    refine hh.le.trans ?_
    exact (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<3)).2 hsp
  · intro i hi v hv
    have hh := (hPrefix i (by omega)).2
    have him : isolationBranch d c z i v∈(fun w : ℂ=>w^d+c)^[i] '' ball (b 1) (T*‖b 0‖^d) :=
      ⟨_,hMem v hv,(hActual i v).symm⟩
    have hnot := fun he=>Set.disjoint_left.1 hh him he
    have hpos : isolationBranch d c z i v∉ball (0:ℂ) (T*‖z‖) := by simpa [h0] using hnot
    simpa only [mem_ball_zero_iff,not_lt] using hpos

/-- Actual uniform near-one stationary ratio bound, from the
actual degree-d cusp transport and the full checked large-case
Levin contradiction. The solely remaining external analytic
input here is the displayed classical cusp uniformization/area. -/
theorem actual_stationary_ratio_bound (hU : Uniformization) {d : ℕ} (hd : 2≤d) :
    ∃ L≥1,∃ η>0,∀ (p : ℕ) (c z : ℂ) (R : ℝ),
      ExactPeriodicPoint d c z p→2≤p→MinPair d p c z R→
      cycleMultiplier d c z p≠1→‖cycleMultiplier d c z p-1‖<η→
      Nonempty (InvariantCycleData d p c z)→R < L*‖z‖ := by
  obtain ⟨T,hT,η,hη,hNo⟩ := uniform_near_one_large_isolation_nonstationary hd
  obtain ⟨L,hL,hG⟩ := actual_large_isolation_geometry_from_ratio hU hd (by linarith : 1≤T)
  refine ⟨L,hL,min η (1/2),lt_min hη (by norm_num),?_⟩
  intro p c z R hp hp2 hR hm1 hClose hA
  have hCloseη := hClose.trans_le (min_le_left _ _)
  have hClose' := hClose.trans_le (min_le_right _ _)
  have hUp : ‖cycleMultiplier d c z p‖≤2 := by
    have hh := norm_sub_norm_le (cycleMultiplier d c z p) 1
    rw [norm_one] at hh
    linarith
  by_contra! h
  have hR' : L≤R/‖z‖ := (le_div_iff₀ (norm_pos_iff.2 hR.nonzero)).2 h
  exact (hNo p c z hp hR.nonzero hm1 hCloseη (hG p c z R hp hp2 hR hUp hR')).false hA.some

/-- Bounded minimum/second-minimum modulus ratio supplies actual
closest-phase physical transport. The global closest phase is
chosen on the genuine orbit, not identified with the minimum
modulus mark. -/
theorem actual_bounded_isolation_transport_from_ratio (hU : Uniformization)
    {d : ℕ} (hd : 2≤d) {K : ℝ} (hK : 1≤K) :
    ∃ ρ C : ℝ,0<ρ ∧ 1≤C ∧
      ∀ (p : ℕ) (c z : ℂ) (R : ℝ) (hp : ExactPeriodicPoint d c z p),2≤p→
        MinPair d p c z R→cycleMultiplier d c z p≠0→‖cycleMultiplier d c z p‖≤2→
        R≤K*‖z‖→∃ i<p,∃ s : ℕ→ℝ,
          BoundedPhaseTransport d p c (orbitPoint d c z i) s ρ C := by
  letI : CuspDegree := ⟨d,hd⟩
  obtain ⟨C₂,hC₂,hCost⟩ := lemma_2_4_b hU
  let S : ℝ := Real.log 2+2*(d:ℝ)*Real.log K+2*C₂
  have hS : 0≤S := by unfold S;have hlogK := Real.log_nonneg hK;have hlog2 := Real.log_nonneg (by norm_num : (1:ℝ)≤2);positivity
  obtain ⟨ρ,C,hρ,hρ3,hC,hTr⟩ := lemma_2_5 hU hS
  refine ⟨ρ,C,hρ,hC,?_⟩
  intro p c z R hp hp2 hR hm0 hmup hRatio
  let b := fun j=>orbitPoint d c z j
  let E : Set ℂ := (orb p b:Set ℂ)
  have hCyc := actual_source_cycle hd hp
  have hM := actual_source_moduli hp hR
  have hc := (lemma_2_4_b_sets hCyc hM).1
  have hAdded := added_orb hCyc hp2 hc
  obtain ⟨hCost1,_,_⟩ := hCost c p b R hCyc hp2 hM
  have hb : ∀ j,b j≠0 := hM.ne
  have hTotal := (lemma_2_4_a hU hCyc hb hAdded).2.2.2
  have hRpos : 0<‖z‖ := norm_pos_iff.2 hR.nonzero
  have hLpos : 0<R/‖z‖ := by obtain ⟨j,hj,hj0,hjR⟩ := hR.attained;rw [←hjR];exact div_pos (hRpos.trans_le (hR.minimum j hj)) hRpos
  have hLog := Real.log_le_log hLpos ((div_le_iff₀ hRpos).2 hRatio)
  have hmLog := Real.log_le_log (norm_pos_iff.2 hm0) hmup
  have hBudget : (∑ j∈Finset.range p,(cost E (E∪{c}) (b j)+cost E (pre c (E∪{c})) (b j)))≤S := by
    rw [Finset.sum_add_distrib]
    unfold E
    rw [hTotal,actual_source_mult hd]
    change _≤S
    unfold S
    change _≤(d:ℝ)*Real.log (R/‖z‖)+C₂ at hCost1
    have hdR : 0≤(d:ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hLog hdR]
  have hEf : E.Finite := hAdded.fin
  have hEn : E.Nontrivial := hAdded.nontriv
  have hchart : ∀ x∈E,∃ f,CuspChart E x f := fun x hx=>hU.chart E hEf hEn x hx
  choose! pr hpr using hchart
  have hpr' : ∀ j,CuspChart E (b j) (pr (b j)) := fun j=>hpr _ (hAdded.cycle j)
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (Finset.range p) (fun i=>spacing E (b i))
    (Finset.nonempty_range_iff.2 hp.1.ne')
  have hi' := Finset.mem_range.1 hi
  let s := fun j=>spacing E (b (i+j))
  let w := b i
  have hw : ExactPeriodicPoint d c w p := exact_periodic_shift hp i
  have hPhase : ∀ j,orbitPoint d c w j=b (i+j) := fun j=>UnboundedNearNeutralPhaseShift.orbitPoint_shift_comm i j
  have hMin : ∀ j,s 0≤s j := by
    intro j
    unfold s
    rw [Nat.add_zero]
    have hh := hmin ((i+j)%p) (Finset.mem_range.2 (Nat.mod_lt _ hp.1))
    change spacing E (b i)≤spacing E (orbitPoint d c z ((i+j)%p)) at hh
    rw [←orbitPoint_mod_period hp.periodic (i+j)] at hh
    exact hh
  have hPos : ∀ j,0 < s j := fun j=>spacing_pos hEf hEn _
  have hLast : s p=s 0 := by
    have hh := hCyc.per i
    change b (i+p)=b i at hh
    unfold s
    rw [hh,Nat.add_zero]
  have hSpace : ∀ j<p,∀ k<p,j≠k → s j≤‖orbitPoint d c w j-orbitPoint d c w k‖ := by
    intro j hj k hk hne
    rw [hPhase,hPhase,norm_sub_rev]
    have hneq : b (i+k)≠b (i+j) := by
      intro h
      have he : (⟨k,hk⟩ : Fin p)=⟨j,hj⟩ := orbitPoint_fin_injective hw (by
        change orbitPoint d c w k=orbitPoint d c w j
        rw [hPhase,hPhase]
        exact h)
      exact hne (congrArg Fin.val he).symm
    exact spacing_le (hAdded.cycle (i+k)) hneq
  have hComp : ∀ j≤p,0<j→Compar E (b i) (b (i+j)) (pr (b (i+j))) ρ C (fun x : ℂ=>orbitPoint d c x j) := by
    intro j hj hj0
    exact (hTr c p b E {c} pr hCyc hb hAdded hpr' hBudget i j hj0 hj).1
  refine ⟨i,hi',s,⟨fun j _=>hPos j,fun j _=>hMin j,hLast,hSpace,?_,?_,?_⟩⟩
  · intro j hj
    by_cases h : j=0
    · subst j;exact injOn_id _
    · exact (hComp j hj (Nat.pos_of_ne_zero h)).inj
  · intro j hj
    by_cases h : j=0
    · subst j
      intro x hx
      change x∈ball (orbitPoint d c z i) (s 0/3)
      exact ball_subset_ball (by nlinarith [hPos 0]) hx
    · rw [hPhase]
      exact (hComp j hj (Nat.pos_of_ne_zero h)).maps'
  · intro j hj x hx
    by_cases h : j=0
    · subst j
      simp only [orbitPoint_zero]
      have hC0 : 0<C := by linarith
      exact ⟨mul_le_of_le_one_left (div_nonneg (norm_nonneg _) (hPos 0).le) (inv_le_one_of_one_le₀ hC),
        le_mul_of_one_le_left (div_nonneg (norm_nonneg _) (hPos 0).le) hC⟩
    · rw [hPhase]
      exact (hComp j hj (Nat.pos_of_ne_zero h)).bound x hx

end GeneralMultibrot.UnboundedActualCuspTransport
