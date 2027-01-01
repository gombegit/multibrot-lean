/-
Private GeneralMultibrot research development.
Actual phase transport for the large-isolation geometry of Jaswal
Proposition 2.6. The full return is taken FORWARD: the genuine
postcritical partial branches transport a small disk at any phase
through all phases, including its single degree-d critical step.
The geometric input is explicitly the actual isolation disk and
the proper prefix exclusion of Proposition 2.6, not an assumed
inverse-branch system.
-/
module
public import GeneralMultibrot.UnboundedLargeIsolationContradiction
public import GeneralMultibrot.UnboundedNearNeutralPhaseShift

@[expose] public section
noncomputable section
open Set Filter Function Topology Metric Complex
namespace GeneralMultibrot.UnboundedLargeIsolationTransport
open GeneralMultibrot.Levin UnboundedLargeIsolationReturn UnboundedLargeIsolationModel
open UnboundedLargeIsolationResidues UnboundedChartDistortion
open GeneralMultibrot.ActualShortestPortraitSector

/-- Actual proper postcritical prefix geometry in the scaled
coordinate of the cusp-transport proposition. The first field is
the actual postcritical univalence, the second is the orbit spacing
part of that proposition, and the third is its origin avoidance. -/
structure LargeIsolationGeometry (d p : ℕ) (c z : ℂ) (T : ℝ) : Prop where
  injective : InjOn (fun w : ℂ=>orbitPoint d c w (p-1))
    (ball (orbitPoint d c z 1) (T*‖z‖^d))
  spacing : ∀ i<p-1,∀ j≤p-1,i≠j→∀ v∈ball (0:ℂ) T,
    ‖isolationBranch d c z i v-orbitPoint d c z (i+1)‖≤
      ‖orbitPoint d c z (i+1)-orbitPoint d c z (j+1)‖/3
  clear : ∀ i<p-1,∀ v∈ball (0:ℂ) T,T*‖z‖≤‖isolationBranch d c z i v‖

theorem isoUnit_last_eq {d p : ℕ} (hd : 2≤d) (hp : 0<p) {c z : ℂ} (hz : z≠0) :
    isoUnit d c z (p-1)=‖z‖*(‖cycleMultiplier d c z p‖/(d:ℝ)) := by
  have hh:=congrArg norm (isoOmega_eq_slope hd hp hz (c:=c))
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),isoOmega_norm hd hz] at hh
  change _=isoUnit d c z (p-1)/‖z‖ at hh
  have he := (div_eq_iff (norm_ne_zero_iff.2 hz)).1 hh.symm
  exact he.trans (mul_comm _ _)

theorem isoChart_analytic {d i : ℕ} {c z : ℂ} (hD : isolationSlope d c z i≠0) (v : ℂ) :
    AnalyticAt ℂ (isoChart d c z i) v :=
  ((isolationBranch_analytic d c z i v).fun_sub analyticAt_const).fun_div analyticAt_const
    (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hD))

theorem isoChart_inj {d i p : ℕ} {c z : ℂ} (hz : z≠0) {T : ℝ} (hi : i≤p-1)
    (hG : LargeIsolationGeometry d p c z T) (hD : isolationSlope d c z i≠0) :
    InjOn (isoChart d c z i) (ball (0:ℂ) T) := by
  intro x hx y hy he
  apply isolationBranch_inj hz hi hG.injective hx hy
  exact sub_left_injective ((div_left_inj₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hD))).1 he)

theorem isoChart_zero {d i : ℕ} {c z : ℂ} :
    isoChart d c z i 0=0 := by simp [isoChart,isolationBranch_zero]

theorem isoChart_deriv {d i : ℕ} {c z : ℂ} :
    deriv (isoChart d c z i) 0=isoPhase d c z i := by
  exact (((isolationBranch_analytic d c z i 0).differentiableAt.hasDerivAt.sub_const
    (orbitPoint d c z (i+1))).div_const _).deriv

/-- The true phase disk of radius s_i is covered by the actual
postcritical partial branch (Koebe, no artificial patch). -/
theorem phase_unit_ball_covered {d p i : ℕ} {c z : ℂ} {T : ℝ} (hT : 4≤T)
    (hz : z≠0) (hi : i≤p-1) (hG : LargeIsolationGeometry d p c z T) :
    0 < isoUnit d c z i ∧
      ball (orbitPoint d c z (i+1)) (isoUnit d c z i)⊆
        isolationBranch d c z i '' ball (0:ℂ) T := by
  have hTp : 0<T := by linarith
  have ha : DifferentiableOn ℂ (isolationBranch d c z i) (ball (0:ℂ) T) :=
    fun v hv=>(isolationBranch_analytic d c z i v).differentiableAt.differentiableWithinAt
  have hj := isolationBranch_inj hz hi hG.injective
  have hD : isolationSlope d c z i≠0 := ProperExterior.deriv_ne_zero_of_injOn
    isOpen_ball ha hj (mem_ball_self hTp)
  have hs : 0 < isoUnit d c z i := norm_pos_iff.2 hD
  have hh := KoebeQuarter.quarter' hTp ha hj
  rw [isolationBranch_zero] at hh
  refine ⟨hs,?_⟩
  apply Subset.trans _ hh
  apply ball_subset_ball
  change isoUnit d c z i≤T*isoUnit d c z i/4
  nlinarith

/-- Actual unit disks at distinct phases of an isolated cycle are
disjoint. At proper postcritical phases this follows from the
true prefix spacing, and at its critical phase from the actual
origin exclusion and exact last-phase slope. -/
theorem actual_phase_units_disjoint {d p : ℕ} (hd : 2≤d) {c z : ℂ}
    (hp : ExactPeriodicPoint d c z p) (hz : z≠0) (hm : ‖cycleMultiplier d c z p‖≤2)
    {T : ℝ} (hT : 4≤T) (hG : LargeIsolationGeometry d p c z T) :
    ∀ i≤p-1,∀ j≤p-1,i≠j→Disjoint
      (ball (orbitPoint d c z (i+1)) (isoUnit d c z i))
      (ball (orbitPoint d c z (j+1)) (isoUnit d c z j)) := by
  have hp0 := hp.1
  have hcut (i : ℕ) (hi : i≤p-1) := phase_unit_ball_covered hT hz hi hG
  have hmark : ∀ i≤p-1,∀ j≤p-1,i≠j → orbitPoint d c z (i+1)≠orbitPoint d c z (j+1) := by
    intro i hi j hj hne he
    have hsep := orbitPoint_fin_injective hp
    have h1 : i+1<p+1 := by omega
    have h2 : j+1<p+1 := by omega
    have hmod : (i+1)%p=(j+1)%p := by
      let u : Fin p := ⟨(i+1)%p,Nat.mod_lt _ hp0⟩
      let v : Fin p := ⟨(j+1)%p,Nat.mod_lt _ hp0⟩
      have he' : u=v := hsep (by
        change orbitPoint d c z ((i+1)%p)=orbitPoint d c z ((j+1)%p)
        rw [←orbitPoint_mod_period hp.periodic (i+1),←orbitPoint_mod_period hp.periodic (j+1)]
        exact he)
      exact congrArg Fin.val he'
    by_cases hip : i+1=p
    · rw [hip,Nat.mod_self] at hmod
      by_cases hjp : j+1=p
      · omega
      · rw [Nat.mod_eq_of_lt (by omega : j+1<p)] at hmod;omega
    · rw [Nat.mod_eq_of_lt (by omega : i+1<p)] at hmod
      by_cases hjp : j+1=p
      · rw [hjp,Nat.mod_self] at hmod;omega
      · rw [Nat.mod_eq_of_lt (by omega : j+1<p)] at hmod;omega
  have hlast : ∀ i<p-1,Disjoint
      (ball (orbitPoint d c z (i+1)) (isoUnit d c z i))
      (ball (orbitPoint d c z (p-1+1)) (isoUnit d c z (p-1))) := by
    intro i hi
    rw [Set.disjoint_left]
    intro w hwi hwp
    obtain ⟨v,hv,rfl⟩ := (hcut i hi.le).2 hwi
    have hclear := hG.clear i hi v hv
    rw [Nat.sub_add_cancel (by omega : 1≤p),hp.periodic.2] at hwp
    have hwp' := mem_ball_iff_norm.1 hwp
    have hunit : isoUnit d c z (p-1)≤‖z‖ := by
      rw [isoUnit_last_eq hd hp0 hz]
      have hdR : 0<(d:ℝ) := Nat.cast_pos.2 (by omega)
      exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one hdR).2 (hm.trans (by exact_mod_cast hd)))
    have hsum := norm_add_le (isolationBranch d c z i v-z) z
    rw [sub_add_cancel] at hsum
    have hzpos := norm_pos_iff.2 hz
    nlinarith
  intro i hi j hj hij
  rcases hi.eq_or_lt with h|h
  · subst i
    exact (hlast j (by omega)).symm
  · rcases hj.eq_or_lt with h'|h'
    · subst j
      exact hlast i h
    · rw [Set.disjoint_left]
      intro w hwi hwj
      obtain ⟨v,hv,he⟩ := (hcut i hi).2 hwi
      obtain ⟨v',hv',he'⟩ := (hcut j hj).2 hwj
      have h1 := hG.spacing i h j hj hij v hv
      have h2 := hG.spacing j h' i hi hij.symm v' hv'
      rw [he] at h1
      rw [he',norm_sub_rev w (orbitPoint d c z (j+1)),
        norm_sub_rev (orbitPoint d c z (j+1)) (orbitPoint d c z (i+1))] at h2
      rw [norm_sub_rev (orbitPoint d c z (j+1)) w] at h2
      have h3 := norm_sub_le (w-orbitPoint d c z (j+1)) (w-orbitPoint d c z (i+1))
      rw [show w-orbitPoint d c z (j+1)-(w-orbitPoint d c z (i+1))=
        orbitPoint d c z (i+1)-orbitPoint d c z (j+1) by ring] at h3
      have hpos := norm_pos_iff.2 (sub_ne_zero.2 (hmark i hi j hj hij))
      linarith

/-- The exact postcritical coordinate after crossing the sole
critical step of one phase circuit. -/
def crossedInput (d p : ℕ) (c z v : ℂ) : ℂ :=
  (criticalPhase z+criticalReadout d c z p v)^d-(criticalPhase z)^d

theorem crossing_eq {d p : ℕ} {c z v : ℂ} (hz : z≠0) :
    orbitPoint d c (isolationBranch d c z (p-1) v) 1 =
      orbitPoint d c z 1+((‖z‖^d:ℝ):ℂ)*crossedInput d p c z v := by
  have hr : (‖z‖:ℂ)≠0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  simp only [orbitPoint_succ,orbitPoint_zero]
  unfold crossedInput criticalPhase criticalReadout
  push_cast
  have hh : z/(‖z‖:ℂ)+(isolationBranch d c z (p-1) v-z)/(‖z‖:ℂ)=
    isolationBranch d c z (p-1) v/(‖z‖:ℂ) := by ring
  rw [hh,div_pow,div_pow,mul_sub]
  field_simp
  ring

theorem phase_forward_before {d i j : ℕ} {c z v : ℂ} :
    orbitPoint d c (isolationBranch d c z i v) j=isolationBranch d c z (i+j) v := by
  unfold isolationBranch
  rw [←orbitPoint_add,Nat.add_comm j i]

theorem phase_forward_after {d p i j : ℕ} {c z v : ℂ} (hz : z≠0)
    (hp : 0<p) (hij : p ≤ i+j) :
    orbitPoint d c (isolationBranch d c z i v) j =
      isolationBranch d c z (i+j-p) (crossedInput d p c z v) := by
  rw [phase_forward_before]
  unfold isolationBranch at ⊢
  rw [←crossing_eq hz]
  unfold isolationBranch
  rw [←orbitPoint_add,←orbitPoint_add]
  congr 1
  omega

/-- A true normalized phase disk is mapped throughout one circuit
into its actual phase-unit disks. This is a forward transport
argument, not an assertion that a limit model already has a
consistent inverse. -/
theorem actual_large_isolation_forward_transport {d : ℕ} (hd : 2≤d) :
    ∃ δ T₀ : ℝ,0<δ ∧ 0<T₀ ∧
      ∀ (p : ℕ) (c z : ℂ) (hp : ExactPeriodicPoint d c z p),z≠0→
      ‖cycleMultiplier d c z p‖≤2→∀ T : ℝ,T₀≤T→LargeIsolationGeometry d p c z T→
      ∀ i≤p-1,∀ x∈ball (0:ℂ) δ,∀ j≤p,
        orbitPoint d c (orbitPoint d c z (i+1)+(isoUnit d c z i:ℂ)*x) j ∈
          ball (orbitPoint d c z ((i+j)%p+1)) (isoUnit d c z ((i+j)%p)) := by
  let ε : ℝ := 1/(100*(d:ℝ)*2^d)
  have hε : 0<ε := by unfold ε;positivity
  have hε1 : ε≤1/100 := by
    unfold ε
    apply one_div_le_one_div_of_le (by norm_num)
    have hdn : 1≤(d:ℝ) := by exact_mod_cast (by omega : 1≤d)
    have hpow : 1≤(2:ℝ)^d := one_le_pow₀ (by norm_num)
    nlinarith
  obtain ⟨C,hC,hLin⟩ := actual_isolation_branch_linearization (show 0<(1:ℝ) from one_pos)
  let T₀ := max 8 (C/ε)
  have hT₀ : 0<T₀ := (by norm_num : 0<(8:ℝ)).trans_le (le_max_left _ _)
  refine ⟨ε/8,T₀,by positivity,hT₀,?_⟩
  intro p c z hp hz hm T hT hG i hi x hx j hj
  have hp0 := hp.1
  have hT8 : 8≤T := (le_max_left _ _).trans hT
  have hTp : 0<T := hT₀.trans_le hT
  have hCT : C/T≤ε := by
    have hh := (div_le_iff₀ hε).1 ((le_max_right _ _).trans hT)
    exact (div_le_iff₀ hTp).2 (by linarith)
  have hLin' : ∀ k≤p-1,isolationSlope d c z k≠0 ∧
      ∀ v : ℂ,‖v‖≤1→‖normalizedIsolationBranch d c z k v-v‖≤ε := by
    intro k hk
    obtain ⟨hD,hN⟩ := hLin d p c z hz T (by simpa using hT8) hG.injective k hk
    exact ⟨hD,fun v hv=>(hN v hv).trans hCT⟩
  have hD := (hLin' i hi).1
  have hDp := (hLin' (p-1) le_rfl).1
  have hQa : DifferentiableOn ℂ (isoChart d c z i) (ball (0:ℂ) ε) :=
    fun v hv=>(isoChart_analytic hD v).differentiableAt.differentiableWithinAt
  have hQi : InjOn (isoChart d c z i) (ball (0:ℂ) ε) :=
    (isoChart_inj hz hi hG hD).mono (ball_subset_ball (by linarith))
  have hquarter := KoebeQuarter.quarter' hε hQa hQi
  have hximage : x∈isoChart d c z i '' ball (0:ℂ) ε := by
    apply hquarter
    rw [isoChart_zero,isoChart_deriv,isoPhase_norm hD,mul_one]
    exact mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hx).trans (by linarith))
  obtain ⟨v,hv,hvx⟩ := hximage
  have hvε := (mem_ball_zero_iff.1 hv).le
  have hv1 : ‖v‖≤1 := by linarith
  have hN : ‖normalizedIsolationBranch d c z (p-1) v‖≤2*ε := by
    have hh := norm_sub_norm_le (normalizedIsolationBranch d c z (p-1) v) v
    linarith [(hLin' (p-1) le_rfl).2 v hv1]
  have hω : ‖isoOmega d c z p‖≤1 := by
    rw [isoOmega_norm hd hz]
    exact (div_le_one (Nat.cast_pos.2 (by omega))).2 (hm.trans (by exact_mod_cast hd))
  have hRead : ‖criticalReadout d c z p v‖≤2*ε := by
    rw [criticalReadout_eq_omega_times_normalized hd hp hz hDp,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hω).trans hN
  have hCross : ‖crossedInput d p c z v‖≤1/4 := by
    have hβ := criticalPhase_norm hz
    have hA : ‖criticalPhase z+criticalReadout d c z p v‖≤2 :=
      (norm_add_le _ _).trans (by linarith)
    have hh := norm_pow_difference_bounded (by norm_num : (1:ℝ)≤2) hA (by rw [hβ];norm_num) d
    rw [add_sub_cancel_left] at hh
    unfold crossedInput
    refine hh.trans ?_
    calc
      _≤(d:ℝ)*2^d*(2*ε) := by gcongr
      _=1/50 := by unfold ε;field_simp;ring
      _≤_ := by norm_num
  have hPhys : orbitPoint d c z (i+1)+(isoUnit d c z i:ℂ)*x=isolationBranch d c z i v := by
    rw [←hvx,isoChart]
    have hs : (isoUnit d c z i:ℂ)≠0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hD)
    field_simp
    ring
  rw [hPhys]
  have hToBall (k : ℕ) (hk : k≤p-1) (u : ℂ) (hu : ‖u‖≤1/4) :
      isolationBranch d c z k u∈ball (orbitPoint d c z (k+1)) (isoUnit d c z k) := by
    have hDk := (hLin' k hk).1
    have hNk := (hLin' k hk).2 u (by linarith)
    have hNorm : ‖normalizedIsolationBranch d c z k u‖<1 := by
      have hh := norm_sub_norm_le (normalizedIsolationBranch d c z k u) u
      linarith
    apply mem_ball_iff_norm.2
    have hs : 0 < isoUnit d c z k := norm_pos_iff.2 hDk
    unfold normalizedIsolationBranch at hNorm
    rw [norm_div] at hNorm
    change ‖isolationBranch d c z k u-orbitPoint d c z (k+1)‖/isoUnit d c z k<1 at hNorm
    rw [div_lt_one hs] at hNorm
    exact hNorm
  by_cases h : i+j<p
  · rw [phase_forward_before,Nat.mod_eq_of_lt h]
    exact hToBall _ (by omega) _ (by linarith)
  · rw [phase_forward_after hz hp0 (by omega)]
    have he : (i+j)%p=i+j-p := by
      rw [Nat.mod_eq_sub_mod (by omega : p ≤ i+j),Nat.mod_eq_of_lt (by omega : i+j-p<p)]
    rw [he]
    exact hToBall _ (by omega) _ hCross

end GeneralMultibrot.UnboundedLargeIsolationTransport
