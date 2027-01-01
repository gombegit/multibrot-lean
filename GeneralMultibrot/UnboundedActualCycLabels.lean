/-
Private GeneralMultibrot research development.
Exact integer-periodic labels for a genuine global marked satellite
cycle; actual cycle dynamics and finite left-end ratios in the source
Prop. 15.3 conventions.
-/
module
public import GeneralMultibrot.UnboundedActualLogPhaseRatio
public import GeneralMultibrot.UnboundedUniformCriticalAvoidance
public import GeneralMultibrot.UnboundedNearRoot
public import GeneralMultibrot.UnboundedAllPhaseDirectedLimit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualCycLabels
open UnboundedMarkedMultiplierCover UnboundedActualLogPhaseRatio
set_option maxHeartbeats 1500000

def idx (n : ℕ) (i : ℤ) : ℕ := (i%(n:ℤ)).toNat
lemma idx_cast {n : ℕ} (hn : 0<n) (i : ℤ) : (idx n i:ℤ)=i%n :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hn.ne'))
lemma idx_lt {n : ℕ} (hn : 0<n) (i : ℤ) : idx n i<n := by
  have hh := idx_cast hn i
  have hlt := Int.emod_lt_of_pos i (show (0:ℤ)<n by exact_mod_cast hn)
  omega
lemma idx_add_nat {n : ℕ} (hn : 0<n) (i : ℤ) (a : ℕ) :
    idx n (i+a)=(idx n i+a)%n := by
  have hmod : Int.ModEq (n:ℤ) i (idx n i:ℤ) := by
    change i%n=(idx n i:ℤ)%n
    rw [idx_cast hn,Int.emod_emod]
  have h : Int.ModEq (n:ℤ) (i+a) ((idx n i:ℤ)+a) := hmod.add_right _
  change (i+a)%n=((idx n i:ℤ)+a)%n at h
  rw [←idx_cast hn (i+a)] at h
  exact_mod_cast h
lemma idx_period {n : ℕ} (hn : 0<n) (i : ℤ) : idx n (i+n)=idx n i := by
  rw [idx_add_nat hn,Nat.add_mod,Nat.mod_self,add_zero,Nat.mod_mod,Nat.mod_eq_of_lt (idx_lt hn i)]
lemma idx_ne {n : ℕ} (hn : 0<n) {i j : ℤ} (hne : ¬ (n:ℤ)∣j-i) :
    idx n j≠idx n i := by
  intro h
  have hh := congrArg (fun q : ℕ=>(q:ℤ)) h
  rw [idx_cast hn,idx_cast hn] at hh
  exact hne (Int.modEq_iff_dvd.1 (show i≡j [ZMOD n] from hh.symm))

def mark (d n : ℕ) (C Z : ℂ→ℂ) (i : ℤ) (s : ℂ) :=
  orbitPoint d (C s) (Z s) (idx n i)

lemma mark_add_nat {d n : ℕ} {C Z : ℂ→ℂ} {s : ℂ}
    (hZ : ExactPeriodicPoint d (C s) (Z s) n) (i : ℤ) (a : ℕ) :
    mark d n C Z (i+a) s=orbitPoint d (C s) (mark d n C Z i s) a := by
  have he : orbitPoint d (C s) (Z s) ((idx n i+a)%n)=orbitPoint d (C s) (Z s) (idx n i+a) := by
    change (criticalIter d (C s))^[((idx n i+a)%n)] (Z s)=(criticalIter d (C s))^[idx n i+a] (Z s)
    rw [←hZ.2,Function.iterate_mod_minimalPeriod_eq]
  unfold mark
  rw [idx_add_nat hZ.1,he,add_comm (idx n i) a,orbitPoint_add]

lemma mark_exact {d n : ℕ} {C Z : ℂ→ℂ} {s : ℂ}
    (hZ : ExactPeriodicPoint d (C s) (Z s) n) (i : ℤ) :
    ExactPeriodicPoint d (C s) (mark d n C Z i s) n := by
  refine ⟨hZ.1,?_⟩
  unfold mark
  change minimalPeriod (criticalIter d (C s)) ((criticalIter d (C s))^[idx n i] (Z s))=n
  rw [minimalPeriod_apply_iterate (mk_mem_periodicPts hZ.1 hZ.periodic.2),hZ.2]

lemma mark_ne {d n : ℕ} {C Z : ℂ→ℂ} {s : ℂ}
    (hZ : ExactPeriodicPoint d (C s) (Z s) n) {i j : ℤ} (hne : ¬(n:ℤ)∣j-i) :
    mark d n C Z j s≠mark d n C Z i s := by
  intro he
  have h1 : idx n j<minimalPeriod (criticalIter d (C s)) (Z s) := by rw [hZ.2];exact idx_lt hZ.1 j
  have h2 : idx n i<minimalPeriod (criticalIter d (C s)) (Z s) := by rw [hZ.2];exact idx_lt hZ.1 i
  exact idx_ne hZ.1 hne ((iterate_eq_iterate_iff_of_lt_minimalPeriod h1 h2).1 he)

lemma mark_analytic {d n : ℕ} {R : ℝ} {C Z : ℂ→ℂ}
    (hC : AnalyticOnNhd ℂ C (logHalfPlane R)) (hZ : AnalyticOnNhd ℂ Z (logHalfPlane R))
    (i : ℤ) : AnalyticOnNhd ℂ (mark d n C Z i) (logHalfPlane R) :=
  fun s hs=>AnalyticAt.comp_of_eq (g:=fun v : ℂ × ℂ =>orbitPoint d v.1 v.2 (idx n i))
    (analyticAt_orbitPoint_joint d (idx n i) (C s,Z s)) ((hC s hs).prod (hZ s hs)) rfl

/-- Exact finite phase ratio for the actual integer label convention. -/
theorem actual_log_phase_ratio_int {d p k h : ℕ} (hd : 2≤d) (hk : 2≤k)
    {c₀ z₀ : ℂ} (hz : ExactPeriodicPoint d c₀ z₀ p)
    (hξ : IsPrimitiveRoot (cycleMultiplier d c₀ z₀ p) k)
    {R : ℝ} (hR : 0<R) {C Z : ℂ→ℂ}
    (hC : AnalyticOnNhd ℂ C (logHalfPlane R)) (hZ : AnalyticOnNhd ℂ Z (logHalfPlane R))
    (hph : p∣h) (hkh : p*k∣k*h)
    (hData : ∀ s∈logHalfPlane R,ExactPeriodicPoint d (C s) (Z s) (p*k) ∧
      cycleMultiplier d (C s) (Z s) (p*k)=1+Complex.exp s ∧
      C (s+logTurn)=C s ∧ Z (s+logTurn)=orbitPoint d (C s) (Z s) h)
    (hCto : Tendsto C (comap Complex.re atBot) (𝓝 c₀))
    (hZto : Tendsto Z (comap Complex.re atBot) (𝓝 z₀))
    {i j : ℤ} (hij : ¬ ((p*k:ℕ):ℤ) ∣ j-i) :
    ∃ l : ℂ,Tendsto (fun s=>
      (mark d (p*k) C Z (i+h) s-mark d (p*k) C Z i s)/
      (mark d (p*k) C Z j s-mark d (p*k) C Z i s)) (comap re atBot) (𝓝 l) := by
  have hn : 0<p*k := Nat.mul_pos hz.1 (by omega)
  have hi := idx_lt hn i
  have hj := idx_lt hn j
  have hne := (idx_ne hn hij).symm
  obtain ⟨l,hl⟩ := actual_log_phase_ratio_nat hd hk hz hξ hR hC hZ hph hkh hData hCto hZto hi hj hne
  refine ⟨l,hl.congr' ?_⟩
  filter_upwards [tendsto_comap.eventually_lt_atBot (Real.log R)] with s hs
  have hh := (hData s hs).1
  rw [mark_add_nat hh i h]
  unfold mark
  rw [←orbitPoint_add,add_comm]

end GeneralMultibrot.UnboundedActualCycLabels
