/-
A measurable bounded first-exit Beltrami pullback, obtained as the
explicit eventual constant of finite orbit pullbacks. On trapped orbits
all finite coefficients are exactly zero. No convergence estimate or
nonmeasurable choice of exit orbit is assumed.
-/
module
public import GeneralMultibrot.RigidityMRMT

@[expose] public section
open Set Filter Topology Complex Function MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace GeneralMultibrot.FirstExitBeltrami
set_option maxHeartbeats 1000000

open Classical in
def finitePullback (Q:ℂ→ℂ) (A:Set ℂ) (rotation initial:ℂ→ℂ) : ℕ→ℂ→ℂ
  | 0 => fun _=>0
  | n+1 => fun z=>if z∈A then rotation z * finitePullback Q A rotation initial n (Q z) else initial z

theorem finitePullback_measurable {Q:ℂ→ℂ} {A:Set ℂ} {rotation initial:ℂ→ℂ}
    (hQ:Measurable Q) (hA:MeasurableSet A) (hr:Measurable rotation) (hi:Measurable initial) :
    ∀ n,Measurable (finitePullback Q A rotation initial n) := by
  intro n
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact Measurable.ite hA (hr.mul (ih.comp hQ)) hi

theorem finitePullback_bound {Q:ℂ→ℂ} {A:Set ℂ} {rotation initial:ℂ→ℂ}
    {k:ℝ} (hk:0≤k) (hr:∀ z,‖rotation z‖≤1) (hi:∀z,‖initial z‖≤k) :
    ∀ n z,‖finitePullback Q A rotation initial n z‖≤k := by
  intro n
  induction n with
  | zero => intro z; simpa [finitePullback] using hk
  | succ n ih =>
    intro z
    by_cases hz:z∈A
    · simp only [finitePullback,if_pos hz,norm_mul]
      exact (mul_le_mul_of_nonneg_left (ih (Q z)) (norm_nonneg _)).trans
        (by nlinarith [hr z])
    · simpa [finitePullback,hz] using hi z

theorem finitePullback_zero_on_staying {Q:ℂ→ℂ} {A:Set ℂ} {rotation initial:ℂ→ℂ} :
    ∀ n z,(∀i<n,Q^[i] z∈A)→finitePullback Q A rotation initial n z=0 := by
  intro n
  induction n with
  | zero => intro z hz; rfl
  | succ n ih =>
    intro z hz
    have hzA : z∈A := hz 0 (by omega)
    have htail : ∀i<n,Q^[i] (Q z)∈A := by
      intro i hi
      rw [←Function.iterate_succ_apply]
      exact hz (i+1) (by omega)
    simp only [finitePullback,if_pos hzA,ih _ htail,mul_zero]

/-- Every orbit which exits at a finite time has a finite stabilization
index for the explicit pullbacks. -/
theorem finitePullback_stabilizes_if_exit {Q:ℂ→ℂ} {A:Set ℂ} {rotation initial:ℂ→ℂ} :
    ∀n z,Q^[n] z∉A→∃u:ℂ,∀ᶠ m in atTop,finitePullback Q A rotation initial m z=u := by
  intro n
  induction n with
  | zero =>
    intro z hz
    refine ⟨initial z,eventually_atTop.mpr ⟨1,?_⟩⟩
    intro m hm
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
    exact if_neg hz
  | succ n ih =>
    intro z hz
    by_cases hzA:z∈A
    · have hn : Q^[n] (Q z)∉A := by rwa [←Function.iterate_succ_apply]
      obtain ⟨v,hv⟩ := ih (Q z) hn
      obtain ⟨N,hN⟩ := eventually_atTop.mp hv
      refine ⟨rotation z*v,eventually_atTop.mpr ⟨N+1,?_⟩⟩
      intro m hm
      obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
      simp only [finitePullback,if_pos hzA,hN p (by omega)]
    · refine ⟨initial z,eventually_atTop.mpr ⟨1,?_⟩⟩
      intro m hm
      obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
      exact if_neg hzA

/-- The first-exit function is measurable, uniformly bounded, zero on
never-exiting points, and obeys the *exact* recurrence at every point. -/
theorem exists_firstExit_coefficient {Q:ℂ→ℂ} {A:Set ℂ} {rotation initial:ℂ→ℂ}
    (hQ:Measurable Q) (hA:MeasurableSet A) (hr:Measurable rotation) (hi:Measurable initial)
    {k:ℝ} (hk:0≤k) (hrb:∀z,‖rotation z‖≤1) (hib:∀z,‖initial z‖≤k) :
    ∃ μ:ℂ→ℂ,Measurable μ ∧ (∀z,‖μ z‖≤k) ∧
      (∀z∉A,μ z=initial z) ∧ (∀z∈A,μ z=rotation z*μ (Q z)) ∧
      (∀z:ℂ,(∀n,Q^[n] z∈A)→μ z=0) := by
  classical
  have hex : ∀z:ℂ,∃u:ℂ,∀ᶠ n in atTop,finitePullback Q A rotation initial n z=u := by
    intro z
    by_cases hz:∀n,Q^[n] z∈A
    · exact ⟨0,Filter.Eventually.of_forall (fun n=>finitePullback_zero_on_staying n z (fun i _=>hz i))⟩
    · push_neg at hz
      obtain ⟨n,hn⟩ := hz
      exact finitePullback_stabilizes_if_exit n z hn
  choose μ hμ using hex
  have hlim : ∀z,Tendsto (fun n=>finitePullback Q A rotation initial n z) atTop (𝓝 (μ z)) :=
    fun z=>tendsto_const_nhds.congr' (Filter.EventuallyEq.symm (hμ z))
  have hμm := measurable_of_tendsto_metrizable (finitePullback_measurable hQ hA hr hi)
    (tendsto_pi_nhds.mpr hlim)
  have hμb : ∀z,‖μ z‖≤k := by
    intro z
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hμ z)
    rw [←hN N le_rfl]
    exact finitePullback_bound hk hrb hib N z
  have hμout : ∀z∉A,μ z=initial z := by
    intro z hz
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hμ z)
    have he := hN (N+1) (by omega)
    simp only [finitePullback,if_neg hz] at he
    exact he.symm
  have hμin : ∀z∈A,μ z=rotation z*μ (Q z) := by
    intro z hz
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hμ z)
    obtain ⟨M,hM⟩ := eventually_atTop.mp (hμ (Q z))
    have he := hN (max N M+1) (by omega)
    simp only [finitePullback,if_pos hz,hM (max N M) (le_max_right _ _)] at he
    exact he.symm
  have hμstay : ∀z:ℂ,(∀n,Q^[n] z∈A)→μ z=0 := by
    intro z hz
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hμ z)
    rw [←hN N le_rfl]
    exact finitePullback_zero_on_staying N z (fun i _=>hz i)
  exact ⟨μ,hμm,hμb,hμout,hμin,hμstay⟩

end GeneralMultibrot.FirstExitBeltrami
