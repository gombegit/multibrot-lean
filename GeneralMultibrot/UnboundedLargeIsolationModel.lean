/-
Private GeneralMultibrot research development.
Actual normalized return-model extraction at every phase of a
degree-d cycle in the large-isolation regime. The only geometric
hypothesis is the true postcritical (p−1)-iterate univalence disk
of Proposition 2.6. The phase scales, center, multiplier and
return are actual polynomial orbit quantities.
-/
module
public import GeneralMultibrot.UnboundedLargeIsolationReturn

@[expose] public section
noncomputable section
open Filter Topology Set Function Metric Complex
namespace GeneralMultibrot.UnboundedLargeIsolationModel
open UnboundedLargeIsolationReturn GeneralMultibrot.UnboundedChartDistortion
open GeneralMultibrot.Levin

def isoUnit (d : ℕ) (c z : ℂ) (i : ℕ) : ℝ := ‖isolationSlope d c z i‖

def isoPhase (d : ℕ) (c z : ℂ) (i : ℕ) : ℂ :=
  isolationSlope d c z i / (isoUnit d c z i : ℂ)

def isoChart (d : ℕ) (c z : ℂ) (i : ℕ) (v : ℂ) : ℂ :=
  (isolationBranch d c z i v-orbitPoint d c z (i+1))/(isoUnit d c z i : ℂ)

def isoReturn (d : ℕ) (c z : ℂ) (p i : ℕ) (w : ℂ) : ℂ :=
  (orbitPoint d c (orbitPoint d c z (i+1)+(isoUnit d c z i:ℂ)*w) p-
    orbitPoint d c z (i+1))/(isoUnit d c z i:ℂ)

def criticalPhase (z : ℂ) : ℂ := z/(‖z‖:ℂ)

def isoOmega (d : ℕ) (c z : ℂ) (p : ℕ) : ℂ :=
  cycleMultiplier d c z p/((d:ℂ)*(criticalPhase z)^(d-1))

def criticalReadout (d : ℕ) (c z : ℂ) (p : ℕ) (v : ℂ) : ℂ :=
  (isolationBranch d c z (p-1) v-z)/(‖z‖:ℂ)

def powerReturnModel (d : ℕ) (β ω θ w : ℂ) : ℂ :=
  θ*((β+ω*(w/θ))^d-β^d)

theorem criticalPhase_norm {z : ℂ} (hz : z≠0) : ‖criticalPhase z‖=1 := by
  unfold criticalPhase
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.2 hz)]

theorem isoPhase_norm {d i : ℕ} {c z : ℂ} (hD : isolationSlope d c z i≠0) :
    ‖isoPhase d c z i‖=1 := by
  unfold isoPhase isoUnit
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.2 hD)]

theorem isoOmega_norm {d p : ℕ} (_hd : 2≤d) {c z : ℂ} (hz : z≠0) :
    ‖isoOmega d c z p‖=‖cycleMultiplier d c z p‖/(d:ℝ) := by
  unfold isoOmega
  rw [norm_div,norm_mul,Complex.norm_natCast,norm_pow,criticalPhase_norm hz,one_pow,mul_one]

theorem isoOmega_eq_slope {d p : ℕ} (hd : 2≤d) (hp : 0<p) {c z : ℂ} (hz : z≠0) :
    isoOmega d c z p=isolationSlope d c z (p-1)/(‖z‖:ℂ) := by
  have hr : (‖z‖:ℂ)≠0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  have hβ := criticalPhase_norm hz
  have hβ0 : criticalPhase z≠0 := norm_ne_zero_iff.1 (by rw [hβ];norm_num)
  have hd0 : (d:ℂ)≠0 := Nat.cast_ne_zero.2 (by omega)
  have hm := cycleMultiplier_add d c z (p-1) 1
  rw [Nat.sub_add_cancel (show 1≤p by omega),cycleMultiplier_succ,cycleMultiplier_zero,orbitPoint_zero,mul_one] at hm
  rw [isolationSlope_eq]
  unfold isoOmega criticalPhase
  rw [hm,div_pow]
  push_cast
  have hpow : (‖z‖:ℂ)^d=(‖z‖:ℂ)^(d-1)*(‖z‖:ℂ) := by
    nth_rw 1 [show d=d-1+1 by omega]
    rw [pow_succ]
  rw [hpow]
  field_simp

theorem isoChart_eq_phase_times_normalized {d i : ℕ} {c z : ℂ} (hD : isolationSlope d c z i≠0)
    (v : ℂ) :
    isoChart d c z i v=isoPhase d c z i*normalizedIsolationBranch d c z i v := by
  have hs : (isoUnit d c z i:ℂ)≠0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hD)
  unfold isoChart isoPhase normalizedIsolationBranch
  field_simp

theorem criticalReadout_eq_omega_times_normalized {d p : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) (hz0 : z≠0)
    (hD : isolationSlope d c z (p-1)≠0) (v : ℂ) :
    criticalReadout d c z p v=isoOmega d c z p*normalizedIsolationBranch d c z (p-1) v := by
  have hr : (‖z‖:ℂ)≠0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz0)
  rw [isoOmega_eq_slope hd hz.1 hz0]
  unfold criticalReadout normalizedIsolationBranch
  rw [Nat.sub_add_cancel (show 1≤p by have hh := hz.1;omega),hz.periodic.2]
  field_simp

/-- Exact conjugacy of the genuine phase return by a postcritical
partial iterate. The degree-d inner power is not a model assumption. -/
theorem iso_return_formula {d p i : ℕ} (hp : 0<p) {c z v : ℂ} (hz0 : z≠0)
    (hD : isolationSlope d c z i≠0) :
    isoReturn d c z p i (isoChart d c z i v)=
      isoChart d c z i ((criticalPhase z+criticalReadout d c z p v)^d-(criticalPhase z)^d) := by
  have hs : (isoUnit d c z i:ℂ)≠0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hD)
  have hr : (‖z‖:ℂ)≠0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz0)
  have he : orbitPoint d c z (i+1)+(isoUnit d c z i:ℂ)*isoChart d c z i v=
      isolationBranch d c z i v := by unfold isoChart;field_simp;ring
  unfold isoReturn
  rw [he]
  congr 1
  congr 1
  have hiter : orbitPoint d c (isolationBranch d c z i v) p=
      orbitPoint d c (orbitPoint d c (isolationBranch d c z (p-1) v) 1) i := by
    unfold isolationBranch
    rw [← orbitPoint_add,← orbitPoint_add,← orbitPoint_add]
    congr 1;omega
  rw [hiter]
  have hPower : orbitPoint d c (isolationBranch d c z (p-1) v) 1 =
      orbitPoint d c z 1+((‖z‖^d:ℝ):ℂ)*((criticalPhase z+criticalReadout d c z p v)^d-(criticalPhase z)^d) := by
    have hOne (x : ℂ) : orbitPoint d c x 1=x^d+c := by simpa only [orbitPoint_zero] using orbitPoint_succ d c x 0
    rw [hOne,hOne]
    unfold criticalPhase criticalReadout
    push_cast
    have hh : z/(‖z‖:ℂ)+(isolationBranch d c z (p-1) v-z)/(‖z‖:ℂ)=
      isolationBranch d c z (p-1) v/(‖z‖:ℂ) := by ring
    rw [hh,div_pow,div_pow,mul_sub]
    field_simp;ring
  rw [hPower]
  rfl

/-- Elementary power comparison for fixed degree on any bounded
disk, used to transfer the genuine branch linearizations through
the degree-d power return. -/
theorem norm_pow_difference_bounded {x y : ℂ} {M : ℝ} (hM : 1≤M)
    (hx : ‖x‖≤M) (hy : ‖y‖≤M) (d : ℕ) :
    ‖x^d-y^d‖≤(d:ℝ)*M^d*‖x-y‖ := by
  induction d with
  | zero => simp
  | succ n ih =>
    have he : x^(n+1)-y^(n+1)=x*(x^n-y^n)+(x-y)*y^n := by rw [pow_succ,pow_succ];ring
    rw [he]
    calc
      _≤‖x*(x^n-y^n)‖+‖(x-y)*y^n‖ := norm_add_le _ _
      _≤M*((n:ℝ)*M^n*‖x-y‖)+‖x-y‖*M^n := by rw [norm_mul,norm_mul,norm_pow];gcongr
      _≤((n+1:ℕ):ℝ)*M^(n+1)*‖x-y‖ := by
        push_cast
        rw [pow_succ]
        have h := mul_nonneg (pow_nonneg (show 0≤M by linarith) n) (norm_nonneg (x-y))
        nlinarith [mul_le_mul_of_nonneg_right hM h]

/-- Actual large-isolation model approximation, all phases at once.
This is the general-degree version of the central dynamical
approximation in Proposition 5.2 (c), proved from the true
postcritical univalence rather than an assumed power-return limit. -/
theorem actual_isolation_return_model {d : ℕ} (hd : 2≤d) {S : ℝ} (hS : 0<S) :
    ∃ C T₀ : ℝ,0<C ∧ 0<T₀ ∧
      ∀ (p : ℕ) (c z : ℂ),ExactPeriodicPoint d c z p→z≠0→‖cycleMultiplier d c z p‖≤2→
      ∀ T : ℝ,T₀≤T→
      InjOn (fun w : ℂ=>orbitPoint d c w (p-1))
        (ball (orbitPoint d c z 1) (T*‖z‖^d))→
      ∀ i≤p-1,isolationSlope d c z i≠0 ∧
        ∀ w : ℂ,‖w‖≤S→
          ‖isoReturn d c z p i w-
            powerReturnModel d (criticalPhase z) (isoOmega d c z p) (isoPhase d c z i) w‖≤C/T := by
  let R := 4*(S+1)
  have hR : 0<R := by unfold R;positivity
  let M := R+2
  have hM : 1≤M := by unfold M;linarith
  let U := max R (M^d+1)
  have hU : 0<U := hR.trans_le (le_max_left _ _)
  obtain ⟨C₀,hC₀,hLinear⟩ := actual_isolation_branch_linearization hU
  let T₀ := max (8*U) C₀
  have hT₀ : 0<T₀ := (by positivity : 0<8*U).trans_le (le_max_left _ _)
  let C := (1+2*(d:ℝ)*M^d)*C₀
  have hC : 0<C := by unfold C;positivity
  refine ⟨C,T₀,hC,hT₀,?_⟩
  intro p c z hp hz hm T hT hInj i hi
  have hTp : 0<T := hT₀.trans_le hT
  have hT8 : 8*U≤T := (le_max_left _ _).trans hT
  have hCT : C₀≤T := (le_max_right _ _).trans hT
  let e := C₀/T
  have he : 0<e := div_pos hC₀ hTp
  have he1 : e≤1 := (div_le_one hTp).2 hCT
  obtain ⟨hD,hGi⟩ := hLinear d p c z hz T hT8 hInj i hi
  obtain ⟨hDp,hGp⟩ := hLinear d p c z hz T hT8 hInj (p-1) le_rfl
  refine ⟨hD,?_⟩
  let β := criticalPhase z
  let ω := isoOmega d c z p
  let θ := isoPhase d c z i
  have hβ : ‖β‖=1 := criticalPhase_norm hz
  have hω : ‖ω‖≤1 := by
    unfold ω
    rw [isoOmega_norm hd hz]
    exact (div_le_one (Nat.cast_pos.2 (by omega))).2 (hm.trans (by exact_mod_cast hd))
  have hθ : ‖θ‖=1 := isoPhase_norm hD
  have hθ0 : θ≠0 := norm_ne_zero_iff.1 (by rw [hθ];norm_num)
  let Q := isoChart d c z i
  have hs : (isoUnit d c z i:ℂ)≠0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hD)
  have hQ : AnalyticOnNhd ℂ Q (ball (0:ℂ) R) := fun v hv=>
    ((isolationBranch_analytic d c z i v).fun_sub analyticAt_const).fun_div analyticAt_const hs
  have hQinj : InjOn Q (ball (0:ℂ) R) := by
    have hJ := isolationBranch_inj hz hi hInj
    intro x hx y hy heq
    exact hJ (ball_subset_ball (by have hh := le_max_left R (M^d+1);linarith) hx)
      (ball_subset_ball (by have hh := le_max_left R (M^d+1);linarith) hy)
      (sub_left_injective ((div_left_inj₀ hs).1 heq))
  have hQ0 : Q 0=0 := by simp [Q,isoChart,isolationBranch_zero]
  have hQd : deriv Q 0=θ := by
    have hh := ((isolationBranch_analytic d c z i 0).differentiableAt.hasDerivAt.sub_const
      (orbitPoint d c z (i+1))).div_const (isoUnit d c z i:ℂ)
    exact hh.deriv
  intro w hw
  have hquarter := KoebeQuarter.quarter' hR hQ.differentiableOn hQinj
  have hwImage : w∈Q '' ball (0:ℂ) R := by
    apply hquarter
    rw [hQ0,hQd,hθ,mul_one]
    exact mem_ball_zero_iff.2 (hw.trans_lt (by unfold R;linarith))
  obtain ⟨v,hv,hQv⟩ := hwImage
  have hvR : ‖v‖≤R := (mem_ball_zero_iff.1 hv).le
  have hvU : ‖v‖≤U := hvR.trans (le_max_left _ _)
  have hvi := hGi v hvU
  have hvp := hGp v hvU
  have hEqv : Q v=θ*normalizedIsolationBranch d c z i v := isoChart_eq_phase_times_normalized hD v
  have hWv : w/θ=normalizedIsolationBranch d c z i v := by
    rw [← hQv,hEqv,mul_comm θ,mul_div_cancel_right₀ _ hθ0]
  have hBv : criticalReadout d c z p v=ω*normalizedIsolationBranch d c z (p-1) v :=
    criticalReadout_eq_omega_times_normalized hd hp hz hDp v
  have hBn : ‖criticalReadout d c z p v‖≤R+1 := by
    rw [hBv,norm_mul]
    have hh := norm_sub_norm_le (normalizedIsolationBranch d c z (p-1) v) v
    have hNorm : ‖normalizedIsolationBranch d c z (p-1) v‖≤R+1 := by linarith
    exact (mul_le_mul_of_nonneg_right hω (norm_nonneg _)).trans (by simpa only [one_mul] using hNorm)
  have hBclose : ‖criticalReadout d c z p v-ω*(w/θ)‖≤2*e := by
    rw [hBv,hWv,← mul_sub,norm_mul]
    have hh := norm_sub_le (normalizedIsolationBranch d c z (p-1) v-v) (normalizedIsolationBranch d c z i v-v)
    rw [show _-_ = normalizedIsolationBranch d c z (p-1) v-normalizedIsolationBranch d c z i v by ring] at hh
    refine (mul_le_mul_of_nonneg_right hω (norm_nonneg _)).trans ?_
    rw [one_mul]
    exact hh.trans (by linarith)
  let x := β+criticalReadout d c z p v
  let y := β+ω*(w/θ)
  have hx : ‖x‖≤M := by
    exact (norm_add_le _ _).trans (by rw [hβ];unfold M;linarith)
  have hy : ‖y‖≤M := by
    refine (norm_add_le _ _).trans ?_
    rw [hβ,norm_mul,norm_div,hθ,div_one]
    have hh : ‖ω‖*‖w‖≤S := (mul_le_of_le_one_left (norm_nonneg _) hω).trans hw
    unfold M R
    linarith
  have hxy : ‖x-y‖≤2*e := by
    unfold x y
    rw [add_sub_add_left_eq_sub]
    exact hBclose
  let v' := x^d-β^d
  have hv'U : ‖v'‖≤U := by
    unfold v'
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow,norm_pow,hβ,one_pow]
    exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx d) le_rfl).trans (le_max_right _ _)
  have hv' := hGi v' hv'U
  have hmodel : isoReturn d c z p i w=Q v' := by
    rw [← hQv]
    exact iso_return_formula hp.1 hz hD
  unfold powerReturnModel
  change ‖isoReturn d c z p i w-θ*(y^d-β^d)‖≤C/T
  rw [hmodel,show Q v'=θ*normalizedIsolationBranch d c z i v' from isoChart_eq_phase_times_normalized hD v',
    ← mul_sub,norm_mul,hθ,one_mul]
  have hh := norm_add_le (normalizedIsolationBranch d c z i v'-v') (v'-(y^d-β^d))
  rw [show normalizedIsolationBranch d c z i v'-v'+(v'-(y^d-β^d))=
    normalizedIsolationBranch d c z i v'-(y^d-β^d) by ring] at hh
  have hpower : ‖v'-(y^d-β^d)‖≤(d:ℝ)*M^d*(2*e) := by
    unfold v'
    rw [sub_sub_sub_cancel_right]
    exact (norm_pow_difference_bounded hM hx hy d).trans
      (mul_le_mul_of_nonneg_left hxy (by positivity))
  calc
    _≤_ := hh
    _≤e+(d:ℝ)*M^d*(2*e) := add_le_add hv' hpower
    _=C/T := by unfold C e;ring

end GeneralMultibrot.UnboundedLargeIsolationModel
