/-
Private GeneralMultibrot research development.
Actual large-isolation return extraction: from the genuine
postcritical (p−1)-iterate univalence disk of Jaswal Prop. 2.6,
derive uniform linearized transport and exact degree-d power
return identities. This proves the first dynamical part of the
large-isolation case, while the cusp transport itself remains
an explicit geometric input.
-/
module
public import GeneralMultibrot.UnboundedChartDistortion
public import GeneralMultibrot.UnboundedNearNeutralAlgebra

@[expose] public section
noncomputable section
open Filter Topology Set Function Metric Complex
namespace GeneralMultibrot.UnboundedLargeIsolationReturn
open UnboundedChartDistortion

/-- A normalized univalent map on a growing disk is uniformly
close to the identity on every fixed compact disk, with explicit
O(1/T) error. This is the analytic transport estimate used in
Jaswal Proposition 5.2; no normal family theorem is postulated. -/
theorem large_schlicht_disk_linearization {S : ℝ} (hS : 0<S) :
    ∃ C : ℝ,0<C ∧ ∀ (T : ℝ),8*S≤T→∀ f : ℂ→ℂ,
      AnalyticOnNhd ℂ f (ball (0:ℂ) T)→InjOn f (ball 0 T)→f 0=0→deriv f 0=1→
      ∀ z : ℂ,‖z‖≤S→‖f z-z‖≤C/T := by
  let E := Real.exp (((1+(1/2:ℝ))/(1-(1/2:ℝ)))*(1-Real.log (1/4:ℝ)))
  have hE : 0<E := Real.exp_pos _
  let B := 128*E
  have hB : 0<B := by unfold B;positivity
  let C := B*S^2
  have hC : 0<C := by unfold C;positivity
  refine ⟨C,hC,?_⟩
  intro T hT f hf hinj hf0 hfd z hz
  have hTp : 0<T := by linarith
  have hTc : (T:ℂ)≠0 := Complex.ofReal_ne_zero.2 hTp.ne'
  let g := fun w : ℂ=>f ((T:ℂ)*w)/(T:ℂ)
  have hMap : MapsTo (fun w : ℂ=>(T:ℂ)*w) (ball 0 1) (ball 0 T) := by
    intro w hw
    apply mem_ball_zero_iff.2
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hTp]
    exact mul_lt_of_lt_one_right hTp (mem_ball_zero_iff.1 hw)
  have hg : AnalyticOnNhd ℂ g (ball (0:ℂ) 1) := fun w hw=>
    ((hf _ (hMap hw)).comp_of_eq (analyticAt_const.fun_mul analyticAt_id) rfl).fun_div analyticAt_const hTc
  have hgInj : InjOn g (ball (0:ℂ) 1) := by
    intro x hx y hy he
    have hh : f ((T:ℂ)*x)=f ((T:ℂ)*y) := (div_left_inj₀ hTc).1 he
    exact mul_left_cancel₀ hTc (hinj (hMap hx) (hMap hy) hh)
  have hg0 : g 0=0 := by simp [g,hf0]
  have hgd : deriv g 0=1 := by
    have hh := ((hf 0 (mem_ball_self hTp)).differentiableAt.hasDerivAt.comp_of_eq 0
      ((hasDerivAt_id 0).const_mul (T:ℂ)) (by simp)).div_const (T:ℂ)
    have hcomp : HasDerivAt g 1 0 := by simpa [g,hfd,hTc] using hh
    exact hcomp.deriv
  have hVal : ∀ w∈ball (0:ℂ) (1/2),‖g w-0‖≤E*1 := by
    intro w hw
    have hh := schlicht_difference_upper hg hgInj (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
      (mem_ball_zero_iff.1 hw).le
    rw [hg0,hgd,norm_one,one_mul] at hh
    simpa [E] using hh
  have hga : AnalyticOnNhd ℂ g (ball (0:ℂ) (1/2)) := hg.mono (ball_subset_ball (by norm_num))
  have hDer : ∀ w∈ball (0:ℂ) (1/4),‖deriv g w-0‖≤8*E*1 := by
    intro w hw
    have hh := analytic_derivative_bound_on_subdisk (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)≤1) hE.le
      hga hVal (w:=w) (by rw [sub_zero];have ht := mem_ball_zero_iff.1 hw;linarith)
    rw [sub_zero]
    exact hh.trans_eq (by ring)
  have hgDa := (hg.deriv_of_isOpen isOpen_ball).mono (ball_subset_ball (show (1/4:ℝ)≤1 by norm_num))
  have hSecond : ∀ w∈closedBall (0:ℂ) (1/8),‖deriv (deriv g) w‖≤B := by
    intro w hw
    have hh := analytic_derivative_bound_on_subdisk (by norm_num : (0:ℝ)<1/4) (by norm_num : (0:ℝ)≤1)
      (by positivity : 0≤8*E) hgDa hDer (w:=w)
      (by rw [sub_zero];have ht := mem_closedBall_zero_iff.1 hw;linarith)
    calc
      _≤4*(8*E)/(1/4)*1 := hh
      _=B := by unfold B;ring
  have hDdiff : ∀ w∈closedBall (0:ℂ) (1/8),DifferentiableAt ℂ (deriv g) w :=
    fun w hw=>((hg.deriv_of_isOpen isOpen_ball) w (closedBall_subset_ball (by norm_num) hw)).differentiableAt
  have hDclose : ∀ w∈closedBall (0:ℂ) (1/8),‖deriv g w-1‖≤B*‖w‖ := by
    intro w hw
    have hh := (convex_closedBall (0:ℂ) (1/8)).norm_image_sub_le_of_norm_deriv_le hDdiff hSecond
      (mem_closedBall_self (by norm_num)) hw
    simpa only [hgd,sub_zero] using hh
  let k := fun w : ℂ=>g w-w
  have hK0 : k 0=0 := by simp [k,hg0]
  have hQuad : ∀ w : ℂ,‖w‖≤1/8→‖g w-w‖≤B*‖w‖^2 := by
    intro w hw
    have hKd : ∀ v∈closedBall (0:ℂ) ‖w‖,HasDerivAt k (deriv g v-1) v :=
      fun v hv=>(hg v (closedBall_subset_ball (by linarith) hv)).differentiableAt.hasDerivAt.sub (hasDerivAt_id v)
    have hKdiff : ∀ v∈closedBall (0:ℂ) ‖w‖,DifferentiableAt ℂ k v := fun v hv=>(hKd v hv).differentiableAt
    have hKbound : ∀ v∈closedBall (0:ℂ) ‖w‖,‖deriv k v‖≤B*‖w‖ := by
      intro v hv
      rw [(hKd v hv).deriv]
      exact (hDclose v (closedBall_subset_closedBall hw hv)).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hv) hB.le)
    have hh := (convex_closedBall (0:ℂ) ‖w‖).norm_image_sub_le_of_norm_deriv_le hKdiff hKbound
      (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.2 le_rfl)
    calc
      _=‖k w-k 0‖ := by rw [hK0,sub_zero]
      _≤B*‖w‖*‖w‖ := by simpa only [sub_zero] using hh
      _=B*‖w‖^2 := by ring
  let w := z/(T:ℂ)
  have hw : ‖w‖≤1/8 := by
    unfold w
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hTp]
    exact (div_le_iff₀ hTp).2 (by linarith)
  have hwEq : (T:ℂ)*w=z := by unfold w;field_simp
  have hnorm : ‖g w-w‖=‖f z-z‖/T := by
    unfold g
    rw [hwEq]
    change ‖f z/(T:ℂ)-z/(T:ℂ)‖=_
    rw [← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hTp]
  have hh := hQuad w hw
  rw [hnorm] at hh
  have hwl : ‖w‖≤S/T := by unfold w;rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hTp];gcongr
  have h := hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hwl 2) hB.le)
  unfold C
  apply (le_div_iff₀ hTp).2
  have h' := (div_le_iff₀ hTp).1 h
  calc
    _≤B*(S/T)^2*T*T := mul_le_mul_of_nonneg_right h' hTp.le
    _=B*S^2 := by field_simp

/-- Genuine branch starting at the critical value phase of a
nonzero cycle. The scale is r^d, not the quadratic r². -/
def isolationBranch (d : ℕ) (c z : ℂ) (i : ℕ) (v : ℂ) : ℂ :=
  orbitPoint d c (orbitPoint d c z 1+((‖z‖^d:ℝ):ℂ)*v) i

def isolationSlope (d : ℕ) (c z : ℂ) (i : ℕ) : ℂ :=
  deriv (isolationBranch d c z i) 0

def normalizedIsolationBranch (d : ℕ) (c z : ℂ) (i : ℕ) (v : ℂ) : ℂ :=
  (isolationBranch d c z i v-orbitPoint d c z (i+1))/isolationSlope d c z i

theorem isolationBranch_analytic (d : ℕ) (c z : ℂ) (i : ℕ) (v : ℂ) :
    AnalyticAt ℂ (isolationBranch d c z i) v := by
  unfold isolationBranch
  exact (analyticAt_orbitPoint_joint d i (c,orbitPoint d c z 1+((‖z‖^d:ℝ):ℂ)*v)).comp_of_eq
    (analyticAt_const.prod (analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_id))) rfl

theorem isolationBranch_zero (d : ℕ) (c z : ℂ) (i : ℕ) :
    isolationBranch d c z i 0=orbitPoint d c z (i+1) := by
  simp only [isolationBranch,mul_zero,add_zero]
  rw [orbitPoint_add]

theorem isolationSlope_eq (d : ℕ) (c z : ℂ) (i : ℕ) :
    isolationSlope d c z i=cycleMultiplier d c (orbitPoint d c z 1) i*((‖z‖^d:ℝ):ℂ) := by
  unfold isolationSlope isolationBranch
  have hh := (hasDerivAt_orbitPoint d c (orbitPoint d c z 1) i).comp_of_eq 0
    (((hasDerivAt_id 0).const_mul ((‖z‖^d:ℝ):ℂ)).const_add (orbitPoint d c z 1)) (by simp)
  simpa only [id_eq,mul_one,Function.comp_def] using hh.deriv

/-- Genuine partial branches inherit injectivity from the actual
postcritical p−1 return disk. -/
theorem isolationBranch_inj {d p i : ℕ} {c z : ℂ} (hz : z≠0) {T : ℝ} (hi : i≤p-1)
    (hInj : InjOn (fun w : ℂ=>orbitPoint d c w (p-1))
      (ball (orbitPoint d c z 1) (T*‖z‖^d))) :
    InjOn (isolationBranch d c z i) (ball (0:ℂ) T) := by
  have hr : 0<‖z‖^d := pow_pos (norm_pos_iff.2 hz) _
  have hrc : ((‖z‖^d:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hMaps : MapsTo (fun w : ℂ=>orbitPoint d c z 1+((‖z‖^d:ℝ):ℂ)*w)
      (ball 0 T) (ball (orbitPoint d c z 1) (T*‖z‖^d)) := by
    intro w hw
    apply mem_ball_iff_norm.2
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,mul_comm T]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hw) hr
  intro x hx y hy hxy
  have hEq := congrArg (fun w : ℂ=>orbitPoint d c w (p-1-i)) hxy
  unfold isolationBranch at hEq
  rw [← orbitPoint_add,← orbitPoint_add,Nat.sub_add_cancel hi] at hEq
  exact mul_left_cancel₀ hrc (add_left_cancel (hInj (hMaps hx) (hMaps hy) hEq))

/-- All true partial branches are uniformly linear in their own
derivative units if the isolation disk grows, simultaneously for
*every* i≤p−1 and every actual period. -/
theorem actual_isolation_branch_linearization {S : ℝ} (hS : 0<S) :
    ∃ C : ℝ,0<C ∧ ∀ (d p : ℕ) (c z : ℂ),z≠0→∀ T : ℝ,8*S≤T→
      InjOn (fun w : ℂ=>orbitPoint d c w (p-1))
        (ball (orbitPoint d c z 1) (T*‖z‖^d)) →
      ∀ i≤p-1,isolationSlope d c z i≠0 ∧
        ∀ v : ℂ,‖v‖≤S→‖normalizedIsolationBranch d c z i v-v‖≤C/T := by
  obtain ⟨C,hC,hLinear⟩ := large_schlicht_disk_linearization hS
  refine ⟨C,hC,?_⟩
  intro d p c z hz T hT hInj i hi
  have hTp : 0<T := by linarith
  have hj := isolationBranch_inj hz hi hInj
  have ha : AnalyticOnNhd ℂ (isolationBranch d c z i) (ball (0:ℂ) T) :=
    fun v _=>isolationBranch_analytic d c z i v
  have hD : isolationSlope d c z i≠0 :=
    ProperExterior.deriv_ne_zero_of_injOn isOpen_ball ha.differentiableOn hj (mem_ball_self hTp)
  let g := normalizedIsolationBranch d c z i
  have hg : AnalyticOnNhd ℂ g (ball (0:ℂ) T) := fun v hv=>
    ((ha v hv).fun_sub analyticAt_const).fun_div analyticAt_const hD
  have hgInj : InjOn g (ball (0:ℂ) T) := by
    intro x hx y hy hh
    apply hj hx hy
    exact sub_left_injective ((div_left_inj₀ hD).1 hh)
  have hg0 : g 0=0 := by simp [g,normalizedIsolationBranch,isolationBranch_zero]
  have hgd : deriv g 0=1 := by
    have hh := ((ha 0 (mem_ball_self hTp)).differentiableAt.hasDerivAt.sub_const (orbitPoint d c z (i+1))).div_const (isolationSlope d c z i)
    have hv : deriv (isolationBranch d c z i) 0 / isolationSlope d c z i=1 := div_self hD
    rw [hv] at hh
    exact hh.deriv
  exact ⟨hD,hLinear T hT g hg hgInj hg0 hgd⟩

end GeneralMultibrot.UnboundedLargeIsolationReturn
