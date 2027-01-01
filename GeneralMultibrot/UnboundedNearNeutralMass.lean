/-
Private GeneralMultibrot research development.
Actual all-degree invariant Levin differential has integrable mass
defect with the sharp logarithmic upper bound, via the already
proved rational pushforward/Jacobian and exact singular flux.
This is the vanishing-mass input for actual near-neutral extraction.
-/
module
public import GeneralMultibrot.LevinStrict
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section
noncomputable section
open Filter Topology Set Function Metric Complex MeasureTheory
open scoped Real BigOperators ENNReal
namespace GeneralMultibrot.UnboundedNearNeutralMass
open GeneralMultibrot.Levin GeneralMultibrot.LevinFlux

/-- The actual norm triangle defect of the degree-d rational
pushforward, not an abstract differential mass. -/
def theta (d : ℕ) (c : ℂ) (Q : ℂ→ℂ) (w : ℂ) : ℝ :=
  pushDensity d c (fun u=>‖Q u‖) w-‖Q w‖

theorem actual_theta_nonneg_ae {d p : ℕ} {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) (A : InvariantCycleData d p c z) :
    ∀ᵐ w : ℂ,0≤theta d c (A.fluxData hz).Q w := by
  have hinv : ∀ᵐ w : ℂ,push d c (A.fluxData hz).Q w=(A.fluxData hz).Q w := by
    rw [A.flux_Q_eq hz]
    exact invariantCycleData_push_ae A
  filter_upwards [hinv] with w hw
  unfold theta
  rw [← hw]
  exact sub_nonneg.2 (norm_push_le_pushDensity d c w (A.fluxData hz).Q)

/-- On every sufficiently small equal-radius polar cut, the actual
defect is integrable and its mass plus target norm mass is bounded
by the actual preimage norm mass. -/
theorem actual_theta_cut_mass {d p : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) (A : InvariantCycleData d p c z) :
    let D := A.fluxData hz
    ∃ ρ : ℝ,0<ρ ∧ ∀ t : ℝ,0<t→t≤ρ→
      IntegrableOn (theta d c D.Q) (D.removed (fun _=>t))ᶜ ∧
      (∫ w in (D.removed (fun _=>t))ᶜ,theta d c D.Q w) +
        (∫ w in (D.removed (fun _=>t))ᶜ,‖D.Q w‖) ≤
        ∫ w in ((criticalIter d c)⁻¹'D.removed (fun _=>t))ᶜ,‖D.Q w‖ := by
  dsimp
  let D := A.fluxData hz
  let F := criticalIter d c
  obtain ⟨ρ,hρ,hsep⟩ := D.exists_sep
  let M : Fin p→ℝ := fun i=>‖factor d (D.b i)‖+1
  have hM : ∀ i,0<M i := fun _=>by dsimp [M];positivity
  have hlocal : ∀ i,∃ s>0,∀ w∈ball (D.b i) s,‖F w-F (D.b i)‖≤M i*‖w-D.b i‖ :=
    fun i=>local_lipschitz_of_hasDerivAt (hasDerivAt_criticalIter d c (D.b i))
      (by dsimp [M,factor];linarith)
  choose s hs hbound using hlocal
  refine ⟨ρ,hρ,?_⟩
  intro t ht htρ
  let S := (D.removed (fun _=>t))ᶜ
  let u : Fin p→ℝ := fun i=>min ρ (min (t/M i) (s i))
  have hu : ∀ i,0<u i := fun i=>lt_min hρ (lt_min (div_pos ht (hM i)) (hs i))
  have huρ : ∀ i,u i≤ρ := fun _=>min_le_left _ _
  let B := D.removed u
  have MA := D.mass hρ hsep (A:=D.removed (fun _=>t)) (s:=fun _=>t) (fun _=>ht) (fun _=>htρ)
    (fun i=>inter_balls D.b (fun _=>t) i (fun _=>htρ) fun j hj=>hsep i j hj.symm)
  have MB := D.mass hρ hsep (A:=B) (s:=u) hu huρ
    (fun i=>inter_balls D.b u i huρ fun j hj=>hsep i j hj.symm)
  have hinner : B⊆F⁻¹'D.removed (fun _=>t) := by
    intro w hw
    obtain ⟨i,hi⟩ := mem_iUnion.1 hw
    have hi' : ‖w-D.b i‖<u i := mem_ball_iff_norm.1 hi
    have hu1 : u i≤t/M i := (min_le_right _ _).trans (min_le_left _ _)
    have hu2 : u i≤s i := (min_le_right _ _).trans (min_le_right _ _)
    have hloc := hbound i w (mem_ball_iff_norm.2 (hi'.trans_le hu2))
    apply mem_iUnion.2
    refine ⟨cycleNext hz i,mem_ball_iff_norm.2 ?_⟩
    have hstep : F (D.b i)=D.b (cycleNext hz i) := cycleNext_step hz i
    rw [← hstep]
    calc
      _≤M i*‖w-D.b i‖ := hloc
      _<t := by simpa [mul_comm] using (lt_div_iff₀ (hM i)).1 (hi'.trans_le hu1)
  have hpre : F⁻¹'S⊆Bᶜ := compl_subset_compl.2 hinner
  have hPreI : IntegrableOn (fun w=>‖D.Q w‖) (F⁻¹'S) := MB.1.mono_set hpre
  let U := S∩{w : ℂ|(w-c).im≠0}
  have hS : MeasurableSet S := (D.removed_measurable _).compl
  have hU : MeasurableSet U := hS.inter
    (measurableSet_eq_fun (Complex.measurable_im.comp (measurable_id.sub measurable_const)) measurable_const).compl
  have hUS : U=ᵐ[volume] S := by
    refine ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 inter_subset_left];simp,?_⟩
    apply measure_mono_null (t:={w : ℂ|(w-c).im=0}) _ (volume_null_shifted_real_line c)
    intro w hw
    change (w-c).im=0
    by_contra hne
    exact hw.2 ⟨hw.1,hne⟩
  have hJ := integral_pushDensity_le hd hU (fun w hw=>Or.inr hw.2)
    (A:=F⁻¹'S) (fun w hw=>hw.1) hPreI (fun w=>norm_nonneg (D.Q w))
  have hPush : IntegrableOn (pushDensity d c (fun w=>‖D.Q w‖)) S :=
    hJ.1.congr_set_ae hUS.symm
  have hNorm : IntegrableOn (fun w=>‖D.Q w‖) S := MA.1
  have hθ : IntegrableOn (theta d c D.Q) S := hPush.sub hNorm
  refine ⟨hθ,?_⟩
  change (∫ w in S,theta d c D.Q w)+(∫ w in S,‖D.Q w‖)≤∫ w in (F⁻¹'S),‖D.Q w‖
  calc
    _=∫ w in S,pushDensity d c (fun u=>‖D.Q u‖) w := by unfold theta;rw [integral_sub hPush hNorm];ring
    _=∫ w in U,pushDensity d c (fun u=>‖D.Q u‖) w := (setIntegral_congr_set hUS).symm
    _≤_ := hJ.2

/-- The genuine invariant Levin differential has globally
integrable norm defect, with total mass at most 2π log|μ|.
Consequently every stationary sequence whose multipliers approach
the unit circle has actual defect masses tending to zero. -/
theorem actual_invariant_cycle_total_defect_bound {d p : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) (hm0 : cycleMultiplier d c z p≠0)
    (A : InvariantCycleData d p c z) :
    let D := A.fluxData hz
    Integrable (theta d c D.Q) ∧
      (∫ w,theta d c D.Q w)≤2*Real.pi*Real.log ‖cycleMultiplier d c z p‖ := by
  dsimp
  let D := A.fluxData hz
  let G := theta d c D.Q
  let S := fun t : ℝ=>(D.removed (fun _=>t))ᶜ
  let F := criticalIter d c
  let df : Fin p→ℂ := fun i=>factor d (orbitPoint d c z i)
  have hd0 : ∀ i : Fin p,df i≠0 := by
    intro i
    apply factor_ne_zero hd
    intro he
    exact hm0 ((cycleMultiplier_eq_zero_iff hd c z p).2 ⟨i,i.isLt,he⟩)
  have hlog : ∑ i : Fin p,Real.log ‖df i‖=Real.log ‖cycleMultiplier d c z p‖ := by
    change ∑ i : Fin p,Real.log ‖factor d (orbitPoint d c z i)‖=_
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ=>Real.log ‖factor d (orbitPoint d c z i)‖)]
    rw [← Real.log_prod (fun i hi=>norm_ne_zero_iff.mpr (hd0 ⟨i,Finset.mem_range.1 hi⟩))]
    rw [cycleMultiplier,Complex.norm_prod]
    rfl
  have hnng : ∀ᵐ w : ℂ,0≤G w := actual_theta_nonneg_ae hz A
  obtain ⟨ρ,hρ,hCut⟩ := actual_theta_cut_mass hd hz A
  have hCutB : ∀ t : ℝ,0<t→t≤ρ→(∫ w in S t,G w)≤2*Real.pi*Real.log ‖cycleMultiplier d c z p‖ := by
    intro τ hτ hτρ
    let δ := ∫ w in S τ,G w
    have hcmp : ∀ᶠ t : ℝ in 𝓝[>] 0,
        δ+(∫ w in S t,‖D.Q w‖)≤∫ w in (F⁻¹' D.removed (fun _=>t))ᶜ,‖D.Q w‖ := by
      have hlim : Tendsto (id : ℝ→ℝ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin,hlim.eventually_le_const hτ,hlim.eventually_le_const hρ] with t ht htτ htρ
      have hCut' := hCut t ht htρ
      have hsub : S τ⊆S t := by
        apply compl_subset_compl.2
        intro v hv
        obtain ⟨i,hi⟩ := mem_iUnion.1 hv
        exact mem_iUnion.2 ⟨i,ball_subset_ball htτ hi⟩
      have hmono : δ≤∫ w in S t,G w :=
        setIntegral_mono_set hCut'.1 (ae_restrict_of_ae hnng) (Eventually.of_forall hsub)
      calc
        _≤(∫ w in S t,G w)+(∫ w in S t,‖D.Q w‖) := add_le_add hmono le_rfl
        _≤_ := hCut'.2
    have hu := D.log_derivative_sum_lower_of_mass_gap (cycleNext hz) (cycleNext_step hz)
      (fun i=>hasDerivAt_criticalIter d c (orbitPoint d c z i)) hd0 hcmp
    have hsum : δ≤2*Real.pi*∑ i : Fin p,Real.log ‖df i‖ := by
      simpa only [D,InvariantCycleData.fluxData,norm_one,one_mul,df,factor] using hu
    rw [hlog] at hsum
    exact hsum
  let t : ℕ→ℝ := fun i=>ρ*(1/((i:ℝ)+1))
  have ht : ∀ i,0<t i := fun _=>by unfold t;positivity
  have htρ : ∀ i,t i≤ρ := by
    intro i
    have hi : (0:ℝ) ≤ (i:ℝ) := Nat.cast_nonneg i
    unfold t
    exact mul_le_of_le_one_right hρ.le (by rw [div_le_one (by positivity)];linarith)
  have htc : Tendsto t atTop (𝓝 0) := by
    have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul ρ
    simpa [t] using hh
  have hcover : AECover volume atTop (fun i=>S (t i)) := by
    refine ⟨?_,fun _=>(D.removed_measurable _).compl⟩
    filter_upwards [D.ae_good] with w hw
    have hdpos : ∀ i : Fin p,0<dist w (D.b i) :=
      fun i=>dist_pos.2 (fun h=>hw ⟨i,h.symm⟩)
    have hE := eventually_all.2 (fun i : Fin p=>htc.eventually_le_const (hdpos i))
    filter_upwards [hE] with j hj
    intro hmem
    obtain ⟨i,hi⟩ := mem_iUnion.1 hmem
    exact (not_lt_of_ge (hj i)) (mem_ball.1 hi)
  have hInt : ∀ i,IntegrableOn G (S (t i)) := fun i=>(hCut _ (ht i) (htρ i)).1
  have hBnd : ∀ i,(∫ w in S (t i),G w)≤2*Real.pi*Real.log ‖cycleMultiplier d c z p‖ :=
    fun i=>hCutB _ (ht i) (htρ i)
  have hI : Integrable G :=
    hcover.integrable_of_integral_bounded_of_nonneg_ae _ hInt hnng (Eventually.of_forall hBnd)
  exact ⟨hI,le_of_tendsto (hcover.integral_tendsto_of_countably_generated hI) (Eventually.of_forall hBnd)⟩

end GeneralMultibrot.UnboundedNearNeutralMass
