/-
Actual limiting power return of a sequence of arbitrarily isolated
unicritical cycles. The nonlinear polynomial has degree exactly d
at every unit-multiplier limit, not just at multiplier 1.
-/
module
public import GeneralMultibrot.UnboundedLargeIsolationModel
public import GeneralMultibrot.UnboundedScaledPhaseSeparation
public import GeneralMultibrot.UnboundedPolynomialLimitExtraction
public import GeneralMultibrot.UnboundedA2Good

@[expose] public section
noncomputable section
open Set Filter Function Topology Metric Complex Polynomial
namespace GeneralMultibrot.UnboundedLargeIsolationModel
open GeneralMultibrot.Levin UnboundedLargeIsolationReturn UnboundedLargeIsolationTransport
open GeneralMultibrot.UnboundedNearNeutralExtraction

set_option maxHeartbeats 1000000

def powerReturnPolynomial (d : ℕ) (β ω θ : ℂ) : Polynomial ℂ :=
  C θ*((C β+C (ω/θ)*X)^d-C (β^d))

theorem powerReturnPolynomial_eval (d : ℕ) (β ω θ w : ℂ) :
    (powerReturnPolynomial d β ω θ).eval w=powerReturnModel d β ω θ w := by
  simp [powerReturnPolynomial,powerReturnModel,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

theorem powerReturnPolynomial_degree {d : ℕ} (hd : 0<d) {β ω θ : ℂ}
    (hω : ω≠0) (hθ : θ≠0) : (powerReturnPolynomial d β ω θ).natDegree=d := by
  have hq : (C β+C (ω/θ)*X).natDegree=1 := by
    rw [add_comm, natDegree_add_C, natDegree_C_mul_X _ (div_ne_zero hω hθ)]
  have hp : ((C β+C (ω/θ)*X)^d).natDegree=d := by rw [natDegree_pow,hq,mul_one]
  unfold powerReturnPolynomial
  rw [natDegree_C_mul hθ, natDegree_sub_eq_left_of_natDegree_lt (by simpa [hp] using hd), hp]

theorem powerReturnModel_tlu {ι : Type*} {𝒰 : Ultrafilter ι} {d : ℕ}
    {β ω θ : ι→ℂ} {b a t : ℂ} (hβ : Tendsto β 𝒰 (𝓝 b))
    (hω : Tendsto ω 𝒰 (𝓝 a)) (hθ : Tendsto θ 𝒰 (𝓝 t)) (ht : t≠0) :
    TendstoLocallyUniformlyOn (fun n=>powerReturnModel d (β n) (ω n) (θ n))
      (powerReturnModel d b a t) 𝒰 univ := by
  rw [isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x hx
  have hb := hβ.comp (tendsto_fst (g:=𝓝 x))
  have ha := hω.comp (tendsto_fst (g:=𝓝 x))
  have hT := hθ.comp (tendsto_fst (g:=𝓝 x))
  have hlim := hT.mul (((hb.add (ha.mul (tendsto_snd.div hT ht))).pow d).sub (hb.pow d))
  have hf : Continuous (powerReturnModel d b a t) := by unfold powerReturnModel; fun_prop
  exact ((hf.continuousAt.tendsto.comp (tendsto_snd (f:=(𝒰 : Filter ι)))).prodMk_nhds hlim).mono_right
    (nhds_le_uniformity _)

/-- Actual polynomial limit from the geometric postcritical disks. -/
theorem actual_isolated_power_limit {ι : Type*} {𝒰 : Ultrafilter ι}
    {d : ℕ} (hd : 2≤d) (p : ι→ℕ) (c z : ι→ℂ) (i : ι→ℕ)
    (hp : ∀ n,ExactPeriodicPoint d (c n) (z n) (p n))
    (hz : ∀ n,z n≠0) (hm : ∀ n,‖cycleMultiplier d (c n) (z n) (p n)‖≤2)
    (hμ : Tendsto (fun n=>‖cycleMultiplier d (c n) (z n) (p n)‖) 𝒰 (𝓝 1))
    (hi : ∀ n,i n≤p n-1)
    (hD : ∀ n,isolationSlope d (c n) (z n) (i n)≠0)
    (hG : ∀ T : ℝ, 4≤T → ∀ᶠ n in 𝒰, LargeIsolationGeometry d (p n) (c n) (z n) T)
    {r : ℝ} (hr : 0<r) :
    ∃ P : Polynomial ℂ, P.natDegree=d ∧
      TendstoLocallyUniformlyOn (fun n=>isoReturn d (c n) (z n) (p n) (i n)) P.eval 𝒰 (ball 0 r) := by
  letI : UnboundedCuspTheory.CuspDegree := ⟨d,hd⟩
  let β := fun n=>criticalPhase (z n)
  let ω := fun n=>isoOmega d (c n) (z n) (p n)
  let θ := fun n=>isoPhase d (c n) (z n) (i n)
  obtain ⟨b,hb,hbN⟩ := UnboundedA2.exists_lim (𝒰:=𝒰) (u:=β) (B:=1)
    (Eventually.of_forall fun n=>(criticalPhase_norm (hz n)).le)
  obtain ⟨a,ha,haN⟩ := UnboundedA2.exists_lim (𝒰:=𝒰) (u:=ω) (B:=2)
    (Eventually.of_forall fun n=>by unfold ω;rw [isoOmega_norm hd (hz n)];exact (div_le_self (norm_nonneg _) (by exact_mod_cast Nat.one_le_of_lt (show 0<d by omega))).trans (hm n))
  obtain ⟨t,ht,htN⟩ := UnboundedA2.exists_lim (𝒰:=𝒰) (u:=θ) (B:=1)
    (Eventually.of_forall fun n=>(isoPhase_norm (hD n)).le)
  have ht1 : ‖t‖=1 := tendsto_nhds_unique ht.norm (tendsto_const_nhds.congr' (Eventually.of_forall fun n=>(isoPhase_norm (hD n)).symm))
  have ht0 : t≠0 := norm_ne_zero_iff.1 (by rw [ht1];norm_num)
  have ha1 : ‖a‖=1/(d:ℝ) := by
    apply tendsto_nhds_unique ha.norm
    exact (hμ.div_const (d:ℝ)).congr (fun n=>(isoOmega_norm hd (hz n)).symm)
  have ha0 : a≠0 := norm_ne_zero_iff.1 (by rw [ha1]; positivity)
  let P := powerReturnPolynomial d b a t
  refine ⟨P,powerReturnPolynomial_degree (by omega) ha0 ht0,?_⟩
  have hmodel := (powerReturnModel_tlu (d:=d) hb ha ht ht0).mono (subset_univ (ball (0:ℂ) r))
  rw [Metric.tendstoLocallyUniformlyOn_iff] at hmodel ⊢
  intro ε hε x hx
  obtain ⟨V,hV,hVt⟩ := hmodel (ε/2) (by positivity) x hx
  obtain ⟨C,T₀,hC,hT₀,hRet⟩ := actual_isolation_return_model hd hr
  let T := max 4 (max T₀ (2*C/ε+1))
  have hT : 4≤T := le_max_left _ _
  have hT₀' : T₀≤T := (le_max_left _ _).trans (le_max_right _ _)
  have hTerr : C/T < ε/2 := by
    have hh : 2*C/ε+1≤T := (le_max_right _ _).trans (le_max_right _ _)
    have htpos : 0<T := by linarith
    rw [div_lt_iff₀ htpos]
    have h : 2*C/ε*ε=2*C := div_mul_cancel₀ _ hε.ne'
    nlinarith
  refine ⟨V ∩ ball (0:ℂ) r,inter_mem hV self_mem_nhdsWithin,?_⟩
  filter_upwards [hG T hT,hVt] with n hn hnV
  intro w hw
  have hh := (hRet (p n) (c n) (z n) (hp n) (hz n) (hm n) T hT₀' hn.injective
    (i n) (hi n)).2 w (mem_ball_zero_iff.1 hw.2).le
  rw [powerReturnPolynomial_eval]
  have h1 := hnV w hw.1
  rw [dist_eq_norm] at h1 ⊢
  dsimp [β,ω,θ] at h1
  have hh' := norm_sub_le (isoReturn d (c n) (z n) (p n) (i n) w -
      powerReturnModel d (criticalPhase (z n)) (isoOmega d (c n) (z n) (p n)) (isoPhase d (c n) (z n) (i n)) w)
    (powerReturnModel d b a t w -
      powerReturnModel d (criticalPhase (z n)) (isoOmega d (c n) (z n) (p n)) (isoPhase d (c n) (z n) (i n)) w)
  rw [sub_sub_sub_cancel_right] at hh'
  rw [norm_sub_rev] at hh'
  linarith

end GeneralMultibrot.UnboundedLargeIsolationModel
