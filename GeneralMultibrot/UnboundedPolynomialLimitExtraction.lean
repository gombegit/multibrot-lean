/-
Private general-degree stationary exclusion, isolated phase limit.
Actual normalized differential transfer derives the vanishing
triangle defects, then the classification of the nonlinear
polynomial limits closes the contradiction.
-/
module
public import GeneralMultibrot.PolynomialQuadraticInvariant
public import GeneralMultibrot.UnboundedNearNeutralActualIdentity

@[expose] public section
noncomputable section
open Filter Topology Set Function Metric Complex MeasureTheory Polynomial
open scoped BigOperators Real
namespace GeneralMultibrot.UnboundedPolynomialLimitExtraction
open GeneralMultibrot.Levin UnboundedNearNeutralExtraction UnboundedNearNeutralNormalizedChain

set_option maxHeartbeats 2000000

theorem actual_forward_polynomial_limit_contradiction {ι : Type*} {𝒰 : Ultrafilter ι}
    {d : ℕ} (hd : 2≤d) (p : ι→ℕ) (c z : ι→ℂ)
    (hz : ∀ n,ExactPeriodicPoint d (c n) (z n) (p n))
    (hm0 : ∀ n,cycleMultiplier d (c n) (z n) (p n)≠0)
    (hμ : Tendsto (fun n=>‖cycleMultiplier d (c n) (z n) (p n)‖) 𝒰 (𝓝 1))
    (A : ∀ n,InvariantCycleData d (p n) (c n) (z n))
    (s ω : ι→ℂ) (hs : ∀ n,s n≠0) (hw : ∀ n,‖ω n‖≤1)
    {σ C : ℝ} (hσ : 0<σ) (hC : 0≤C)
    (hSep : ∀ n,∀ i j : Fin (p n),i≠j→
      σ≤‖normalizedPoles d (p n) (c n) (z n) (s n) i-normalizedPoles d (p n) (c n) (z n) (s n) j‖)
    (hCoeff : ∀ n i,‖normalizedResidues d (p n) (c n) (z n) (A n).initialCoeff (s n) (ω n) i‖≤C)
    (hFar : ∀ T : ℝ, ∀ᶠ n in 𝒰, ∀ i : Fin (p n), i.val ≠ 0 →
       T < ‖normalizedPoles d (p n) (c n) (z n) (s n) i‖)
    (hAnchor : ∃ k>0,∀ᶠ n in 𝒰,k≤‖ω n‖)
    {r : ℝ} (hr : 0<r) (K Φ : ι→ℂ→ℂ)
    (hK : ∀ n,DifferentiableOn ℂ (K n) (ball 0 r))
    (hK0 : ∀ n,K n 0=0)
    (hΦ : ∀ n,EqOn (Φ n) (fun w=>z n+s n*w) (ball 0 r))
    (hF : ∀ n,EqOn (fun w=>orbitPoint d (c n) (Φ n w) (p n)) (fun w=>z n+s n*K n w) (ball 0 r))
    (hInj : ∀ n,InjOn (fun w=>orbitPoint d (c n) (Φ n w) (p n)) (ball 0 r\{0}))
    (hPole : ∀ n,∀ w∈ball (0:ℂ) r\{0},
      orbitPoint d (c n) (Φ n w) (p n)∉range ((A n).fluxData (hz n)).b)
    {ν : ℕ} (hOverlap : ∀ n y,
      ∑ j∈Finset.Icc 1 (p n),((fun w=>orbitPoint d (c n) (Φ n w) j) '' (ball (0:ℂ) r\{0})).indicator
        (fun _=> (1:ℝ)) y≤ν)
    (P : Polynomial ℂ) (hdeg : 2≤P.natDegree)
    (hconv : TendstoLocallyUniformlyOn K P.eval 𝒰 (ball 0 r)) : False := by
  classical
  let μ := fun n=>cycleMultiplier d (c n) (z n) (p n)
  let e := fun n=>normalizedPoles d (p n) (c n) (z n) (s n)
  let a := fun n=>normalizedResidues d (p n) (c n) (z n) (A n).initialCoeff (s n) (ω n)
  let i₀ := fun n=> (⟨0,(hz n).1⟩ : Fin (p n))
  have he0 : ∀ n,e n (i₀ n)=0 := by intro n;simp [e,i₀,normalizedPoles]
  let S : Set ℂ := {0}
  have hS : IsClosed S := isClosed_singleton
  have hLoc : LocConv (𝒰 : Filter ι) (fun n=>range (e n)) S := by
    intro R ε hε
    filter_upwards [hFar R] with n hn
    constructor
    · intro x hx hxR
      obtain ⟨j,rfl⟩ := hx
      have hj : j.val = 0 := by
        by_contra hne
        exact (not_lt_of_ge hxR) (hn j hne)
      have heq : j=i₀ n := Fin.ext hj
      refine ⟨0,by simp [S],?_⟩
      simp only [heq,he0,sub_self,norm_zero]
      exact hε.le
    · intro y hy hyR
      have hy0 : y=0 := hy
      refine ⟨0,⟨i₀ n,he0 n⟩,?_⟩
      simpa [hy0] using hε.le
  have hSs : ∀ x∈S,∀ y∈S,x≠y→σ≤‖x-y‖ := by simp [S]
  obtain ⟨N,q,L⟩ := exists_plim (𝒰:=𝒰) (e:=e) (w:=ω) (a:=a) (S:=S)
    hσ hC i₀ he0 hSep hw hCoeff hS hSs hLoc
  have hK' : TendstoLocallyUniformlyOn (fun n => deriv (K n)) (deriv P.eval) 𝒰 (ball 0 r) :=
    hconv.deriv (Eventually.of_forall hK) isOpen_ball
  have hP : AnalyticOnNhd ℂ P.eval univ := AnalyticOnNhd.eval_polynomial P
  have hP0 : P.eval 0=0 := tendsto_nhds_unique (hconv.tendsto_at (mem_ball_self hr))
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n=>(hK0 n).symm))
  have hrel : ∀ n,deriv (K n) 0=μ n := by
    intro n
    have hh := UnboundedNearNeutralActualIdentity.normalized_endpoint_derivative (hs n) hr
      (differentiableAt_id : DifferentiableAt ℂ id (0:ℂ)) ((hK n).differentiableAt (ball_mem_nhds _ hr))
      (rfl : id (0:ℂ)=0) (hΦ n) (hF n)
    rw [deriv_id,mul_one] at hh
    exact hh.symm
  have hP1 : ‖P.derivative.eval 0‖=1 := by
    have hP' := (P.hasDerivAt 0).deriv
    rw [←hP']
    exact tendsto_nhds_unique ((hK'.tendsto_at (mem_ball_self hr)).norm)
      (hμ.congr (fun n=>(congrArg norm (hrel n)).symm))
  have hPn : P.derivative.eval 0≠0 := norm_ne_zero_iff.1 (by rw [hP1];norm_num)
  have hPne : ∀ᶠ x in 𝓝[≠] (0:ℂ),P.eval x≠0 := by
    have hh := (P.hasDerivAt 0).eventually_ne hPn (c:=P.eval 0)
    rwa [hP0] at hh
  let V := ball (0:ℂ) r\{0}
  have hV : IsOpen V := isOpen_ball.sdiff isClosed_singleton
  have hTransfer : ∀ n,∃ G : ℂ→ℝ,IntegrableOn G V ∧
      ∫ x in V,G x≤‖ω n‖*(ν*(2*Real.pi*Real.log ‖μ n‖)) ∧
      ∀ x∈V,‖pfr (e n) (ω n) (a n) (K n x)*deriv (K n) x^2-pfr (e n) (ω n) (a n) x‖+
          ‖pfr (e n) (ω n) (a n) x‖-
          ‖pfr (e n) (ω n) (a n) (K n x)*deriv (K n) x^2‖≤G x := by
    intro n
    obtain ⟨G,h1,h2,h3⟩ := actual_normalized_chain_transfer hd (hz n) (hm0 n) (A n) (ω := ω n) (hs n)
      hV (differentiableOn_id : DifferentiableOn ℂ id V) ((hK n).mono sdiff_subset)
      ((hΦ n).mono sdiff_subset) ((hF n).mono sdiff_subset) (hInj n) (hPole n) (hOverlap n)
    refine ⟨G,h1,h2,?_⟩
    intro x hx
    have hh := h3 x hx
    simpa [e,a,normalizedDifferential,deriv_id] using hh
  choose G hGI hGM hGD using hTransfer
  let t := fun n=>‖ω n‖*(ν*(2*Real.pi*Real.log ‖μ n‖))
  have hlog : Tendsto (fun n=>Real.log ‖μ n‖) 𝒰 (𝓝 0) := by
    have hh := (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp hμ
    simpa [Function.comp_def] using hh
  have hbdd : IsBoundedUnder (·≤·) (𝒰 : Filter ι) (norm ∘ (fun n=>‖ω n‖)) := by
    refine ⟨1,?_⟩
    rw [Filter.eventually_map]
    exact Eventually.of_forall fun n=>by simpa using hw n
  have hT0 : Tendsto t 𝒰 (𝓝 0) := by
    have hh := hlog.const_mul (2*Real.pi)
    simp only [mul_zero] at hh
    have hh' := hh.const_mul (ν:ℝ)
    simp only [mul_zero] at hh'
    exact isBoundedUnder_le_mul_tendsto_zero hbdd hh'
  have hreal : ∀ᶠ x in 𝓝[≠] (0:ℂ),
      (q (P.eval x)*deriv P.eval x^2/q x).im=0 ∧
      0≤(q (P.eval x)*deriv P.eval x^2/q x).re := by
    filter_upwards [hPne,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hr),
      self_mem_nhdsWithin] with x hx1 hx2 hx3
    have hxS : x∉S := hx3
    have hkS : P.eval x∉S := hx1
    by_cases hqx : q x=0
    · simp [hqx]
    have tP := tlu_tendsto hS.isOpen_compl L.conv L.diff.continuousOn hxS
    have tk := tlu_tendsto isOpen_ball hconv (hP.differentiableOn.mono (subset_univ _)).continuousOn hx2
    have td := tlu_tendsto isOpen_ball hK'
      ((hP.differentiableOn.deriv isOpen_univ).mono (subset_univ (ball (0:ℂ) r))).continuousOn hx2
    have tP2 := tendsto_comp2 (F := fun n y => pfr (e n) (ω n) (a n) y / N n)
      (tlu_tendsto hS.isOpen_compl L.conv L.diff.continuousOn hkS) tk
    have tA := tP2.mul (td.pow 2)
    have tA' : Tendsto (fun z : ι × ℂ => (pfr (e z.1) (ω z.1) (a z.1) (K z.1 z.2) * deriv (K z.1) z.2 ^ 2) / N z.1)
        (↑𝒰 ×ˢ 𝓝 x) (𝓝 (q (P.eval x) * deriv P.eval x ^ 2)) :=
      tA.congr fun z => by rw [div_mul_eq_mul_div]
    have h7 := defect_lim hV (A := fun n y => pfr (e n) (ω n) (a n) (K n y) * deriv (K n) y ^ 2)
      (P := fun n y => pfr (e n) (ω n) (a n) y) L.one_le (show x∈V from ⟨hx2,hx3⟩)
      tA' tP (Eventually.of_forall fun n=>⟨hGI n,hGM n,hGD n⟩) hT0
    rw [add_comm ‖_ - _‖] at h7
    by_cases hA : q (P.eval x)*deriv P.eval x^2=0
    · rw [hA]; simp
    · have he := (ratio_of_defect hA h7).1
      rw [←inv_div,he,←Complex.ofReal_inv]
      exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩
  exact isolated_phase_polynomial_limit_obstruction L hσ i₀ he0 hAnchor P hdeg hP0 hP1 hreal

end GeneralMultibrot.UnboundedPolynomialLimitExtraction
