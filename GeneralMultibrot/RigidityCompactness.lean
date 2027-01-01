/-
Actual finite-comparison QC compactness and boundary rigidity in every
unicritical degree. The public normal-family theorem is the exact vendored
NoWanderingDomains/QC/Calculus/Compactness.lean, not an axiom.
-/
module

public import GeneralMultibrot.RigidityLocalQC
public import NoWanderingDomains.QC.Calculus.Compactness

@[expose] public section

open Set Filter Topology Complex Function MeasureTheory
open scoped ENNReal ComplexConjugate
open GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.RigidityBeltrami

namespace GeneralMultibrot.RigidityCompactness

/-- A genuine analytic QC conjugacy, conformal on the exterior filled-set
    complement and principal-normalized at infinity, determines the
    parameter. Compact support and the actual invariant Beltrami coefficient
    are *derived*, not assumed. -/
theorem analytic_qc_conjugacy_rigidity (d : ℕ) (hd : 2 ≤ d) {c c' : ℂ}
    (hc : c ∈ frontier (multibrotSet d)) {H : ℂ ≃ₜ ℂ}
    {b : NoWanderingDomains.BeltramiCoeff}
    (hH : NoWanderingDomains.IsQCAnalytic H b)
    (hHhol : DifferentiableOn ℂ H (filledJuliaSet d c)ᶜ)
    (hHn : Tendsto (fun z : ℂ => H z-z) (Bornology.cobounded ℂ) (nhds 0))
    (hconj : ∀ z : ℂ, H (criticalIter d c z) = criticalIter d c' (H z)) :
    c = c' := by
  let μ := supportedBeltrami d c (⇑H)
  have hμ : Measurable μ := measurable_supportedBeltrami hd c _
  have hgood := RigidityMRMT.qc_good_differential hH
  have he : μ =ᵐ[volume] b.μ := by
    filter_upwards [hgood] with z hz
    obtain ⟨hdiff,_,hdz,_,hcoef⟩ := hz
    have hEq : beltrami (⇑H) z = b.μ z := by
      unfold beltrami
      change dzbar H z = b.μ z * dz H z at hcoef
      rw [hcoef,mul_div_cancel_right₀ _ hdz]
    by_cases hK : z ∈ filledJuliaSet d c
    · simpa [μ,supportedBeltrami,indicator_of_mem hK] using hEq
    · have hhol := hHhol.differentiableAt
        ((isClosed_filledJuliaSet hd c).isOpen_compl.mem_nhds hK)
      have hbar := dzbar_eq_zero_of_differentiableAt_complex hhol
      change supportedBeltrami d c (⇑H) z = b.μ z
      rw [supportedBeltrami_eq_zero hK]
      simpa [beltrami,hbar] using hEq
  have hbnd : eLpNormEssSup μ volume < 1 := by
    rw [eLpNormEssSup_congr_ae he]
    exact b.bound
  let b' : NoWanderingDomains.BeltramiCoeff := ⟨μ,hμ,hbnd⟩
  have hQ : NoWanderingDomains.IsQCAnalytic H b' := by
    refine ⟨hH.1,hH.2.1,?_⟩
    filter_upwards [hH.2.2,he] with z h1 h2
    change _ = μ z * _
    rw [h2]
    exact h1
  have hsupp : ∀ z : ℂ, 1+‖c‖ < ‖z‖ → b'.μ z = 0 := by
    intro z hz
    have hn : z ∉ filledJuliaSet d c := by
      intro h
      have h' := filledJuliaSet_subset_closedBall hd c h
      rw [Metric.mem_closedBall,dist_zero_right] at h'
      linarith
    exact supportedBeltrami_eq_zero hn
  have hinv := ae_supportedBeltrami_invariant hd
    (hgood.mono fun z hz => ⟨hz.1,hz.2.2.1⟩) hconj
  exact qc_invariant_conjugacy_boundary_rigidity d hd hc hQ hsupp hHn hinv hconj

/-- For uniformly geometrically QC finite comparison maps agreeing with a
    fixed injective exterior identification beyond vanishing Green cutoffs,
    two exterior points supply exact normal-family normalization. A
    subsequence converges to an actual QC homeomorphism agreeing everywhere
    on the exterior. This is a constructive interface from the finite
    geometric comparison problem to the analytic rigidity endpoint. -/
theorem qc_limit_from_shrinking_green_cutoffs (d : ℕ) (hd : 2 ≤ d) (c : ℂ)
    {A : ℕ → ℂ → ℂ} {B : ℂ → ℂ} {τ : ℕ → ℝ} {K : ℝ}
    (hQC : ∀ n, NoWanderingDomains.IsQCGeometric (A n) K)
    (hBinj : InjOn B (filledJuliaSet d c)ᶜ)
    (hcut : ∀ n z, τ n < greenPotential d c z → A n z = B z)
    (hτ : Tendsto τ atTop (nhds 0)) :
    ∃ (φ : ℕ → ℕ) (H : ℂ ≃ₜ ℂ) (b : NoWanderingDomains.BeltramiCoeff),
      StrictMono φ ∧ NoWanderingDomains.IsQCAnalytic H b ∧
      TendstoLocallyUniformly (fun n => A (φ n)) (⇑H) atTop ∧
      (∀ z ∉ filledJuliaSet d c, H z = B z) := by
  let r : ℝ := 2 + ‖c‖
  have hr : 0 < r := by dsimp [r]; positivity
  let p : ℂ := (r : ℂ)
  let q : ℂ := -p
  have hpq : p ≠ q := by
    intro h
    have h' := congrArg Complex.re h
    simp [q,p] at h'
    linarith
  have hp : p ∉ filledJuliaSet d c := by
    intro hp
    have h := filledJuliaSet_subset_closedBall hd c hp
    rw [Metric.mem_closedBall,dist_zero_right] at h
    change ‖(r : ℂ)‖ ≤ 1+‖c‖ at h
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at h
    dsimp [r] at h
    linarith
  have hq : q ∉ filledJuliaSet d c := by
    intro hq
    have h := filledJuliaSet_subset_closedBall hd c hq
    rw [Metric.mem_closedBall,dist_zero_right] at h
    change ‖-(r : ℂ)‖ ≤ 1+‖c‖ at h
    rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at h
    dsimp [r] at h
    linarith
  have hab : B p ≠ B q := fun h => hpq (hBinj hp hq h)
  have hpos := lt_min (greenPotential_pos_of_not_mem_filled hd hp)
    (greenPotential_pos_of_not_mem_filled hd hq)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hτ.eventually (Iio_mem_nhds hpos))
  let A' : ℕ → ℂ → ℂ := fun n => A (N+n)
  have hp' : ∀ n, A' n p = B p := by
    intro n
    exact hcut _ _ ((hN _ (by omega)).trans_le (min_le_left _ _))
  have hq' : ∀ n, A' n q = B q := by
    intro n
    exact hcut _ _ ((hN _ (by omega)).trans_le (min_le_right _ _))
  obtain ⟨ψ,G,hψ,hG,hlim⟩ :=
    NoWanderingDomains.exists_subseq_tendstoLocallyUniformly_isQCGeometric
      (fun n => hQC (N+n)) hpq hab hp' hq'
  let φ : ℕ → ℕ := fun n => N+ψ n
  have hφ : StrictMono φ := fun a b h => Nat.add_lt_add_left (hψ h) _
  let H := hG.2.1.isHomeomorph.homeomorph G
  have hHG : (⇑H : ℂ → ℂ) = G := funext (fun z => IsHomeomorph.homeomorph_apply _ _ _)
  obtain ⟨b,_,hGb⟩ := NoWanderingDomains.isQCAnalytic_of_isQCGeometric hG.1 hG
  have hHb : NoWanderingDomains.IsQCAnalytic H b := by rw [hHG]; exact hGb
  have hlim' : TendstoLocallyUniformly (fun n => A (φ n)) (⇑H) atTop := by
    rw [hHG]
    exact hlim
  refine ⟨φ,H,b,hφ,hHb,hlim',?_⟩
  intro z hz
  have hpz := greenPotential_pos_of_not_mem_filled hd hz
  have heq : (fun n => A (φ n) z) =ᶠ[atTop] (fun _ : ℕ => B z) :=
    ((hτ.comp hφ.tendsto_atTop).eventually (Iio_mem_nhds hpz)).mono
      (fun n hn => hcut _ _ hn)
  have hpt := hlim'.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z)
  exact tendsto_nhds_unique_of_eventuallyEq hpt tendsto_const_nhds heq

/-- The finite comparison scheme closes rigidity of actual boundary
    parameters whose filled Julia set has empty interior. The remaining
    load-bearing geometric input is precisely the uniformly QC sequence
    and its all-exterior comparison agreement beyond vanishing cutoffs. -/
theorem boundary_rigidity_from_finite_comparisons (d : ℕ) (hd : 2 ≤ d)
    {c c' : ℂ} (hc : c ∈ frontier (multibrotSet d))
    (hK : interior (filledJuliaSet d c) = ∅)
    {A : ℕ → ℂ → ℂ} {B : ℂ → ℂ} {τ : ℕ → ℝ} {K : ℝ}
    (hQC : ∀ n, NoWanderingDomains.IsQCGeometric (A n) K)
    (hBinj : InjOn B (filledJuliaSet d c)ᶜ)
    (hBhol : DifferentiableOn ℂ B (filledJuliaSet d c)ᶜ)
    (hBnorm : Tendsto (fun z : ℂ => B z-z) (Bornology.cobounded ℂ) (nhds 0))
    (hBconj : ∀ z ∉ filledJuliaSet d c, B (criticalIter d c z) = criticalIter d c' (B z))
    (hcut : ∀ n z, τ n < greenPotential d c z → A n z = B z)
    (hτ : Tendsto τ atTop (nhds 0)) :
    c = c' := by
  obtain ⟨φ,H,b,hφ,hHb,hlim,hMatch⟩ := qc_limit_from_shrinking_green_cutoffs
    d hd c hQC hBinj hcut hτ
  have hHhol : DifferentiableOn ℂ H (filledJuliaSet d c)ᶜ :=
    hBhol.congr (fun z hz => hMatch z hz)
  have hFar : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ∉ filledJuliaSet d c := by
    exact Bornology.isBounded_def.mp (isCompact_filledJuliaSet hd c).isBounded
  have hHn : Tendsto (fun z : ℂ => H z-z) (Bornology.cobounded ℂ) (nhds 0) :=
    hBnorm.congr' (hFar.mono fun z hz => by change B z-z = H z-z; rw [hMatch z hz])
  have hconj : ∀ z : ℂ, H (criticalIter d c z) = criticalIter d c' (H z) := by
    apply global_conjugacy_from_dense_exterior H.continuous hK
    intro z hz
    have hnext : criticalIter d c z ∉ filledJuliaSet d c := by
      intro h
      exact hz (by rw [← preimage_filledJuliaSet hd c]; exact h)
    rw [hMatch _ hnext,hMatch _ hz,hBconj _ hz]
  exact analytic_qc_conjugacy_rigidity d hd hc hHb hHhol hHn hconj

end GeneralMultibrot.RigidityCompactness
