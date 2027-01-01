/-
Private GeneralMultibrot research development.
Actual near-neutral inverse/forward return identity extraction.
The geometric separation, coefficient normalization and bounded
orbit-transport inputs are displayed explicitly; the mass estimate,
meromorphic extraction and actual phase-coordinate identity are
proved in the checked dependencies.
-/
module
public import GeneralMultibrot.UnboundedNearNeutralNormalizedChain

@[expose] public section
noncomputable section
open Filter Topology Set Function Metric Complex MeasureTheory
open scoped BigOperators Real
namespace GeneralMultibrot.UnboundedNearNeutralActualIdentity
open GeneralMultibrot.Levin UnboundedNearNeutralExtraction UnboundedNearNeutralNormalizedChain

/-- The exact normalized return equation determines its derivative
at zero: μ times the starting normalized derivative is the final
normalized derivative. -/
theorem normalized_endpoint_derivative {d p : ℕ} {c z s : ℂ} (hs : s≠0)
    {r : ℝ} (hr : 0<r) {Φ U W : ℂ→ℂ}
    (hU : DifferentiableAt ℂ U 0) (hW : DifferentiableAt ℂ W 0)
    (hU0 : U 0=0)
    (hΦ : EqOn Φ (fun w=>z+s*U w) (ball (0:ℂ) r))
    (hF : EqOn (fun w=>orbitPoint d c (Φ w) p) (fun w=>z+s*W w) (ball (0:ℂ) r)) :
    cycleMultiplier d c z p*deriv U 0=deriv W 0 := by
  have h0 : (0:ℂ)∈ball (0:ℂ) r := mem_ball_self hr
  have hΦ0 : Φ 0=z := by simpa [hU0] using hΦ h0
  have hΦd := ((hU.hasDerivAt.const_mul s).const_add z).congr_of_eventuallyEq
    ((isOpen_ball.eventually_mem h0).mono (fun w hw=>hΦ hw))
  have hA : HasDerivAt (fun w=>orbitPoint d c w p) (cycleMultiplier d c z p) (Φ 0) := by
    rw [hΦ0]
    exact hasDerivAt_orbitPoint d c z p
  have h1 := hA.comp 0 hΦd
  have h2 := (hW.hasDerivAt.const_mul s).const_add z
  have he := h1.congr_of_eventuallyEq ((isOpen_ball.eventually_mem h0).mono (fun w hw=>(hF hw).symm))
  have hh := he.unique h2
  apply mul_left_cancel₀ hs
  linear_combination hh

/-- Actual normalized stationary sequence: a forward return or
its locally defined inverse must tend to the identity when the
genuine transport and normalized pole data satisfy the stated
bounds. The multiplier tends to one; its actual invariant
cycle data (from stationarity) is used, with no assumption of a
vanishing mass or a convergent principal-part family. -/
theorem actual_near_neutral_identity_extraction {ι : Type*} {𝒰 : Ultrafilter ι}
    {d : ℕ} (hd : 2≤d) (p : ι→ℕ) (c z : ι→ℂ)
    (hz : ∀ n,ExactPeriodicPoint d (c n) (z n) (p n))
    (hm0 : ∀ n,cycleMultiplier d (c n) (z n) (p n)≠0)
    (hμ : Tendsto (fun n=>cycleMultiplier d (c n) (z n) (p n)) 𝒰 (𝓝 1))
    (A : ∀ n,InvariantCycleData d (p n) (c n) (z n))
    (s ω : ι→ℂ) (hs : ∀ n,s n≠0) (hw : ∀ n,‖ω n‖≤1)
    {σ C : ℝ} (hσ : 0<σ) (hC : 0≤C)
    (hSep : ∀ n,∀ i j : Fin (p n),i≠j→
      σ≤‖normalizedPoles d (p n) (c n) (z n) (s n) i-normalizedPoles d (p n) (c n) (z n) (s n) j‖)
    (hCoeff : ∀ n i,‖normalizedResidues d (p n) (c n) (z n) (A n).initialCoeff (s n) (ω n) i‖≤C)
    (hAnchor : ∃ k>0,∀ᶠ n in 𝒰,k≤‖ω n‖∨
      k≤‖normalizedResidues d (p n) (c n) (z n) (A n).initialCoeff (s n) (ω n) ⟨0,(hz n).1⟩‖)
    {r R : ℝ} (hr : 0<r) (K Φ U W : ι→ℂ→ℂ)
    (hK : ∀ n,DifferentiableOn ℂ (K n) (ball 0 r))
    (hBound : ∀ n,∀ x∈ball (0:ℂ) r,‖K n x‖≤R)
    (hK0 : ∀ n,K n 0=0)
    (hOrient : (∀ n,U n=id ∧ W n=K n) ∨ (∀ n,U n=K n ∧ W n=id))
    (hΦ : ∀ n,EqOn (Φ n) (fun w=>z n+s n*U n w) (ball 0 r))
    (hF : ∀ n,EqOn (fun w=>orbitPoint d (c n) (Φ n w) (p n)) (fun w=>z n+s n*W n w) (ball 0 r))
    (hInj : ∀ n,InjOn (fun w=>orbitPoint d (c n) (Φ n w) (p n)) (ball 0 r\{0}))
    (hPole : ∀ n,∀ w∈ball (0:ℂ) r\{0},
      orbitPoint d (c n) (Φ n w) (p n)∉range ((A n).fluxData (hz n)).b)
    {ν : ℕ} (hOverlap : ∀ n y,
      ∑ j∈Finset.Icc 1 (p n),((fun w=>orbitPoint d (c n) (Φ n w) j) '' (ball (0:ℂ) r\{0})).indicator
        (fun _=> (1:ℝ)) y≤ν) :
    IdAt (𝒰 : Filter ι) K 0 := by
  classical
  let μ := fun n=>cycleMultiplier d (c n) (z n) (p n)
  let e := fun n=>normalizedPoles d (p n) (c n) (z n) (s n)
  let a := fun n=>normalizedResidues d (p n) (c n) (z n) (A n).initialCoeff (s n) (ω n)
  let i₀ := fun n=> (⟨0,(hz n).1⟩ : Fin (p n))
  have he0 : ∀ n,e n (i₀ n)=0 := by intro n;simp [e,i₀,normalizedPoles]
  have hU : ∀ n,DifferentiableOn ℂ (U n) (ball 0 r) := by
    intro n
    rcases hOrient with h|h
    · rw [(h n).1];exact differentiableOn_id
    · rw [(h n).1];exact hK n
  have hW : ∀ n,DifferentiableOn ℂ (W n) (ball 0 r) := by
    intro n
    rcases hOrient with h|h
    · rw [(h n).2];exact hK n
    · rw [(h n).2];exact differentiableOn_id
  have hU0 : ∀ n,U n 0=0 := by
    intro n
    rcases hOrient with h|h
    · rw [(h n).1];rfl
    · rw [(h n).1,hK0]
  have hrel : ∀ n,μ n*deriv (U n) 0=deriv (W n) 0 := fun n=>
    normalized_endpoint_derivative (hs n) hr
      ((hU n).differentiableAt (ball_mem_nhds _ hr)) ((hW n).differentiableAt (ball_mem_nhds _ hr))
      (hU0 n) (hΦ n) (hF n)
  have hK1 : Tendsto (fun n=>deriv (K n) 0) 𝒰 (𝓝 1) := by
    rcases hOrient with h|h
    · have heq : ∀ n,deriv (K n) 0=μ n := by
        intro n
        have hh := hrel n
        rw [(h n).1,(h n).2,deriv_id,mul_one] at hh
        exact hh.symm
      exact hμ.congr (fun n=>(heq n).symm)
    · have heq : ∀ n,deriv (K n) 0=(μ n)⁻¹ := by
        intro n
        have hh := hrel n
        rw [(h n).1,(h n).2,deriv_id] at hh
        have hne : μ n≠0 := hm0 n
        calc
          _=(μ n*deriv (K n) 0)/μ n := by field_simp
          _=_ := by rw [hh,one_div]
      simpa using (hμ.inv₀ one_ne_zero).congr (fun n=>(heq n).symm)
  let V := ball (0:ℂ) r\{0}
  have hV : IsOpen V := isOpen_ball.sdiff isClosed_singleton
  have hTransfer : ∀ n,∃ G : ℂ→ℝ,IntegrableOn G V ∧
      ∫ x in V,G x≤‖ω n‖*(ν*(2*Real.pi*Real.log ‖μ n‖)) ∧
      ∀ x∈V,‖normalizedDifferential (A n) (s n) (ω n) (W n x)*deriv (W n) x^2-
        normalizedDifferential (A n) (s n) (ω n) (U n x)*deriv (U n) x^2‖+
        ‖normalizedDifferential (A n) (s n) (ω n) (U n x)*deriv (U n) x^2‖-
        ‖normalizedDifferential (A n) (s n) (ω n) (W n x)*deriv (W n) x^2‖≤G x := fun n=>
    actual_normalized_chain_transfer hd (hz n) (hm0 n) (A n) (hs n) hV
      ((hU n).mono sdiff_subset) ((hW n).mono sdiff_subset)
      ((hΦ n).mono sdiff_subset) ((hF n).mono sdiff_subset) (hInj n) (hPole n) (hOverlap n)
  choose G hGI hGM hGD using hTransfer
  let t := fun n=>‖ω n‖*(ν*(2*Real.pi*Real.log ‖μ n‖))
  have hlog : Tendsto (fun n=>Real.log ‖μ n‖) 𝒰 (𝓝 0) := by
    have hn : Tendsto (fun n=>‖μ n‖) 𝒰 (𝓝 (1:ℝ)) := by simpa using hμ.norm
    have hh := (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp hn
    simpa [Function.comp_def] using hh
  have hbdd : IsBoundedUnder (·≤·) (𝒰 : Filter ι) (norm ∘ (fun n=>‖ω n‖)) :=
    by
    refine ⟨1,?_⟩
    rw [Filter.eventually_map]
    exact Eventually.of_forall fun n=>by simpa using hw n
  have hT0 : Tendsto t 𝒰 (𝓝 0) := by
    have hh := hlog.const_mul (2*Real.pi)
    simp only [mul_zero] at hh
    have hh' := hh.const_mul (ν:ℝ)
    simp only [mul_zero] at hh'
    exact isBoundedUnder_le_mul_tendsto_zero hbdd hh'
  obtain ⟨S,hS,hLoc⟩ := ultra_locConv (𝒰:=𝒰) (fun n=>range (e n))
  have h0S : (0:ℂ)∈S := hLoc.zero_mem hS fun n=>⟨i₀ n,he0 n⟩
  have hSs : ∀ x∈S,∀ y∈S,x≠y→σ≤‖x-y‖ := by
    apply hLoc.sep
    intro n x hx y hy hxy
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    rw [←hi,←hj]
    exact hSep n i j (fun hij=>hxy (by rw [←hi,←hj,hij]))
  obtain ⟨N,q,L⟩ := exists_plim (𝒰:=𝒰) (e:=e) (w:=ω) (a:=a) (S:=S)
    hσ hC i₀ he0 hSep hw hCoeff hS hSs hLoc
  refine near_id L hσ i₀ he0 h0S hS hSs hAnchor hr
    (Eventually.of_forall fun n=>⟨hK n,hBound n⟩) (Eventually.of_forall hK0) hK1 (G:=G) (t:=t) ?_ hT0
  rcases hOrient with h|h
  · left
    refine Eventually.of_forall fun n=>⟨hGI n,hGM n,?_⟩
    intro x hx
    have hh := hGD n x hx
    rw [(h n).1,(h n).2,deriv_id,one_pow,mul_one] at hh
    exact hh
  · right
    refine Eventually.of_forall fun n=>⟨hGI n,hGM n,?_⟩
    intro x hx
    have hh := hGD n x hx
    rw [(h n).1,(h n).2,deriv_id,one_pow,mul_one] at hh
    exact hh

end GeneralMultibrot.UnboundedNearNeutralActualIdentity
