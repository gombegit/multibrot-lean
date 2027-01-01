/-
Private GeneralMultibrot research development.
Actual rational cycle differential in the exact affine phase units,
and normalized forward/inverse chain defect transfer.
-/
module
public import GeneralMultibrot.UnboundedNearNeutralChain
public import GeneralMultibrot.UnboundedNearNeutralExtraction

@[expose] public section
noncomputable section
open Filter Topology Set Function Metric Complex MeasureTheory
open scoped BigOperators Real
namespace GeneralMultibrot.UnboundedNearNeutralNormalizedChain
open GeneralMultibrot.Levin UnboundedNearNeutralChain UnboundedNearNeutralExtraction

def normalizedPoles (d p : ℕ) (c z s : ℂ) (i : Fin p) : ℂ :=
  (orbitPoint d c z i-z)/s

def normalizedResidues (d p : ℕ) (c z a s ω : ℂ) (i : Fin p) : ℂ :=
  ω*(s*poleCoeff d c z a i)

def normalizedDifferential {d p : ℕ} {c z : ℂ} (A : InvariantCycleData d p c z)
    (s ω : ℂ) : ℂ→ℂ :=
  pfr (normalizedPoles d p c z s) ω
    (normalizedResidues d p c z A.initialCoeff s ω)

/-- The actual normalized rational differential is exactly the
separated-pole principal-part expression used by the extracted
analytic limit theorem, even at the totalized pole values. -/
theorem normalizedDifferential_eq {d p : ℕ} {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) (A : InvariantCycleData d p c z)
    {s ω : ℂ} (hs : s≠0) (w : ℂ) :
    normalizedDifferential A s ω w =
      ω*s^2*(A.fluxData hz).Q (z+s*w) := by
  unfold normalizedDifferential pfr
  rw [A.flux_Q_eq hz,cycleQ,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  let e := normalizedPoles d p c z s i
  have he : z+s*w-orbitPoint d c z i=s*(w-e) := by unfold e normalizedPoles;field_simp;ring
  change ω/(w-e)^2+normalizedResidues d p c z A.initialCoeff s ω i/(w-e)=_
  rw [he,mul_pow]
  unfold normalizedResidues
  by_cases h : w-e=0
  · simp [h]
  · field_simp [h]

/-- Genuine affine-normalized pullback of an actual cycle
differential through a variable analytic phase coordinate. -/
theorem normalized_pullback_eq {d p : ℕ} {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) (A : InvariantCycleData d p c z)
    {s ω : ℂ} (hs : s≠0) {Φ K : ℂ→ℂ} {x : ℂ}
    (hK : DifferentiableAt ℂ K x) (he : Φ=ᶠ[𝓝 x] (fun w=>z+s*K w)) :
    ω*((A.fluxData hz).Q (Φ x)*deriv Φ x^2)=
      normalizedDifferential A s ω (K x)*deriv K x^2 := by
  have hd : deriv Φ x=s*deriv K x := by
    rw [he.deriv_eq]
    exact ((hK.hasDerivAt.const_mul s).const_add z).deriv
  rw [he.self_of_nhds,hd,normalizedDifferential_eq hz A hs]
  ring

/-- Actual normalized chain defect between the two endpoint phase
coordinates U and W. Both forward (U=id, W=return) and inverse
(U=inverse, W=id) are instances. The exact orbit equation is
required on the genuine open set; no approximate lifting. -/
theorem actual_normalized_chain_transfer {d p : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) (hm0 : cycleMultiplier d c z p≠0)
    (A : InvariantCycleData d p c z) {s ω : ℂ} (hs : s≠0)
    {V : Set ℂ} (hV : IsOpen V) {Φ U W : ℂ→ℂ}
    (hU : DifferentiableOn ℂ U V) (hW : DifferentiableOn ℂ W V)
    (hΦ : EqOn Φ (fun x=>z+s*U x) V)
    (hF : EqOn (fun x=>orbitPoint d c (Φ x) p) (fun x=>z+s*W x) V)
    (hinj : InjOn (fun x=>orbitPoint d c (Φ x) p) V)
    (hpole : ∀ x∈V,orbitPoint d c (Φ x) p∉range (A.fluxData hz).b)
    {ν : ℕ} (hν : ∀ y : ℂ,
      ∑ j∈Finset.Icc 1 p,((fun x=>orbitPoint d c (Φ x) j) '' V).indicator (fun _=> (1:ℝ)) y≤ν) :
    ∃ G : ℂ→ℝ,IntegrableOn G V ∧
      ∫ x in V,G x≤‖ω‖*(ν*(2*Real.pi*Real.log ‖cycleMultiplier d c z p‖)) ∧
      ∀ x∈V,
        ‖normalizedDifferential A s ω (W x)*deriv W x^2-normalizedDifferential A s ω (U x)*deriv U x^2‖+
        ‖normalizedDifferential A s ω (U x)*deriv U x^2‖-
          ‖normalizedDifferential A s ω (W x)*deriv W x^2‖≤G x := by
  have hΦd : DifferentiableOn ℂ Φ V := by
    intro x hx
    exact (((hU.differentiableAt (hV.mem_nhds hx)).hasDerivAt.const_mul s).const_add z
      |>.congr_of_eventuallyEq ((hV.eventually_mem hx).mono (fun w hw=>hΦ hw))).differentiableAt.differentiableWithinAt
  obtain ⟨G,hGI,hGb,hG⟩ := actual_cycle_chain_defect hd hz hm0 A hV hΦd hinj hpole hν
  let H := fun x=>‖ω‖*G x
  refine ⟨H,hGI.const_mul _,?_,?_⟩
  · unfold H
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hGb (norm_nonneg _)
  · intro x hx
    have hu := normalized_pullback_eq hz A hs (ω:=ω) (hU.differentiableAt (hV.mem_nhds hx))
      ((hV.eventually_mem hx).mono hΦ)
    have hw := normalized_pullback_eq hz A hs (ω:=ω) (hW.differentiableAt (hV.mem_nhds hx))
      ((hV.eventually_mem hx).mono hF)
    have hu0 : ω*pulledCycle hz A Φ 0 x=normalizedDifferential A s ω (U x)*deriv U x^2 := by
      simpa only [pulledCycle,orbitPoint_zero] using hu
    have hp : ω*pulledCycle hz A Φ p x=normalizedDifferential A s ω (W x)*deriv W x^2 := hw
    have hg := (hG x hx).2 0 p (Nat.zero_le _) le_rfl
    rw [← hu0,← hp,← mul_sub,norm_mul,norm_mul,norm_mul]
    unfold H
    have h := mul_le_mul_of_nonneg_left hg (norm_nonneg ω)
    nlinarith

end GeneralMultibrot.UnboundedNearNeutralNormalizedChain
