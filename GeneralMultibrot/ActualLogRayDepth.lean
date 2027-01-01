/- Private GeneralMultibrot research development.
Actual logarithmic dynamical Böttcher coordinates and exact depth transfer
between critical orbit hits and parameter equipotentials in arbitrary degree.
-/
module
public import GeneralMultibrot.PreperiodicParameterLanding
public import GeneralMultibrot.UnboundedHardBarrierProfiles
public import GeneralMultibrot.ActualRayStripPullback

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.PreperiodicParameterLanding GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.UnboundedHardBarrierProfiles
namespace GeneralMultibrot.ActualLogRayDepth

def logRay (d : ℕ) (hd : 2≤d) (c ζ : ℂ) : ℂ :=
  globalChi d hd c (Complex.exp ζ)

theorem logRay_domain {d : ℕ} (hd : 2≤d) {c ζ : ℂ}
    (h : greenPotential d c 0 < ζ.re) :
    (c,logRay d hd c ζ) ∈ dynamicalDomain d := by
  apply (globalChart d hd).chi_maps (c,Complex.exp ζ)
  change Real.exp (greenPotential d c 0)<‖Complex.exp ζ‖
  rw [Complex.norm_exp]
  exact Real.exp_lt_exp.mpr h

theorem logRay_coordinate {d : ℕ} (hd : 2≤d) {c ζ : ℂ}
    (h : greenPotential d c 0 < ζ.re) :
    globalPhi d hd c (logRay d hd c ζ)=Complex.exp ζ := by
  apply (globalChart d hd).phi_chi (c,Complex.exp ζ)
  change Real.exp (greenPotential d c 0)<‖Complex.exp ζ‖
  rw [Complex.norm_exp]
  exact Real.exp_lt_exp.mpr h

theorem logRay_potential {d : ℕ} (hd : 2≤d) {c ζ : ℂ}
    (h : greenPotential d c 0 < ζ.re) :
    greenPotential d c (logRay d hd c ζ)=ζ.re := by
  have he := (globalChart d hd).phi_norm _ (logRay_domain hd h)
  change ‖globalPhi d hd c (logRay d hd c ζ)‖ = _ at he
  rw [logRay_coordinate hd h,Complex.norm_exp,Real.exp_eq_exp] at he
  exact he.symm

theorem critical_hit_logRay_iff {d m : ℕ} (hd : 2≤d) {c ζ : ℂ}
    (hc : c∉multibrotSet d) (hζ : greenPotential d c 0<ζ.re) :
    (criticalIter d c)^[m] c=logRay d hd c ζ ↔
      parameterPhi d hd c ^ (d^m)=Complex.exp ζ := by
  have hdiag : greenPotential d c 0<greenPotential d c c :=
    diagonal_mem_dynamicalDomain hd hc
  have hiter : (c,(criticalIter d c)^[m] c)∈dynamicalDomain d := by
    change greenPotential d c 0<greenPotential d c ((criticalIter d c)^[m] c)
    rw [greenPotential_iterate d hd]
    exact hdiag.trans_le (le_mul_of_one_le_left
      ((greenPotential_nonneg d hd c 0).trans hdiag.le)
      (one_le_pow₀ (by exact_mod_cast (by omega : 1≤d))))
  have hcoord := globalPhi_iterate d hd hdiag m
  change globalPhi d hd c ((criticalIter d c)^[m] c)=parameterPhi d hd c ^ (d^m) at hcoord
  constructor
  · intro he
    rw [← hcoord,he,logRay_coordinate hd hζ]
  · intro he
    have hi := (globalChart d hd).chi_phi (c,(criticalIter d c)^[m] c) hiter
    change globalChi d hd c (globalPhi d hd c ((criticalIter d c)^[m] c))=_ at hi
    rw [hcoord,he] at hi
    exact hi.symm

/-- Exact positive escape depth at an actual critical-orbit ray hit,
without any estimate on earlier iterates or any assumption of MLC. -/
theorem critical_hit_exact_potential {d m : ℕ} (hd : 2≤d) {c ζ : ℂ}
    (hζ : greenPotential d c 0<ζ.re)
    (hhit : (criticalIter d c)^[m] c=logRay d hd c ζ) :
    (d:ℝ)^(m+1)*greenPotential d c 0=ζ.re := by
  have h := greenPotential_iterate d hd c c m
  rw [hhit,logRay_potential hd hζ] at h
  have h0 := greenPotential_step d hd c 0
  rw [GeneralMultibrot.PolynomialCovering.criticalIter_zero (by omega : 0<d)] at h0
  rw [h0,← mul_assoc,← pow_succ] at h
  exact h.symm


/-- Every critical-orbit hit on an actual parameter ray is equivalent to
an exact depth rescaling and an exact integer deck condition on its
dynamical angle. This is an iff, not merely equality of moduli. -/
theorem parameter_depth_critical_hit_iff {d n m : ℕ} (hd : 2≤d)
    (s θ t β : ℝ)
    (h : greenPotential d (depthPoint n (canonicalExteriorData d hd) θ s) 0 < t) :
    let c := depthPoint n (canonicalExteriorData d hd) θ s
    (criticalIter d c)^[m] c = logRay d hd c (stripComplex (t,β)) ↔
      (d:ℝ)^m * height d n s = t ∧ ∃ j : ℤ, β = (d:ℝ)^m * θ + j := by
  dsimp only
  let E := canonicalExteriorData d hd
  let c := depthPoint n E θ s
  change (criticalIter d c)^[m] c = logRay d hd c (stripComplex (t,β)) ↔ _
  have hp : 0<height d n s := height_pos hd s
  have hc : c∉multibrotSet d := by
    change parameterStrip E (height d n s,θ)∉multibrotSet d
    have hm := E.chart.map_target (parameterStrip_target E (q := (height d n s,θ)) hp)
    rw [E.source_eq] at hm
    exact hm
  have hz : greenPotential d c 0 < (stripComplex (t,β)).re := h
  rw [critical_hit_logRay_iff hd hc hz]
  have he : parameterPhi d hd c = stripExp (height d n s,θ) := by
    rw [← canonicalExteriorData_eq d hd c]
    exact parameterStrip_phi E (q := (height d n s,θ)) hp
  rw [he,GeneralMultibrot.ActualRayStripPullback.stripExp_pow]
  push_cast
  exact stripExp_fibers _ _ _ _

end GeneralMultibrot.ActualLogRayDepth
