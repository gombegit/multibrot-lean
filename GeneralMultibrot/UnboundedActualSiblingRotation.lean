/- Genuine degree-d rotation at the first sibling-ray pullback.
The normalized exterior ray and its return use an actual nontrivial
d-th root, rather than the quadratic reflection. -/
module
public import GeneralMultibrot.ActualLogRayAnalytic
public import GeneralMultibrot.ActualDynamicalRayOrder
public import GeneralMultibrot.ActualCoLandingPeriod
public import GeneralMultibrot.ActualParameterBoettcher
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualSiblingRotation
open ActualDynamicalBoettcher ActualParameterBoettcher ActualDynamicalRayOrder ActualCoLandingPeriod
open ActualLogRayDepth ActualLogRayAnalytic BoettcherNearInfinity
set_option maxHeartbeats 1200000

lemma unicritical_rotate {d : ℕ} (c z : ℂ) {ω : ℂ} (hω : ω^d=1) :
    criticalIter d c (ω*z)=criticalIter d c z := by
  simp only [criticalIter,mul_pow,hω,one_mul]

lemma positive_return_rotate {d n : ℕ} (hn : 0<n) (c z : ℂ) {ω : ℂ} (hω : ω^d=1) :
    (criticalIter d c)^[n] (ω*z)=(criticalIter d c)^[n] z := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Function.iterate_succ_apply,Function.iterate_succ_apply,unicritical_rotate c z hω]

lemma return_derivative_rotate {d n : ℕ} (hn : 0<n) (c z : ℂ) {ω : ℂ} (hω : ω^d=1) :
    ω*deriv (criticalIter d c)^[n] (ω*z)=deriv (criticalIter d c)^[n] z := by
  let F := (criticalIter d c)^[n]
  have hF : Differentiable ℂ F := differentiable_iterate _ _ _
  have hωz : HasDerivAt (fun w : ℂ => ω*w) ω z := by
    simpa [id] using ((hasDerivAt_id z).const_mul ω)
  have hd : HasDerivAt (fun z=>F (ω*z)) (deriv F (ω*z)*ω) z :=
    (hF _).hasDerivAt.comp z hωz
  have hEq : (fun z=>F (ω*z))=F := funext fun z=>positive_return_rotate hn c z hω
  rw [hEq] at hd
  exact by simpa [F,mul_comm] using hd.deriv.symm

lemma green_rotate {d : ℕ} (hd : 2≤d) (c z : ℂ) {ω : ℂ} (hω : ω^d=1) :
    greenPotential d c (ω*z)=greenPotential d c z := by
  have h := congrArg (greenPotential d c) (unicritical_rotate c z hω)
  rw [greenPotential_step d hd,greenPotential_step d hd] at h
  exact mul_left_cancel₀ (by exact_mod_cast (show d≠0 by omega)) h

/-- Even before imposing escape, the explicit logarithmic germ has
identical corrections after multiplying z by a d-th root of unity. -/
lemma germ_rotation {d : ℕ} (c z : ℂ) {ω : ℂ} (hω : ω^d=1) :
    boettcherPhi d c (ω*z)=ω*boettcherPhi d c z := by
  have hTerm : ∀ n,boettcherTerm d c (ω*z) n=boettcherTerm d c z n := by
    intro n
    unfold boettcherTerm correction
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl|hn
    · simp only [Function.iterate_zero,id_eq,mul_pow,hω,one_mul]
    · rw [positive_return_rotate hn c z hω]
  have hLog : boettcherLog d c (ω*z)=boettcherLog d c z := by
    unfold boettcherLog
    exact tsum_congr hTerm
  unfold boettcherPhi
  rw [hLog,mul_assoc]

lemma phaseAngle_div_pow {d : ℕ} (hd : 0<d) (r : ℤ) :
    phaseAngle ((r:ℝ)/d)^d=1 := by
  rw [←phaseAngle_pow,show (d:ℝ)*((r:ℝ)/d)=r by field_simp,
    show (r:ℝ)=0+(r:ℤ) by simp,phaseAngle_add_int]
  simp [phaseAngle]

/-- Actual global logarithmic inverse is equivariant for all parameters,
including escaping parameters of the sibling ray, on the full domain
above the critical Green height. -/
theorem actual_logRay_rotation {d : ℕ} (hd : 2≤d) {c ζ δ : ℂ}
    (hζ : greenPotential d c 0<ζ.re) (hδ : δ.re=0) (hω : Complex.exp δ^d=1) :
    logRay d hd c (ζ+δ)=Complex.exp δ*logRay d hd c ζ := by
  let ω := Complex.exp δ
  let U := {z : ℂ | greenPotential d c 0<z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUC : IsPreconnected U := (convex_halfSpace_re_gt _).isPreconnected
  let B := logRay d hd c
  let A := fun z=>globalPhi d hd c (ω*B z)
  let D := fun z=>ω*Complex.exp z
  have hB : DifferentiableOn ℂ B U :=
    logRay_differentiableOn hd hU (c:=fun _=>c) (ζ:=id) (differentiableOn_const _) differentiableOn_id (fun _ hz=>hz)
  have hRotDom : ∀ z∈U,greenPotential d c 0<greenPotential d c (ω*B z) := by
    intro z hz
    rw [green_rotate hd c (B z) hω,show greenPotential d c (B z)=z.re from logRay_potential hd hz]
    exact hz
  have hA : AnalyticOnNhd ℂ A U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    exact (differentiableOn_globalPhi d hd c).comp (hB.const_mul ω) hRotDom
  have hD : AnalyticOnNhd ℂ D U := (Complex.differentiable_exp.const_mul ω).differentiableOn.analyticOnNhd hU
  obtain ⟨S,hS,hHi⟩ := exists_high_agreement d hd c
  let x : ℂ := (max S (greenPotential d c 0)+1:ℝ)
  have hx : x∈U := by change greenPotential d c 0<x.re;unfold x;rw [Complex.ofReal_re];have := le_max_right S (greenPotential d c 0);linarith
  have hxS : S<x.re := by unfold x;rw [Complex.ofReal_re];have := le_max_left S (greenPotential d c 0);linarith
  have he : A=ᶠ[𝓝 x] D := by
    filter_upwards [hU.eventually_mem hx,(isOpen_lt continuous_const Complex.continuous_re).eventually_mem hxS] with z hz hs
    unfold A D
    have hG := logRay_potential hd hz
    have hG' : greenPotential d c (ω*B z)=z.re := by rw [green_rotate hd c (B z) hω];exact hG
    rw [hHi _ (hs.trans_eq hG'.symm),germ_rotation c (B z) hω,←hHi _ (hs.trans_eq hG.symm),logRay_coordinate hd hz]
  have hEq := hA.eqOn_of_preconnected_of_eventuallyEq hD hUC hx he hζ
  have hEq' : globalPhi d hd c (ω*B ζ)=Complex.exp (ζ+δ) := by
    change A ζ=_
    rw [hEq,Complex.exp_add]
    exact mul_comm _ _
  have h1 := (globalChart d hd).chi_phi (c,ω*B ζ) (hRotDom _ hζ)
  change globalChi d hd c (globalPhi d hd c (ω*B ζ))=ω*B ζ at h1
  rw [hEq'] at h1
  exact h1

theorem actual_logRay_angle_rotation {d : ℕ} (hd : 2≤d) {c ζ : ℂ}
    (hζ : greenPotential d c 0<ζ.re) (r : ℤ) :
    logRay d hd c (ζ+2*Real.pi*Complex.I*((r:ℝ)/d))=
      phaseAngle ((r:ℝ)/d)*logRay d hd c ζ := by
  let δ : ℂ := 2*Real.pi*Complex.I*((r:ℝ)/d)
  have hδ : δ.re=0 := by unfold δ;push_cast;simp [Complex.mul_re,Complex.mul_im]
  have hφ : Complex.exp δ=phaseAngle ((r:ℝ)/d) := by
    unfold δ phaseAngle
    congr 1
    push_cast
    ring
  exact hφ ▸ actual_logRay_rotation hd hζ hδ (by rw [hφ];exact phaseAngle_div_pow (by omega) r)

/-- For one fixed degree, no nonidentity branch rotation approaches
the identity. This is the uniform gap replacing the quadratic 2. -/
theorem actual_root_rotation_gap (d : ℕ) (hd : 2≤d) :
    ∃ g : ℝ, 0 < g ∧ ∀ ω : ℂ, ω^d = 1 → ω ≠ 1 → g ≤ ‖ω-1‖ := by
  classical
  let S : Set ℂ := {ω | ω^d=1∧ω≠1}
  have hSet : {ω : ℂ | ω^d=1}.Finite := by
    have hne : (Polynomial.X^d-1 : Polynomial ℂ)≠0 := by
      intro he
      have h := congrArg (fun p : Polynomial ℂ=>p.coeff d) he
      rw [Polynomial.coeff_sub,Polynomial.coeff_X_pow,Polynomial.coeff_one,if_pos rfl,if_neg (show d≠0 from by omega),Polynomial.coeff_zero] at h
      norm_num at h
    have hf := Polynomial.finite_setOfPred_isRoot hne
    refine hf.subset ?_
    intro ω hω
    change ω^d=1 at hω
    simpa [Polynomial.IsRoot,hω]
  have hS : S.Finite := hSet.subset fun _ h=>h.1
  rcases S.eq_empty_or_nonempty with he|hn
  · refine ⟨1,one_pos,?_⟩
    intro ω hω hne
    have ht : ω∈S:=⟨hω,hne⟩
    rw [he] at ht
    contradiction
  · obtain ⟨ω,hω,hMin⟩ := hS.exists_minimalFor (fun z:ℂ=>‖z-1‖) S hn
    refine ⟨‖ω-1‖,norm_pos_iff.2 (sub_ne_zero.2 hω.2),fun z h₁ h₂=>?_⟩
    rcases le_total ‖ω-1‖ ‖z-1‖ with h|h
    · exact h
    · exact hMin ⟨h₁,h₂⟩ h

end GeneralMultibrot.UnboundedActualSiblingRotation
