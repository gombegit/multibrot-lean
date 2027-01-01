/-
A degree-d branched map p∘H, with H a genuine QC homeomorphism, becomes
entire after an invariant Beltrami coordinate change. Local QC patches of
the actual noncritical polynomial provide weak regularity, and the
single actual critical point is removed by continuity.
-/
module
public import GeneralMultibrot.RigidityLocalQC

@[expose] public section
open Set Filter Topology Complex Function MeasureTheory
open scoped ComplexConjugate
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.RigidityWeyl
noncomputable section
namespace GeneralMultibrot.QCPowerInvariantHolomorphy
set_option maxHeartbeats 1000000

def qcPower (d:ℕ) (H:ℂ≃ₜℂ) (z:ℂ) : ℂ := (H z)^d

theorem qcPower_continuous (d:ℕ) (H:ℂ≃ₜℂ) : Continuous (qcPower d H) :=
  H.continuous.pow d

theorem qc_homeomorph_preimage_null {H:ℂ≃ₜℂ} {b:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H b) {A:Set ℂ} (hA:volume A=0) :
    volume (H ⁻¹' A)=0 := by
  have hh : hH.1.1.homeomorph (⇑H)=H := by
    ext z; exact IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨bI,hI⟩ := hH.inverse_isQCAnalytic
  rw [hh] at hI
  have he : H ⁻¹' A=H.symm '' A := by
    ext z
    constructor
    · intro hz; exact ⟨H z,hz,H.symm_apply_apply z⟩
    · rintro ⟨w,hw,rfl⟩
      simpa using hw
  rw [he]
  exact RigidityMRMT.qc_image_null hI A hA

theorem qcPower_preimage_null (d:ℕ) (hd:0<d) {H:ℂ≃ₜℂ}
    {b:NoWanderingDomains.BeltramiCoeff} (hH:NoWanderingDomains.IsQCAnalytic H b)
    {A:Set ℂ} (hA:volume A=0) : volume (qcPower d H ⁻¹' A)=0 := by
  have he : qcPower d H ⁻¹' A=H ⁻¹' ((criticalIter d 0) ⁻¹' A) := by
    ext z
    simp [qcPower,criticalIter]
  rw [he]
  exact qc_homeomorph_preimage_null hH (criticalIter_preimage_null d hd 0 hA)

theorem ae_qcPower (d:ℕ) (hd:0<d) {H:ℂ≃ₜℂ} {b:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H b) {p:ℂ→Prop}
    (hp:∀ᵐ z ∂volume,p z) :
    ∀ᵐ z ∂volume,p (qcPower d H z) :=
  ae_iff.mpr (qcPower_preimage_null d hd hH (ae_iff.mp hp))

/-- The branched map has nonzero holomorphic Wirtinger coefficient a.e.;
its Beltrami factor is exactly that of H. -/
theorem ae_qcPower_differential (d:ℕ) (hd:0<d) {H:ℂ≃ₜℂ} {b:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H b) :
    ∀ᵐ z ∂volume,DifferentiableAt ℝ (qcPower d H) z ∧
      dz (qcPower d H) z≠0 ∧ dzbar (qcPower d H) z=b.μ z*dz (qcPower d H) z := by
  have hae : ∀ᵐ z∂volume,H z≠0 := ae_iff.mpr (by
    have he : {z:ℂ|¬H z≠0}=H ⁻¹' ({0}:Set ℂ) := by ext z; simp
    rw [he]
    exact qc_homeomorph_preimage_null hH (measure_singleton 0))
  filter_upwards [RigidityMRMT.qc_good_differential hH,hae] with z hz hz0
  let p:=criticalIter d 0
  have hpd := (hasDerivAt_criticalIter d 0 (H z)).differentiableAt
  have hpder := (hasDerivAt_criticalIter d 0 (H z)).deriv
  have hpne : deriv p (H z)≠0 := by
    change deriv (criticalIter d 0) (H z)≠0
    rw [hpder]
    exact mul_ne_zero (by exact_mod_cast hd.ne') (pow_ne_zero _ hz0)
  have he : qcPower d H=(fun z=>p (H z)) := by ext z; simp [qcPower,p,criticalIter]
  obtain ⟨hdz,hdb⟩ := wirtinger_comp (F:=p) (G:=H) (hpd.restrictScalars ℝ) hz.1
  rw [dz_eq_deriv_of_differentiableAt_complex hpd,dzbar_eq_zero_of_differentiableAt_complex hpd,
    zero_mul,add_zero] at hdz hdb
  have heμ : dzbar H z=b.μ z*dz H z := hz.2.2.2.2
  rw [he,hdz,hdb,heμ]
  exact ⟨(hpd.restrictScalars ℝ).comp z hz.1,mul_ne_zero hpne hz.2.2.1,by ring⟩

/-- Exact invariant general Beltrami equation yields a.e. complex
differentiability of the quotient of E∘Q by E. -/
theorem ae_qcPower_invariant_conjugate {d:ℕ} (hd:0<d) {H E:ℂ≃ₜℂ}
    {bH bE:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H bH) (hE:NoWanderingDomains.IsQCAnalytic E bE)
    (hinv:∀ᵐ z∂volume,
      dzbar (qcPower d H) z+bE.μ (qcPower d H z)*conj (dz (qcPower d H) z)=
      bE.μ z*(dz (qcPower d H) z+bE.μ (qcPower d H z)*conj (dzbar (qcPower d H) z))) :
    ∀ᵐ w∂volume,DifferentiableAt ℂ (fun u=>E (qcPower d H (E.symm u))) w := by
  let Q:=qcPower d H
  have hgood := RigidityMRMT.qc_good_differential hE
  have hQgood := ae_qcPower_differential d hd hH
  have hEfor := ae_qcPower d hd hH hgood
  apply ae_complex_differentiable_quotient (E:=E) (μ:=bE.μ) (F:=fun z=>E (Q z)) (RigidityMRMT.qc_image_null hE)
  filter_upwards [hgood,hQgood,hEfor,hinv] with z hz hq he hi
  have he' := he.1.comp z hq.1
  refine ⟨he',hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1,?_,hz.2.2.2.2⟩
  obtain ⟨h1,h2⟩ := wirtinger_comp (F:=E) (G:=Q) he.1 hq.1
  have hec : dzbar E (Q z)=bE.μ (Q z)*dz E (Q z) := he.2.2.2.2
  rw [h1,h2,hec]
  change dz E (Q z)*dzbar Q z+bE.μ (Q z)*dz E (Q z)*conj (dz Q z)=
    bE.μ z*(dz E (Q z)*dz Q z+bE.μ (Q z)*dz E (Q z)*conj (dzbar Q z))
  linear_combination dz E (Q z)*hi

/-- Upgrade the invariant a.e. quotient to an entire holomorphic map,
using actual local QC patches and the verified weak Cauchy-Riemann
argument rather than assuming complex regularity. -/
theorem qcPower_invariant_conjugate_entire {d:ℕ} (hd:2≤d) {H E:ℂ≃ₜℂ}
    {bH bE:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H bH) (hE:NoWanderingDomains.IsQCAnalytic E bE)
    (hinv:∀ᵐ z∂volume,
      dzbar (qcPower d H) z+bE.μ (qcPower d H z)*conj (dz (qcPower d H) z)=
      bE.μ z*(dz (qcPower d H) z+bE.μ (qcPower d H z)*conj (dzbar (qcPower d H) z))) :
    Differentiable ℂ (fun u=>E (qcPower d H (E.symm u))) := by
  let Q := qcPower d H
  let G : ℂ→ℂ := fun u=>E (Q (E.symm u))
  have hGc : Continuous G := E.continuous.comp ((qcPower_continuous d H).comp E.symm.continuous)
  have hae := ae_qcPower_invariant_conjugate (by omega : 0<d) hH hE hinv
  have hhomeo : hE.1.1.homeomorph (⇑E)=E := by ext z; exact IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨bI,hI⟩ := hE.inverse_isQCAnalytic
  rw [hhomeo] at hI
  let w₀ := E (H.symm 0)
  have hGhol : ∀w:ℂ,w≠w₀→DifferentiableAt ℂ G w := by
    intro w hw
    let p := H (E.symm w)
    have hp : p≠0 := by
      intro he
      apply hw
      calc w=E (E.symm w) := (E.apply_symm_apply w).symm
        _=E (H.symm p) := by simp [p]
        _=w₀ := by rw [he]
    have hdp : deriv (criticalIter d 0) p≠0 := by
      rw [(hasDerivAt_criticalIter d 0 p).deriv]
      exact mul_ne_zero (by exact_mod_cast (by omega:d≠0)) (pow_ne_zero _ hp)
    have hfc : ContDiff ℂ 1 (criticalIter d 0) := by unfold criticalIter; fun_prop
    obtain ⟨F,bF,hF,hlocal⟩ := qc_extend_holomorphic_germ hfc hdp
    obtain ⟨bHI,hHI⟩ := qc_comp hH hI
    obtain ⟨bFHI,hFHI⟩ := qc_comp hF hHI
    obtain ⟨bS,hS⟩ := qc_comp hE hFHI
    let S : ℂ→ℂ := E ∘ F ∘ H ∘ E.symm
    have hSqc : NoWanderingDomains.IsQCAnalytic S bS := hS
    have ht : Tendsto (H ∘ E.symm) (𝓝 w) (𝓝 p) := (H.continuous.comp E.symm.continuous).continuousAt
    have hEq : S=ᶠ[𝓝 w] G := by
      filter_upwards [hlocal.comp_tendsto ht] with z hz
      change E (F (H (E.symm z)))=E ((H (E.symm z))^d)
      exact congrArg E (by simpa [criticalIter] using hz)
    obtain ⟨O,hO,hOp,hwO⟩ := mem_nhds_iff.mp hEq
    have hAES : ∀ᵐ z∂volume,z∈O→DifferentiableAt ℂ S z := by
      filter_upwards [hae] with z hz hzo
      exact hz.congr_of_eventuallyEq (Filter.eventually_of_mem (hOp.mem_nhds hzo) hO)
    have hWeak : WeakActualGradientOn S O := by
      intro φ hφ hcs hsub v
      exact qc_weakActualGradient hSqc φ hφ hcs (subset_univ _) v
    have hhol := holomorphicOn_of_weakGradient_ae_complex hOp hSqc.1.1.continuous.continuousOn hWeak hAES
    exact (hhol.differentiableAt (hOp.mem_nhds hwO)).congr_of_eventuallyEq hEq.symm
  intro w
  by_cases hw:w=w₀
  · subst w
    apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hGc.continuousAt).differentiableAt
    filter_upwards [self_mem_nhdsWithin (s:=({w₀}:Set ℂ)ᶜ) (a:=w₀)] with z hz
    exact hGhol z hz
  · exact hGhol w hw

end GeneralMultibrot.QCPowerInvariantHolomorphy
