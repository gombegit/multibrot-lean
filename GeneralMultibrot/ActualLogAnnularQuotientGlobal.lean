/-
Private general-degree Multibrot. Descend a genuine global
logarithmic cone homeomorphism commuting with unit imaginary
deck shifts to the actual punctured plane, and fill the origin.
No principal-log branch continuity assumption: every punctured
point uses an actual local analytic inverse of the exponential.
Uniform real displacement gives the exact Euclidean radial
comparability at the filled origin (and infinity).
-/
module
public import GeneralMultibrot.ActualLogCollarConeHomeomorph
public import GeneralMultibrot.ActualClosedAnnularQuotient
public import GeneralMultibrot.UnboundedPLYLinearize

@[expose] public section
open Set Filter Topology Metric Complex Function
noncomputable section
namespace GeneralMultibrot.ActualLogCollarCone
open GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.ActualClosedAnnularQuotient GeneralMultibrot.ActualAnalyticDiskRing
open GeneralMultibrot.UnboundedPLYLin (exists_local_inverse)
set_option maxHeartbeats 1200000

lemma equiv_deck_int {E:ℂ→ℂ} (hE:∀z,E (z+I)=E z+I) (z:ℂ) (n:ℤ):
    E (z+(n:ℂ)*I)=E z+(n:ℂ)*I := by
  have hn(w:ℂ)(k:ℕ):E (w+(k:ℂ)*I)=E w+(k:ℂ)*I:=by
    induction k with
    | zero=>simp
    | succ k ih=>
      rw [show w+((k+1:ℕ):ℂ)*I=(w+(k:ℂ)*I)+I by push_cast;ring,hE,ih]
      push_cast;ring
  cases n with
  | ofNat k=>exact_mod_cast hn z k
  | negSucc k=>
    have he:=hn (z+(Int.negSucc k:ℂ)*I) (k+1)
    rw [show z+(Int.negSucc k:ℂ)*I+((k+1:ℕ):ℂ)*I=z by push_cast;ring] at he
    push_cast at he ⊢
    linear_combination -he

lemma annular_period_int (z:ℂ)(n:ℤ):annularExp (z+(n:ℂ)*I)=annularExp z:=by
  have hn(w:ℂ)(k:ℕ):annularExp (w+(k:ℂ)*I)=annularExp w:=by
    induction k with
    | zero=>simp
    | succ k ih=>
      rw [show w+((k+1:ℕ):ℂ)*I=(w+(k:ℂ)*I)+I by push_cast;ring,
        annularExp_period,ih]
  cases n with
  | ofNat k=>exact_mod_cast hn z k
  | negSucc k=>
    have he:=hn (z+(Int.negSucc k:ℂ)*I) (k+1)
    rw [show z+(Int.negSucc k:ℂ)*I+((k+1:ℕ):ℂ)*I=z by push_cast;ring] at he
    exact he.symm

/-- Descended map defined by a representative logarithm,
with actual exact equality on every deck representative. -/
def descended (E:ℂ→ℂ) (w:ℂ):ℂ:=if w=0 then 0 else annularExp (E (normalizedLog w))
@[simp] lemma descended_zero (E:ℂ→ℂ):descended E 0=0:=ite_eq_left rfl

theorem descended_formula {E:ℂ→ℂ} (hE:∀z,E (z+I)=E z+I) (z:ℂ) :
    descended E (annularExp z)=annularExp (E z) := by
  have hn:annularExp z≠0:=Complex.exp_ne_zero _
  rw [descended,ite_eq_right hn]
  obtain ⟨n,he⟩:=annularExp_eq_imp_deck (annularExp_normalizedLog hn).symm
  rw [he,equiv_deck_int hE,annular_period_int]

/-- Uniform radial size estimate for the true descended map. -/
theorem descended_radial_bound {E:ℂ→ℂ}(hE:∀z,E (z+I)=E z+I)
    {B:ℝ}(hB:∀z,(E z).re≤z.re+B)(w:ℂ):
    ‖descended E w‖≤Real.exp (2*Real.pi*B)*‖w‖ := by
  by_cases hw:w=0
  · simp [hw]
  · let z:=normalizedLog w
    have he:annularExp z=w:=annularExp_normalizedLog hw
    rw [←he,descended_formula hE,annular_exp_norm,annular_exp_norm,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left (hB z) (show 0≤2*Real.pi by positivity)]

/-- The true entire annular quotient is continuous even through
the principal logarithm cut and the newly filled origin. -/
theorem descended_continuous {E:ℂ→ℂ}(hEc:Continuous E)(hE:∀z,E (z+I)=E z+I)
    {B:ℝ}(hB:∀z,(E z).re≤z.re+B):Continuous (descended E) := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw:w=0
  · subst w
    change Tendsto (descended E) (𝓝 0) (𝓝 (descended E 0))
    rw [descended_zero,tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun z=>norm_nonneg _) (descended_radial_bound hE hB) ?_
    simpa only [norm_zero,mul_zero] using (continuous_norm.tendsto (0:ℂ)).const_mul (Real.exp (2*Real.pi*B))
  · let z:=normalizedLog w
    have he:annularExp z=w:=annularExp_normalizedLog hw
    have hA:AnalyticAt ℂ annularExp z:=by
      unfold annularExp;fun_prop
    have hd:HasDerivAt annularExp (deriv annularExp z) z:=
      (annularExp_deriv z).differentiableAt.hasDerivAt
    obtain ⟨g,hg,hg0,_,_,hR⟩:=exists_local_inverse hA he hd (annularExp_deriv_ne z)
    have hC:ContinuousAt (annularExp∘E∘g) w:=(show Continuous annularExp by unfold annularExp;fun_prop).continuousAt.comp
      (hEc.continuousAt.comp hg.continuousAt)
    have hEq:descended E=ᶠ[𝓝 w] (annularExp∘E∘g):=hR.mono fun v hv=>by
      change descended E v=annularExp (E (g v))
      exact (congrArg (descended E) hv.symm).trans (descended_formula hE (g v))
    exact hC.congr_of_eventuallyEq hEq

/-- Actual global QC candidate topology: the filled descent of
a true logarithmic homeomorphism commuting with the deck group
is a genuine physical plane homeomorphism. The origin belongs
to its filled cone, and both inverse radial bounds hold. -/
theorem actual_global_annular_homeomorph (E:ℂ≃ₜℂ)
    (hE:∀z,E (z+I)=E z+I) {B:ℝ}
    (hB:∀z,|(E z).re-z.re|≤B):
    ∃ Ω:ℂ≃ₜℂ,(∀z,Ω (annularExp z)=annularExp (E z))∧Ω 0=0 := by
  have hEinv:∀z,E.symm (z+I)=E.symm z+I:=by
    intro z;apply E.injective
    rw [E.apply_symm_apply,hE,E.apply_symm_apply]
  have hBinv:∀z,|(E.symm z).re-z.re|≤B:=by
    intro z
    have he:=hB (E.symm z)
    rw [E.apply_symm_apply,abs_sub_comm] at he
    exact he
  let G:=descended E
  let H:=descended E.symm
  have hG:Continuous G:=descended_continuous E.continuous hE
    (fun z=>by linarith [le_abs_self ((E z).re-z.re),hB z])
  have hH:Continuous H:=descended_continuous E.symm.continuous hEinv
    (fun z=>by linarith [le_abs_self ((E.symm z).re-z.re),hBinv z])
  have hHG:LeftInverse H G:=by
    intro w
    by_cases hw:w=0
    · simp [hw,G,H]
    let z:=normalizedLog w
    have he:annularExp z=w:=annularExp_normalizedLog hw
    rw [←he]
    change descended E.symm (descended E (annularExp z))=annularExp z
    rw [descended_formula hE,descended_formula hEinv,E.symm_apply_apply]
  have hGH:RightInverse H G:=by
    intro w
    by_cases hw:w=0
    · simp [hw,G,H]
    let z:=normalizedLog w
    have he:annularExp z=w:=annularExp_normalizedLog hw
    rw [←he]
    change descended E (descended E.symm (annularExp z))=annularExp z
    rw [descended_formula hEinv,descended_formula hE,E.apply_symm_apply]
  exact ⟨⟨⟨G,H,hHG,hGH⟩,hG,hH⟩,descended_formula hE,descended_zero _⟩

/-- The actual log-cone extension has a uniform displacement bound:
restrict the compact true collar to one marked integer turn,
then real-part invariance and the radial cones give the global
bound needed for the physical plane filling. -/
theorem LogCollar.extend_real_displacement_bounded {a b:ℝ}{F:ℂ→ℂ}(C:LogCollar a b F):
    ∃ B≥0,∀z,|(extend a b F z).re-z.re|≤B := by
  let K: Set ℂ:= (fun p:ℝ×ℝ=>pt p.1 p.2) '' (Icc a b×ˢIcc (0:ℝ) 1)
  have hK:IsCompact K:=(isCompact_Icc.prod isCompact_Icc).image pt_continuous
  let H:=extend a b F
  have hc:Continuous (fun z:ℂ=>|(H z).re-z.re|):=
    ((continuous_re.comp C.extend_continuous).sub continuous_re).abs
  obtain ⟨B,hB⟩:=(hK.image hc).bddAbove
  refine ⟨max B 0,le_max_right _ _,fun z=>?_⟩
  let s:=clamp a b z.re
  let n:ℤ:=⌊z.im⌋
  let t:=z.im-(n:ℝ)
  have ht:t∈Icc (0:ℝ) 1:=⟨sub_nonneg.mpr (Int.floor_le _),by change Int.fract z.im≤1;exact (Int.fract_lt_one _).le⟩
  have hs:s∈Icc a b:=clamp_mem C.hab.le _
  have hp:pt s t∈K:=⟨(s,t),⟨hs,ht⟩,rfl⟩
  have he:H (pt s t+(n:ℂ)*I)=H (pt s t)+(n:ℂ)*I:=equiv_deck_int C.extend_period _ _
  have htEq:pt s t+(n:ℂ)*I=pt s z.im:=by dsimp [t];unfold pt;push_cast;ring
  rw [htEq] at he
  have hReal:(H (pt s z.im)).re=(H (pt s t)).re:=by rw [he];simp
  have hCone:(H z).re-z.re=(H (pt s z.im)).re-s:=by
    change (extend a b F z).re-z.re=(extend a b F (pt s z.im)).re-s
    rw [←pt_self z,C.extend_re,C.extend_re]
    simp only [pt_re,pt_im,clamp_eq hs,sub_self,add_zero]
    dsimp [s];ring
  rw [hCone,hReal]
  simpa only [pt_re] using (hB (mem_image_of_mem _ hp)).trans (le_max_left B (0:ℝ))

/-- The actual physical global filled homeomorphism agrees
with the original true holomorphic log collar on the entire
closed round annular band. -/
theorem LogCollar.actual_physical_log_cone_homeomorph {a b:ℝ}{F:ℂ→ℂ}(C:LogCollar a b F):
    ∃ Ω:ℂ≃ₜℂ,Ω 0=0∧∀ z,z.re∈Icc a b→Ω (annularExp z)=annularExp (F z) := by
  obtain ⟨E,hE⟩:=C.actual_global_log_collar_homeomorph
  obtain ⟨B,_,hB⟩:=C.extend_real_displacement_bounded
  have hPer(z:ℂ):E (z+I)=E z+I:=by simp only [hE,C.extend_period]
  obtain ⟨Ω,hΩ,hΩ0⟩:=actual_global_annular_homeomorph E hPer (fun z=>by rw [hE];exact hB z)
  refine ⟨Ω,hΩ0,fun z hz=>?_⟩
  rw [hΩ,hE,C.extend_eq hz]

end GeneralMultibrot.ActualLogCollarCone
