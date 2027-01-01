/- Independent actual linear and finite composition QR calculus.
Existing proof source reconstructed from the prior degree-neutral lane;
the genuinely dynamical visit count is in the consuming PseudoQR module.
No near-class correction or analytic QC theorem is needed here. -/
module
public import GeneralMultibrot.PolynomialCovering
public import GeneralMultibrot.ConformalMetricTransfer
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot
namespace GeneralMultibrot.ActualPrimitivePseudoQR
set_option maxHeartbeats 3600000
set_option Elab.async false
def QR (κ : ℝ) (A : ℂ →L[ℝ] ℂ) : Prop := ‖A‖ ^ 2 ≤ κ * A.det
lemma det_eq (A : ℂ →L[ℝ] ℂ) : A.det = (A 1).re * (A I).im - (A I).re * (A 1).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
lemma QR.comp {κ κ' : ℝ} {A B : ℂ →L[ℝ] ℂ} (hA : QR κ A) (hB : QR κ' B) : QR (κ * κ') (A.comp B) := by
  unfold QR at *
  have h1 : (A.comp B).det = A.det * B.det := by simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  calc ‖A.comp B‖ ^ 2 ≤ (‖A‖ * ‖B‖) ^ 2 := by gcongr; exact A.opNorm_comp_le B
    _ = ‖A‖ ^ 2 * ‖B‖ ^ 2 := by ring
    _ ≤ (κ * A.det) * (κ' * B.det) := mul_le_mul hA hB (by positivity) ((sq_nonneg _).trans hA)
    _ = _ := by rw [h1]; ring
lemma QR.mono {κ κ' : ℝ} {A : ℂ →L[ℝ] ℂ} (h : QR κ A) (h0 : 0 < κ) (hκ : κ ≤ κ') : QR κ' A := by
  unfold QR at *
  have h1 : 0 ≤ A.det := by by_contra! h2;have := (sq_nonneg _).trans h;nlinarith
  exact h.trans (by gcongr)
lemma QR_one : QR 1 (ContinuousLinearMap.id ℝ ℂ) := by
  unfold QR
  rw [det_eq]
  have : ‖ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  simp only [ContinuousLinearMap.coe_id', id, one_re, I_im, I_re, one_im]
  nlinarith [norm_nonneg (ContinuousLinearMap.id ℝ ℂ)]
lemma QR_holo {A : ℂ →L[ℝ] ℂ} {a : ℂ} (hA : ∀ v, A v = a * v) : QR 1 A := by
  unfold QR
  rw [det_eq, hA, hA]
  have : ‖A‖ ≤ ‖a‖ := A.opNorm_le_bound (norm_nonneg _) fun v => by rw [hA, norm_mul]
  have h2 : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h3 : ‖A‖ ^ 2 ≤ ‖a‖ ^ 2 := by gcongr
  simp; nlinarith
lemma QR_near {A : ℂ →L[ℝ] ℂ} {e : ℝ} (he : e < 1 / 2) (hA : ‖A - ContinuousLinearMap.id ℝ ℂ‖ ≤ e) : QR ((1 + e) ^ 2 / (1 - 2 * e)) A := by
  unfold QR
  have he0 : 0 ≤ e := (norm_nonneg _).trans hA
  have h1 : ‖A‖ ≤ 1 + e := by
    have := norm_add_le (A - ContinuousLinearMap.id ℝ ℂ) (ContinuousLinearMap.id ℝ ℂ)
    rw [sub_add_cancel] at this
    linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℂ)]
  have hp : ‖A 1 - 1‖ ≤ e := by
    have := (A - ContinuousLinearMap.id ℝ ℂ).le_opNorm 1
    simp at this; linarith
  have hq : ‖A I - I‖ ≤ e := by
    have := (A - ContinuousLinearMap.id ℝ ℂ).le_opNorm I
    simp at this; linarith
  have b1 := abs_le.1 ((Complex.abs_re_le_norm _).trans hp)
  have b2 := abs_le.1 ((Complex.abs_im_le_norm _).trans hp)
  have b3 := abs_le.1 ((Complex.abs_re_le_norm _).trans hq)
  have b4 := abs_le.1 ((Complex.abs_im_le_norm _).trans hq)
  simp at b1 b2 b3 b4
  have hdet : 1 - 2 * e ≤ A.det := by
    rw [det_eq]
    have c1 : (1 - e) * (1 - e) ≤ (A 1).re * (A I).im := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have c2 : (A I).re * (A 1).im ≤ e * e := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (abs_le.2 b3) (abs_le.2 b2) (abs_nonneg _) he0
    nlinarith
  have h2 : 0 < 1 - 2 * e := by linarith
  calc ‖A‖ ^ 2 ≤ (1 + e) ^ 2 := by gcongr
    _ = (1 + e) ^ 2 / (1 - 2 * e) * (1 - 2 * e) := (div_mul_cancel₀ _ h2.ne').symm
    _ ≤ _ := by gcongr

theorem actual_qr_visit_product {d:ℕ}{c:ℂ}{φ:ℂ→ℂ}{κ:ℝ}(hφ:Differentiable ℝ φ)
    (hq:∀w,QR κ (fderiv ℝ φ w)){C:Set ℂ}
    (hOff:∀w∉C,fderiv ℝ φ w=ContinuousLinearMap.id ℝ ℂ)(z:ℂ)(n:ℕ):
    let F:=criticalIter d c∘φ
    (open Classical in QR (κ^((Finset.range n).filter (fun i=>F^[i] z∈C)).card) (fderiv ℝ (F^[n]) z)):=by
  classical
  let f:=criticalIter d c
  let F:ℂ→ℂ:=f∘φ
  have hf:Differentiable ℂ f:=by change Differentiable ℂ (criticalIter d c);unfold criticalIter;fun_prop
  have hFd:Differentiable ℝ F:=(hf.restrictScalars ℝ).comp hφ
  change QR (κ^((Finset.range n).filter (fun i=>F^[i] z∈C)).card) (fderiv ℝ (F^[n]) z)
  induction n with
  | zero=>simp only[Finset.range_zero,Finset.filter_empty,Finset.card_empty,pow_zero,iterate_zero,fderiv_id];exact QR_one
  | succ n ih=>
    have hD:fderiv ℝ (F^[n+1]) z=((fderiv ℝ f (φ (F^[n] z))).comp (fderiv ℝ φ (F^[n] z))).comp (fderiv ℝ (F^[n]) z):=by
      rw[iterate_succ',fderiv_comp z (hFd _) (hFd.iterate _ _)]
      congr 1
      exact fderiv_comp _ (hf.restrictScalars ℝ _) (hφ _)
    have hH:QR 1 (fderiv ℝ f (φ (F^[n] z))):=by
      refine QR_holo (a:=deriv f (φ (F^[n] z))) fun v=>?_
      rw[((hf _).hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
      simp[mul_comm]
    rw[hD,Finset.range_add_one,Finset.filter_insert]
    by_cases h:F^[n] z∈C
    · rw[ite_eq_left h,Finset.card_insert_of_notMem (by simp),pow_succ']
      have hh:=(hH.comp (hq (F^[n] z))).comp ih
      rwa[one_mul] at hh
    · rw[ite_eq_right h]
      have hh:=(hH.comp (hOff _ h ▸ QR_one)).comp ih
      rwa[one_mul,one_mul] at hh

end GeneralMultibrot.ActualPrimitivePseudoQR
