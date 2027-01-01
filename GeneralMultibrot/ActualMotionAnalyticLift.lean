/- Adapted from Kaarel Kurik, MLC/RingDD.lean §2 and BersRB.lean §1, Apache-2.0, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296. License: ported/LICENSE-Kurik-Apache-2.0. Sharp analytic inequality for unrestricted actual motion and its true local conformal lifts. -/
module
public import GeneralMultibrot.ActualMotionConformalQC
@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal ComplexConjugate
namespace GeneralMultibrot.ActualMotionBersDifferential
open GeneralMultibrot.ActualMetricQCCore
open GeneralMultibrot.Slod
open GeneralMultibrot.ElementarySchottkyConsequences (Schottky)
set_option maxHeartbeats 3000000
/-- the analytic inequality with the constant `κ` -/
def An (κ : ℝ) (h : ℂ → ℂ) : Prop := ∀ᵐ z : ℂ, DifferentiableAt ℝ h z ∧ ∀ v : ℂ, ‖fderiv ℝ h z v‖ ^ 2 ≤ κ * |(fderiv ℝ h z).det| * ‖v‖ ^ 2

lemma det_wir (a b : ℂ) : (wir a b).det = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
  have h : (wir a b).det = (LinearMap.toMatrix basisOneI basisOneI (wir a b : ℂ →ₗ[ℝ] ℂ)).det := (LinearMap.det_toMatrix basisOneI _).symm
  rw [h, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, coe_basisOneI, coe_basisOneI_repr, ContinuousLinearMap.coe_coe, wir_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, conj_I]
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp; ring

/-! ## 2. Lifts of `h` to conformal coordinates -/

/-- `Φ` is a lift of `h` for the locally injective holomorphic maps `q`, `q'` -/
structure Lift (h : ℂ → ℂ) (N W : Set ℂ) (q q' Φ : ℂ → ℂ) : Prop where
  oN : IsOpen N
  oW : IsOpen W
  q_diff : DifferentiableOn ℂ q N
  q_ne : ∀ z ∈ N, deriv q z ≠ 0
  q'_diff : DifferentiableOn ℂ q' W
  q'_ne : ∀ z ∈ W, deriv q' z ≠ 0
  cont : ContinuousOn Φ N
  maps : MapsTo Φ N W
  eq : ∀ z ∈ N, q' (Φ z) = h (q z)

lemma inj_near {f : ℂ → ℂ} {N : Set ℂ} (hN : IsOpen N) (hf : DifferentiableOn ℂ f N) {z : ℂ} (hz : z ∈ N) (h0 : deriv f z ≠ 0) : ∃ ε > 0, ball z ε ⊆ N ∧ InjOn f (ball z ε) := by
  have h1 := (hf.analyticAt (hN.mem_nhds hz)).hasStrictDerivAt
  have h2 := (h1.hasStrictFDerivAt_equiv h0).eventually_left_inverse
  obtain ⟨ε, hε, h3⟩ := Metric.mem_nhds_iff.1 (inter_mem h2 (hN.mem_nhds hz))
  exact ⟨ε, hε, fun w hw => (h3 hw).2, fun x hx y hy hxy => by
    have hx := (h3 hx).1; have hy := (h3 hy).1
    rw [mem_ofPred_eq] at hx hy; rw [← hx, hxy]; exact hy⟩

namespace Lift
variable {h : ℂ ≃ₜ ℂ} {N W : Set ℂ} {q q' Φ : ℂ → ℂ}

/-- a lift of a weakly quasisymmetric map is metrically quasiconformal -/
lemma mqc (l : Lift h N W q q' Φ) (hi : InjOn Φ N) {S : ℝ} (hS : 0 ≤ S) (hq : WQ h S) : MQc N Φ (2 * S) where
  isOpen := l.oN
  cont := l.cont
  inj := hi
  met := fun z hz => by
    obtain ⟨ε', hε', w1, w2⟩ := inj_near l.oW l.q'_diff (l.maps hz) (l.q'_ne _ (l.maps hz))
    obtain ⟨ε, hε, n1, n2⟩ := inj_near l.oN l.q_diff hz (l.q_ne z hz)
    have h1 : ∀ᶠ w in 𝓝 z, Φ w ∈ ball (Φ z) ε' := (l.cont.continuousAt (l.oN.mem_nhds hz)).eventually_mem (ball_mem_nhds _ hε')
    obtain ⟨ε₂, hε₂, h2⟩ := Metric.mem_nhds_iff.1 h1
    set B := ball z (min ε ε₂)
    have b1 : B ⊆ ball z ε := ball_subset_ball (min_le_left _ _)
    have b2 : ∀ w ∈ B, Φ w ∈ ball (Φ z) ε' := fun w hw => h2 (ball_subset_ball (min_le_right _ _) hw)
    have hWo : IsOpen (q' '' ball (Φ z) ε') := IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) isOpen_ball (l.q'_diff.mono w1).continuousOn w2 rfl
    obtain ⟨i1, i2⟩ := GeneralMultibrot.CanonicalQuadCore.inv_holo isOpen_ball (l.q'_diff.mono w1) w2
    have h3 := comp_mqc h.continuous h.injective hq hS (isOpen_ball (x := z) (ε := min ε ε₂)) hWo (l.q_diff.mono (b1.trans n1)) (n2.mono b1) i2
      (fun p hp r hr heq => by rw [← (i1 p hp).2, ← (i1 r hr).2, heq]) fun w hw => ⟨Φ w, b2 w hw, l.eq w (n1 (b1 hw))⟩
    have h4 : ∀ w ∈ B, invFunOn q' (ball (Φ z) ε') (h (q w)) = Φ w := fun w hw => by
      rw [← l.eq w (n1 (b1 hw))]; exact w2.leftInvOn_invFunOn (b2 w hw)
    have hzB : z ∈ B := mem_ball_self (by positivity)
    filter_upwards [h3.met z hzB, Ioo_mem_nhdsGT (show 0 < min ε ε₂ by positivity)] with r hr hr2 a b ha hb
    have := hr a b ha hb
    simp only at this
    rwa [h4 z hzB, h4 a (mem_ball.2 (by rw [ha]; exact hr2.2)), h4 b (mem_ball.2 (by rw [hb]; exact hr2.2))] at this

/-- the analytic inequality for a lift -/
lemma an (l : Lift h N W q q' Φ) {κ : ℝ} (hA : An κ h) : ∀ᵐ z : ℂ, z ∈ N → DifferentiableAt ℝ Φ z ∧ ‖fderiv ℝ Φ z 1‖ ^ 2 ≤ κ * |(fderiv ℝ Φ z).det| := by
  -- the points over the exceptional set
  set Z := {z : ℂ | ¬ (DifferentiableAt ℝ h z ∧ ∀ v : ℂ, ‖fderiv ℝ h z v‖ ^ 2 ≤ κ * |(fderiv ℝ h z).det| * ‖v‖ ^ 2)}
  have hZ : volume Z = 0 := ae_iff.1 hA
  have h1 : volume {z | z ∈ N ∧ q z ∈ Z} = 0 := by
    refine measure_null_of_locally_null _ fun z hz => ?_
    obtain ⟨ε, hε, n1, n2⟩ := inj_near l.oN l.q_diff hz.1 (l.q_ne z hz.1)
    refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds z hε), ?_⟩
    obtain ⟨i1, i2⟩ := GeneralMultibrot.CanonicalQuadCore.inv_holo isOpen_ball (l.q_diff.mono n1) n2
    refine measure_mono_null (fun w hw => ?_) (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ((i2.restrictScalars ℝ).mono (inter_subset_right (s := Z))) (measure_mono_null inter_subset_left hZ))
    exact ⟨q w, ⟨hw.1.2, mem_image_of_mem q hw.2⟩, n2.leftInvOn_invFunOn hw.2⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with z hz hzN
  have h2 : DifferentiableAt ℝ h (q z) ∧ ∀ v : ℂ, ‖fderiv ℝ h (q z) v‖ ^ 2 ≤ κ * |(fderiv ℝ h (q z)).det| * ‖v‖ ^ 2 := by
    by_contra hcon; exact hz ⟨hzN, hcon⟩
  obtain ⟨hd, hv⟩ := h2
  have k1 := (l.q_diff.differentiableAt (l.oN.mem_nhds hzN)).hasDerivAt
  have k2 := (l.q'_diff.analyticAt (l.oW.mem_nhds (l.maps hzN))).hasStrictDerivAt
  have h0 := l.q'_ne _ (l.maps hzN)
  have k3 := (k2.to_localInverse h0).hasDerivAt
  have k4 := (k2.hasStrictFDerivAt_equiv h0).eventually_left_inverse
  have k5 := (l.cont.continuousAt (l.oN.mem_nhds hzN)).eventually k4
  set d := deriv q z
  set p := (deriv q' (Φ z))⁻¹
  set P := k2.localInverse q' _ _ h0
  rw [l.eq z hzN] at k3
  have hw : ∀ c : ℂ, ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ) = wir c 0 := fun c => by ext v; simp [wir_apply, mul_comm]
  have k6 : HasFDerivAt Φ ((wir p 0).comp ((fderiv ℝ h (q z)).comp (wir d 0))) z := by
    have k7 := (k3.hasFDerivAt.restrictScalars ℝ).comp z (hd.hasFDerivAt.comp z (k1.hasFDerivAt.restrictScalars ℝ))
    rw [hw, hw] at k7
    refine k7.congr_of_eventuallyEq ?_
    filter_upwards [k5, l.oN.mem_nhds hzN] with w w1 w2
    change P (q' (Φ w)) = Φ w at w1
    change Φ w = P (h (q w))
    rw [← l.eq w w2, w1]
  refine ⟨k6.differentiableAt, ?_⟩
  have e1 : ((wir p 0).comp ((fderiv ℝ h (q z)).comp (wir d 0))).det = ‖p‖ ^ 2 * ((fderiv ℝ h (q z)).det * ‖d‖ ^ 2) := by
    have a1 : (wir p 0).det = ‖p‖ ^ 2 := by rw [det_wir]; simp
    have a2 : (wir d 0).det = ‖d‖ ^ 2 := by rw [det_wir]; simp
    rw [← a1, ← a2]
    exact (LinearMap.det_comp _ _).trans (congrArg _ (LinearMap.det_comp _ _))
  have e2 : ((wir p 0).comp ((fderiv ℝ h (q z)).comp (wir d 0))) 1 = p * fderiv ℝ h (q z) d := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, wir_apply, wir_apply]; simp
  rw [k6.fderiv, e1, e2, norm_mul, mul_pow, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖p‖ ^ 2), abs_of_nonneg (by positivity : 0 ≤ ‖d‖ ^ 2)]
  calc ‖p‖ ^ 2 * ‖fderiv ℝ h (q z) d‖ ^ 2 ≤ ‖p‖ ^ 2 * (κ * |(fderiv ℝ h (q z)).det| * ‖d‖ ^ 2) := by gcongr; exact hv d
    _ = _ := by ring

end Lift


/-- Sharp derivative bound from the Bers--Royden theorem at times of norm at most one half. -/
theorem motion_an_three (M : Motion) {s : ℂ} (hs : ‖s‖ ≤ 1/2) : An 3 (M.H s) := by
  have hM : IsMot univ (fun s z => M.H s z) := ⟨fun z _ => M.start z, fun z _ => M.hol z, fun s hs _ _ _ _ he => (M.H s).injective he⟩
  have hsD : s ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by linarith)
  filter_upwards [bers_royden GeneralMultibrot.ElementarySchottkyConsequences.schottky hM (fun t _ => (M.H t).surjective)] with z hz
  obtain ⟨a,b,_,_,_,_,hab⟩ := hz
  obtain ⟨ha,hb,hd⟩ := hab s hsD
  have hb' : ‖b s‖ ≤ 1/2 * ‖a s‖ := hb.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  refine ⟨hd.differentiableAt, fun v => ?_⟩
  have ha0 := norm_nonneg (a s)
  have hb0 := norm_nonneg (b s)
  have hdet : 0 ≤ ‖a s‖^2 - ‖b s‖^2 := by nlinarith
  have hAB : (‖a s‖ + ‖b s‖)^2 ≤ 3*(‖a s‖^2-‖b s‖^2) := by
    nlinarith [mul_nonneg (show 0 ≤ ‖a s‖-2*‖b s‖ by linarith) (show 0 ≤ 2*(‖a s‖+‖b s‖) by positivity)]
  rw [hd.fderiv,det_wir,abs_of_nonneg hdet]
  calc
    ‖wir (a s) (b s) v‖ ^ 2 ≤ ((‖a s‖+‖b s‖)*‖v‖)^2 := by
      gcongr
      rw [wir_apply,add_mul]
      exact (norm_add_le _ _).trans_eq (by simp [norm_mul,RCLike.norm_conj])
    _ = (‖a s‖+‖b s‖)^2*‖v‖^2 := by ring
    _ ≤ _ := by gcongr

/-- Uniform weak quasisymmetry, at relative radius at most two. -/
theorem motion_wq (M : Motion) {s : ℂ} (hs : ‖s‖ ≤ 1/2) : ∃ S, 0≤S ∧ WQ (M.H s) S := by
  have hM : IsMot univ (fun s z => M.H s z) := ⟨fun z _ => M.start z, fun z _ => M.hol z, fun s hs _ _ _ _ he => (M.H s).injective he⟩
  obtain ⟨S,hS,hW⟩ := IsMot.qs GeneralMultibrot.ElementarySchottkyConsequences.schottky 2 (show (1/2:ℝ)<1 by norm_num)
  refine ⟨S,by linarith,?_⟩
  intro a b z hb hab
  exact hW univ (fun s z => M.H s z) hM a trivial b trivial z trivial hb hab s hs

end GeneralMultibrot.ActualMotionBersDifferential
