/- The actual signed original-core strip comparison gives a
degree-periodic real QR parametrization of its true physical
source. Negative signed deck is handled by the SAME positive
absolute degree, not by an assumed positive mark. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoOriginalEndModels
public import GeneralMultibrot.CanonicalActualPeripheralFiberCount
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped ENNReal
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualPrimitivePseudoQR GeneralMultibrot.ActualPrimitiveSmoothPseudoDerivatives
open GeneralMultibrot.ActualPrimitivePseudoOriginalEndModels
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip
namespace GeneralMultibrot.ActualPrimitivePseudoEndMetricChart
set_option autoImplicit false
set_option maxHeartbeats 3400000

theorem actual_mutual_real_inverse_gradient {T R:ℂ→ℂ}{h k Λ:ℝ}
    (Td:ContDiffOn ℝ 1 T (S h))(Rd:ContDiffOn ℝ 1 R (S k))
    (Rm:MapsTo R (S k) (S h))(hTR:∀z∈S k,T (R z)=z)
    (hRQR:∀z∈S k,QR Λ (fderiv ℝ R z)):
    ∀z∈S k,∃E:ℂ≃L[ℝ]ℂ,HasFDerivAt R (E:ℂ→L[ℝ]ℂ) z∧QR Λ (E:ℂ→L[ℝ]ℂ):=by
  intro z hz
  have hR:HasFDerivAt R (fderiv ℝ R z) z:=(Rd.differentiableOn (by norm_num)).differentiableAt ((isOpen_S k).mem_nhds hz) |>.hasFDerivAt
  have hT:HasFDerivAt T (fderiv ℝ T (R z)) (R z):=(Td.differentiableOn (by norm_num)).differentiableAt ((isOpen_S h).mem_nhds (Rm hz)) |>.hasFDerivAt
  have hEq:T∘R=ᶠ[𝓝 z]id:=Filter.eventually_of_mem ((isOpen_S k).mem_nhds hz) hTR
  have hD: (fderiv ℝ T (R z)).comp (fderiv ℝ R z)=ContinuousLinearMap.id ℝ ℂ:=
    ((hT.comp z hR).congr_of_eventuallyEq hEq.symm).unique (hasFDerivAt_id z (𝕜:=ℝ))
  have hi:Injective (fderiv ℝ R z):=by
    intro a b he
    have h:=congrArg (fun w:ℂ=>fderiv ℝ T (R z) w) he
    change ((fderiv ℝ T (R z)).comp (fderiv ℝ R z)) a=((fderiv ℝ T (R z)).comp (fderiv ℝ R z)) b at h
    rw[hD] at h
    exact h
  obtain ⟨E,hE⟩:=actual_injective_real_plane_equiv (fderiv ℝ R z) hi
  exact ⟨E,hE.symm ▸ hR,hE.symm ▸ hRQR z hz⟩

variable {X K:Set ℂ}{Q F:ℂ→ℂ}{k Λ:ℝ}{m:ℕ}(E:PseudoEndModel X K Q F k Λ m)
def physicalEndMap (z:ℂ):ℂ:=E.P (E.R ((k:ℂ)*z))

theorem actual_pseudo_end_metric_chart (hk:0<k):
    ContDiffOn ℝ 1 (physicalEndMap E) (S 1)∧
    (∀z∈S 1,∃A:ℂ≃L[ℝ]ℂ,HasFDerivAt (physicalEndMap E) (A:ℂ→L[ℝ]ℂ) z∧QR Λ (A:ℂ→L[ℝ]ℂ))∧
    ∀z∈S 1,∀n:ℤ,(physicalEndMap E) (z+(n:ℂ)*(((m:ℝ)*(1/k)):ℂ))=(physicalEndMap E) z:=by
  let J:ℂ→ℂ:=fun z=>(k:ℂ)*z
  have hJ:MapsTo J (S 1) (S k):=by
    intro z hz
    change 0<(J z).im∧(J z).im<k
    have he:(J z).im=k*z.im:=by simp[J,Complex.mul_im]
    rw[he];exact ⟨mul_pos hk hz.1,by nlinarith[hz.2]⟩
  have hJC:ContDiff ℝ 1 J:=by unfold J;fun_prop
  have hPa:AnalyticOnNhd ℝ E.P (S E.h):=(E.source.af.diff.analyticOnNhd (isOpen_S E.h)).restrictScalars
  have hPC:ContDiffOn ℝ 1 E.P (S E.h):=hPa.contDiffOn_of_completeSpace
  refine ⟨hPC.comp (E.Rd.comp hJC.contDiffOn hJ) (E.Rm.comp hJ),?_,?_⟩
  · intro z hz
    have hD:DifferentiableAt ℂ J z:=by unfold J;fun_prop
    have hJD:deriv J z=(k:ℂ):=by simp[J]
    obtain ⟨A,hA,hAQ⟩:=actual_holomorphic_real_QR_equiv hD (by rw[hJD];exact_mod_cast hk.ne')
    obtain ⟨B,hB,hBQ⟩:=actual_mutual_real_inverse_gradient E.Td E.Rd E.Rm E.TR E.RQR (J z) (hJ hz)
    obtain ⟨C,hC,hCQ⟩:=actual_holomorphic_real_QR_equiv
      (E.source.af.diff.differentiableAt ((isOpen_S E.h).mem_nhds (E.Rm (hJ hz))))
      (E.source.af.deriv_ne _ (E.Rm (hJ hz)))
    refine ⟨(A.trans B).trans C,?_,?_⟩
    · have hComp:=hC.comp z (hB.comp z hA)
      convert hComp using 1 <;> ext v <;> rfl
    · change QR Λ ((C:ℂ→L[ℝ]ℂ).comp ((B:ℂ→L[ℝ]ℂ).comp (A:ℂ→L[ℝ]ℂ)))
      simpa using hCQ.comp (hBQ.comp hAQ)
  · intro z hz n
    have he:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
    have hEq:J (z+(n:ℂ)*(((m:ℝ)*(1/k)):ℂ))=J z+(n:ℂ)*(m:ℂ):=by
      dsimp[J];push_cast;field_simp <;> ring
    have hLift:=actual_peripheral_lift_int_shift E.deck
    let w:=E.R (J z)
    have hw:w∈S E.h:=E.Rm (hJ hz)
    have hT:E.T w=J z:=E.TR _ (hJ hz)
    have hPeriod:∃j:ℤ,(j:ℂ)*(E.e:ℂ)=(n:ℂ)*(m:ℂ):=by
      rcases E.degree with h|h
      · exact ⟨n,by rw[h];push_cast;rfl⟩
      · exact ⟨-n,by rw[h];push_cast;ring⟩
    obtain ⟨j,hj⟩:=hPeriod
    have hMem:w+(j:ℂ)∈S E.h:=add_mem hw j
    have hTE:E.T (w+(j:ℂ))=J z+(n:ℂ)*(m:ℂ):=by rw[hLift _ hw j,hT,hj]
    change E.P (E.R (J (z+(n:ℂ)*(((m:ℝ)*(1/k)):ℂ))))=E.P w
    rw[hEq,←hTE,E.RT _ hMem,E.source.af.per hw j]

/-- Each shifted genuine inverse sheet has the same exact C¹ and QR
bounds, without multiplying its physical selected-class energy by
any covering degree. -/
theorem actual_pseudo_shifted_inverse_chart (j:ℤ):
    let G:ℂ→ℂ:=fun w=>E.P (E.R (w+j))
    ContDiffOn ℝ 1 G (S k)∧
      ∀z∈S k,∃A:ℂ≃L[ℝ]ℂ,HasFDerivAt G (A:ℂ→L[ℝ]ℂ) z∧QR Λ (A:ℂ→L[ℝ]ℂ):=by
  let J:ℂ→ℂ:=fun z=>z+(j:ℂ)
  have hJ:MapsTo J (S k) (S k):=fun z hz=>add_mem hz j
  have hJC:ContDiff ℝ 1 J:=by unfold J;fun_prop
  have hPa:AnalyticOnNhd ℝ E.P (S E.h):=(E.source.af.diff.analyticOnNhd (isOpen_S E.h)).restrictScalars
  have hPC:ContDiffOn ℝ 1 E.P (S E.h):=hPa.contDiffOn_of_completeSpace
  refine ⟨hPC.comp (E.Rd.comp hJC.contDiffOn hJ) (E.Rm.comp hJ),?_⟩
  intro z hz
  have hD:DifferentiableAt ℂ J z:=by unfold J;fun_prop
  have hJD:deriv J z=1:=by simp[J]
  obtain ⟨A,hA,hAQ⟩:=actual_holomorphic_real_QR_equiv hD (by rw[hJD];exact one_ne_zero)
  obtain ⟨B,hB,hBQ⟩:=actual_mutual_real_inverse_gradient E.Td E.Rd E.Rm E.TR E.RQR (J z) (hJ hz)
  obtain ⟨C,hC,hCQ⟩:=actual_holomorphic_real_QR_equiv
    (E.source.af.diff.differentiableAt ((isOpen_S E.h).mem_nhds (E.Rm (hJ hz))))
    (E.source.af.deriv_ne _ (E.Rm (hJ hz)))
  refine ⟨(A.trans B).trans C,?_,?_⟩
  · have hComp:=hC.comp z (hB.comp z hA)
    convert hComp using 1 <;> ext v <;> rfl
  · change QR Λ ((C:ℂ→L[ℝ]ℂ).comp ((B:ℂ→L[ℝ]ℂ).comp (A:ℂ→L[ℝ]ℂ)))
    simpa using hCQ.comp (hBQ.comp hAQ)

end GeneralMultibrot.ActualPrimitivePseudoEndMetricChart
