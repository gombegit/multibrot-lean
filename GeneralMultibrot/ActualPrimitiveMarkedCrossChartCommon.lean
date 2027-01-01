/- Independent genuine physical returns at the same parameter/model
label have the same actual normalized core. Their separate chart
domains need not coincide: their actual intersection is a genuine
common bounded room, and a single analytic normalized polynomial
Banach family on a common large disk restricts to both old families
without changing coefficients. -/
module
public import GeneralMultibrot.ActualPrimitiveNormalizedMarkedSameCore
public import GeneralMultibrot.ActualPrimitiveOriginalBanachFamily
public import GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
public import GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
public import GeneralMultibrot.ActualPrimitiveCrossChartNarrowCap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveNormalizedMarkedSameCore
open GeneralMultibrot.ActualPrimitiveOriginalBanachFamily
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveCrossChartNarrowCap
namespace GeneralMultibrot.ActualPrimitiveMarkedCrossChartCommon
set_option maxHeartbeats 3500000

/-- The literal restrictions of two identical normalized polynomial
families are equal as actual Banach-space elements, not just germs. -/
theorem actual_original_tan_restriction_eq {d:ℕ}{V Z:Set ℂ}(hV:V⊆Z)
    {q:Tan d Z}{v:Tan d V}{f:ℂ→ℂ}
    (hq:EqOn (fn q) f (closure Z))
    (hv:EqOn (fn v) f (closure V)):
    tanRestrict hV q=v:=by
  apply Subtype.ext
  ext z
  have hz:=z.property
  have he:fn (tanRestrict hV q) z=fn v z:=by
    rw [fn_tanRestrict_eq hV q hz,hq (closure_mono hV hz),hv hz]
  rw [fn_of _ hz,fn_of _ hz] at he
  exact add_right_cancel he

/-- Choose a common actual bounded disk and an actual common
conjugacy room of both independent charts. All physical domains
contain the same literal core by the marked connectedness principle. -/
theorem actual_marked_cross_chart_common_room {d n:ℕ}(hd:2≤d)
    {c y σ:ℂ}(hc:c∈multibrotSet d)(hy:y∈multibrotSet d)
    (hσ:σ^(d-1)=(d:ℂ)^n)(hA:coeffScale d n σ c≠0)
    (R₁ R₂:MarkedReturnData d (n+1) c)
    (H₁ H₂:ℂ≃ₜℂ)
    (hR₁:(fun z:ℂ=>coeffScale d n σ c*z) ''littleFill R₁.L=H₁ ''filledJuliaSet d y)
    (hR₂:(fun z:ℂ=>coeffScale d n σ c*z) ''littleFill R₂.L=H₂ ''filledJuliaSet d y)
    {N₁ N₂ V₁ V₂:Set ℂ}
    (hN₁:IsOpen N₁)(hN₂:IsOpen N₂)
    (hVb₁:IsBounded V₁)(hVb₂:IsBounded V₂)
    (hK₁:H₁ ''filledJuliaSet d y⊆N₁)(hK₂:H₂ ''filledJuliaSet d y⊆N₂)
    (hKV₁:H₁ ''filledJuliaSet d y⊆V₁)(hKV₂:H₂ ''filledJuliaSet d y⊆V₂)
    (hConj₁:∀z,H₁ z∈N₁→normalizedReturn d (n+1) (coeffScale d n σ) c (H₁ z)=H₁ (criticalIter d y z))
    (hConj₂:∀z,H₂ z∈N₂→normalizedReturn d (n+1) (coeffScale d n σ) c (H₂ z)=H₂ (criticalIter d y z)):
    ∃Z W U:Set ℂ,IsOpen Z∧IsBounded Z∧(0:ℂ)∈Z∧V₁⊆Z∧V₂⊆Z∧
      IsOpen W∧IsBounded W∧W⊆Z∧
      H₁ ''filledJuliaSet d y=H₂ ''filledJuliaSet d y∧
      H₁ ''filledJuliaSet d y⊆W∧H₂ ''filledJuliaSet d y⊆W∧
      IsOpen U∧c∈U∧
      ∃q:ℂ→Tan d Z,AnalyticOnNhd ℂ q U∧
        (∀b∈U,EqOn (fn (q b)) (normalizedReturn d (n+1) (coeffScale d n σ) b) (closure Z))∧
        (∀z,H₁ z∈W→fn (q c) (H₁ z)=H₁ (criticalIter d y z))∧
        (∀z,H₂ z∈W→fn (q c) (H₂ z)=H₂ (criticalIter d y z)):=by
  have hMap:H₁.symm ''(H₁ ''filledJuliaSet d y)=filledJuliaSet d y:=by
    rw [image_image];simp
  have hInvConj:∀z∈N₁,H₁.symm (normalizedReturn d (n+1) (coeffScale d n σ) c z)=
      criticalIter d y (H₁.symm z):=by
    intro z hz
    apply H₁.injective
    rw [H₁.apply_symm_apply]
    have h:=hConj₁ (H₁.symm z) (by simpa only [H₁.apply_symm_apply] using hz)
    simpa only [H₁.apply_symm_apply] using h
  have hSame:=actual_normalized_marked_same_core hd (by omega:0<n+1) hc hy R₁ R₂ hA
    hR₁ hR₂ H₁.symm hMap hN₁ hK₁ hInvConj
  obtain ⟨r,hr⟩:=(hVb₁.union hVb₂).subset_ball (0:ℂ)
  let Z:=ball (0:ℂ) (max r 1)
  have hZ₁:V₁⊆Z:=subset_union_left.trans (hr.trans (ball_subset_ball (le_max_left _ _)))
  have hZ₂:V₂⊆Z:=subset_union_right.trans (hr.trans (ball_subset_ball (le_max_left _ _)))
  have hZ0:(0:ℂ)∈Z:=mem_ball_self ((by norm_num:(0:ℝ)<1).trans_le (le_max_right _ _))
  let W:=N₁∩N₂∩Z
  have hWo:IsOpen W:=(hN₁.inter hN₂).inter isOpen_ball
  have hWZ:W⊆Z:=inter_subset_right
  have hKW₁:H₁ ''filledJuliaSet d y⊆W:=fun z hz=>⟨⟨hK₁ hz,hK₂ (hSame ▸ hz)⟩,hZ₁ (hKV₁ hz)⟩
  have hKW₂:H₂ ''filledJuliaSet d y⊆W:=hSame ▸ hKW₁
  let U:={b:ℂ|coeffScale d n σ b≠0}
  have hU:IsOpen U:=isOpen_ne_fun (coeff_scale_continuous d n σ) continuous_const
  obtain ⟨q,hq,hRet⟩:=actual_original_normalized_Banach_family hd σ hσ (U:=U) (V:=Z)
    isBounded_ball (fun b hb=>hb)
  refine ⟨Z,W,U,isOpen_ball,isBounded_ball,hZ0,hZ₁,hZ₂,hWo,isBounded_ball.subset hWZ,
    hWZ,hSame,hKW₁,hKW₂,hU,hA,q,hq,hRet,?_,?_⟩
  · intro z hz
    rw [hRet c hA (subset_closure (hWZ hz))]
    exact hConj₁ z hz.1.1
  · intro z hz
    rw [hRet c hA (subset_closure (hWZ hz))]
    exact hConj₂ z hz.1.2

end GeneralMultibrot.ActualPrimitiveMarkedCrossChartCommon
