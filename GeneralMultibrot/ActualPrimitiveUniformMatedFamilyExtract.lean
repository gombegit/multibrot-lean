/- Select the SAME cofinal actual principal data, preserving the entire
remaining physical certificate. The mixed (label, input) → baseline
principal displacement is deduced from its literal common seed bound.
No fresh principal choices after shrinking the physical input ball.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveUniformMatedReturnJetLimit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.RigidityMRMT
open GeneralMultibrot.ActualPrimitiveUniformMatedReturnJetLimit
namespace GeneralMultibrot.ActualPrimitiveUniformMatedFamilyExtract
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem actual_extract_uniform_principal_family
    {E:Type*}[NormedAddCommGroup E]{q₀:E}{P:Set E}
    (hP:P∈𝓝 q₀){R:ℝ}{m:E→ℝ}(hm:ContinuousAt m q₀)(hm₀:m q₀=0)
    {C:ℕ→(E→BeltramiCoeff)→(E→ℂ≃ₜℂ)→Prop}
    (hData:∀ᶠ j in atTop,∃β:E→BeltramiCoeff,∃D:E→ℂ≃ₜℂ,C j β D∧
      ∀q∈P,IsPrincipalSolution (β q) (D q)∧(β q).normInf≤m q∧
        (∀z,R<‖z‖→(β q).μ z=0)):
    ∃β:(ℕ×E)→BeltramiCoeff,∃D:(ℕ×E)→ℂ≃ₜℂ,
      (∀ᶠ j in atTop,C j (fun q=>β (j,q)) (fun q=>D (j,q)))∧
      (∀ε>0,∀ᶠ i in atTop×ˢ𝓝 q₀,∀z,dist (D i z) z<ε):=by
  let Good(j:ℕ):Prop:=∃β:E→BeltramiCoeff,∃D:E→ℂ≃ₜℂ,C j β D∧
      ∀q∈P,IsPrincipalSolution (β q) (D q)∧(β q).normInf≤m q∧
        (∀z,R<‖z‖→(β q).μ z=0)
  classical
  let b₀:BeltramiCoeff:=⟨fun _=>0,measurable_const,by change eLpNormEssSup (0:ℂ→ℂ) volume < 1; rw [eLpNormEssSup_zero]; exact zero_lt_one⟩
  let B(j:ℕ):E→BeltramiCoeff:=if hj:Good j then hj.choose else fun _=>b₀
  let V(j:ℕ):E→ℂ≃ₜℂ:=if hj:Good j then hj.choose_spec.choose else fun _=>Homeomorph.refl ℂ
  have hGood:∀ᶠ j in atTop,C j (B j) (V j)∧
      ∀q∈P,IsPrincipalSolution (B j q) (V j q)∧(B j q).normInf≤m q∧
        (∀z,R<‖z‖→(B j q).μ z=0):=by
    filter_upwards[hData] with j hj
    change Good j at hj
    dsimp[B,V];rw[dif_pos hj,dif_pos hj]
    exact hj.choose_spec.choose_spec
  let β(i:ℕ×E):BeltramiCoeff:=B i.1 i.2
  let D(i:ℕ×E):ℂ≃ₜℂ:=V i.1 i.2
  have hP' :∀ᶠ i:ℕ×E in atTop×ˢ𝓝 q₀, i.2∈P:=tendsto_snd.eventually hP
  have hAll:∀ᶠ i:ℕ×E in atTop×ˢ𝓝 q₀,IsPrincipalSolution (β i) (D i)∧
      (β i).normInf≤m i.2∧∀z,R<‖z‖→(β i).μ z=0:=by
    filter_upwards[tendsto_fst.eventually hGood,hP'] with i hi hp
    exact hi.2 i.2 hp
  have hmLim:Tendsto (fun i:ℕ×E=>m i.2) (atTop×ˢ𝓝 q₀) (𝓝 0):=by
    rw[←hm₀]
    exact hm.tendsto.comp tendsto_snd
  have hNorm:Tendsto (fun i:ℕ×E=>(β i).normInf) (atTop×ˢ𝓝 q₀) (𝓝 0):=
    squeeze_zero' (Eventually.of_forall fun _=>ENNReal.toReal_nonneg)
      (hAll.mono fun _ hi=>hi.2.1) hmLim
  exact ⟨β,D,hGood.mono (fun _ hi=>hi.1),
    actual_joint_small_principal_dist R (hAll.mono fun _ hi=>hi.1) (hAll.mono fun _ hi=>hi.2.2) hNorm⟩

end GeneralMultibrot.ActualPrimitiveUniformMatedFamilyExtract
