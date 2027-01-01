/- Two already chosen genuine canonical scalars on different physical
charts need not have nested output caps. A single third tiny
canonical scalar is constructed on one true local return, inside BOTH
outputs and their common conjugacy neighborhood. Exact one-way fixed
leaf inclusion plus full analytic units then align the original two.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryNondegenerateAnyCommonScalar
public import GeneralMultibrot.ActualPrimitiveSameCoreScalarUnitCommon
public import GeneralMultibrot.ActualPrimitiveSharedCoreNestedCap
public import GeneralMultibrot.ActualPrimitiveCommonAnalyticUnitsTrans
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveBoundaryNondegenerateAnyCommonScalar
open GeneralMultibrot.ActualPrimitiveSameCoreScalarUnitCommon
open GeneralMultibrot.ActualPrimitiveSharedCoreNestedCap
open GeneralMultibrot.ActualPrimitiveCommonAnalyticUnitsTrans
namespace GeneralMultibrot.ActualPrimitiveTwoExistingScalarUnitViaTiny
set_option autoImplicit false
set_option maxHeartbeats 6500000

private theorem actual_projection_base_transport_proj
    {d:ℕ}{y:ℂ}{H:ℂ≃ₜℂ}{X:Set ℂ}{p q:Tan d X}
    (hp:p=q){a' a h b c e:ℝ}{χ:ℂ→ℝ}
    (P:Projection d y H X p a' a h b c e χ):
    (hp ▸ P : Projection d y H X q a' a h b c e χ).proj=P.proj:=by
  subst q
  rfl

theorem actual_two_existing_scalar_unit_via_tiny
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈frontier (multibrotSet d))
    {H₁ H₂:ℂ≃ₜℂ}{β₁ β₂:BeltramiCoeff}
    (hH₁:IsQCAnalytic H₁ β₁)(hH₂:IsQCAnalytic H₂ β₂)
    (hH₁0:H₁ 0=0)(hH₂0:H₂ 0=0)
    (hAE₁:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H₁ z)
    (hAE₂:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H₂ z)
    (hCore:H₁ ''filledJuliaSet d y=H₂ ''filledJuliaSet d y)
    {X U V X₀ O:Set ℂ}(hUX:U⊆X)(hVX:V⊆X)(hX₀X:X₀⊆X)
    (hX:IsOpen X)(hX0:(0:ℂ)∈X)(hXb:Bornology.IsBounded X)
    (hX₀:IsOpen X₀)(hX₀0:(0:ℂ)∈X₀)
    (hO:IsOpen O)(hKO:H₁ ''filledJuliaSet d y⊆O)
    (q₀:Tan d X)
    (hBase:EqOn (conjugateIter d y H₁) (conjugateIter d y H₂) O)
    (hBase₀:EqOn (fn (tanRestrict hX₀X q₀)) (conjugateIter d y H₁) (closure X₀))
    {ξ ξext:ℝ}(hξ:0<ξ)(hξext:ξ<ξext)(hCap:cap d y H₁ ξ⊆X₀)
    (hRoom:closure X₀⊆cap d y H₁ ξext)
    (hHol:DifferentiableOn ℂ (conjugateIter d y H₁) (cap d y H₁ ξext))
    (hJet:iteratedDeriv d (conjugateIter d y H₁) (H₁ 0)=(d.factorial:ℂ))
    {a₁' a₁ h₁ b₁ c₁ E₁ a₂' a₂ h₂ b₂ c₂ E₂:ℝ}
    (hE₁:0<E₁)(hE₂:0<E₂){χ₁ χ₂:ℂ→ℝ}
    (P₁:Projection d y H₁ U (tanRestrict hUX q₀) a₁' a₁ h₁ b₁ c₁ E₁ χ₁)
    (P₂:Projection d y H₂ V (tanRestrict hVX q₀) a₂' a₂ h₂ b₂ c₂ E₂ χ₂)
    {Ψ₁:Tan d U→ℂ}{Ψ₂:Tan d V→ℂ}
    (hΨ₁:AnalyticAt ℂ Ψ₁ (tanRestrict hUX q₀))
    (hΨ₂:AnalyticAt ℂ Ψ₂ (tanRestrict hVX q₀))
    (hΨ₁0:Ψ₁ (tanRestrict hUX q₀)=0)
    (hΨ₂0:Ψ₂ (tanRestrict hVX q₀)=0)
    (hΨ₁D:(fderiv ℂ Ψ₁ (tanRestrict hUX q₀)).comp (tanRestrict hUX)≠0)
    (hΨ₂D:(fderiv ℂ Ψ₂ (tanRestrict hVX q₀)).comp (tanRestrict hVX)≠0)
    (hClass₁:∀ᶠ q in 𝓝 (tanRestrict hUX q₀),Ψ₁ q=0↔P₁.proj q=tanRestrict P₁.sub q)
    (hClass₂:∀ᶠ q in 𝓝 (tanRestrict hVX q₀),Ψ₂ q=0↔P₂.proj q=tanRestrict P₂.sub q):
    ∃u:Tan d X→ℂ,AnalyticAt ℂ u q₀∧u q₀≠0∧
      ∀ᶠ q in 𝓝 q₀,Ψ₂ (tanRestrict hVX q)=u q*Ψ₁ (tanRestrict hUX q):=by
  have hyM:y∈multibrotSet d:=(isClosed_multibrotSet d).frontier_subset hy
  let W₁:=cap d y H₁ E₁
  let W₂:=cap d y H₂ E₂
  have hW₁:IsOpen W₁:=(actual_mated_open_cap hd hyM H₁ hE₁).1
  have hW₂:IsOpen W₂:=(actual_mated_open_cap hd hyM H₂ hE₂).1
  have hKW₁:H₁ ''filledJuliaSet d y⊆W₁:=by
    rintro _ ⟨z,hz,rfl⟩
    change greenPotential d y (H₁.symm (H₁ z))<E₁
    rw[H₁.symm_apply_apply,greenPotential_zero_of_mem_filled hd hz]
    exact hE₁
  have hKW₂:H₁ ''filledJuliaSet d y⊆W₂:=by
    rw[hCore]
    rintro _ ⟨z,hz,rfl⟩
    change greenPotential d y (H₂.symm (H₂ z))<E₂
    rw[H₂.symm_apply_apply,greenPotential_zero_of_mem_filled hd hz]
    exact hE₂
  obtain ⟨t,ht,htξ,hTiny⟩:=actual_positive_mated_cap_inside_core_neighborhood hd hyM H₁
    ((hO.inter hW₁).inter hW₂) (subset_inter (subset_inter hKO hKW₁) hKW₂) hξ
  have hCap':cap d y H₁ t⊆X₀:=fun z hz=>hCap (hz.trans htξ)
  let q₀':=tanRestrict hX₀X q₀
  obtain ⟨e,h,b,c,a',a,χ,he,he21,he10,he0,ha',haa,hOrd,hc0,hc1,hc2,hχ,A,B,C,Γ,
    hComp₀,hRet₀,hComp₁,hRet₁,Ψ,hΨ,hΨ0,hΨN,hΨPull,hAny,hClass⟩:=
    actual_boundary_nondegenerate_any_common_scalar hd hy hH₁ hH₁0 hAE₁ hX₀
      (hXb.subset hX₀X) hX₀0 ht (htξ.trans hξext) hCap' hRoom hHol q₀' hBase₀ hJet
  let V₃:=cap d y H₁ (e 0)
  let hVX₃:V₃⊆X:=A.sub.trans hX₀X
  let ρ:=tanRestrict (d:=d) hVX₃
  let p₃:=tanRestrict A.sub q₀'
  have hp₃:p₃=ρ q₀:=congrFun (congrArg DFunLike.coe (tanRestrict_comp A.sub hX₀X)) q₀
  let P:Projection d y H₁ V₃ (ρ q₀) a' a (h 1) (b 1) (c 1) (e 1) (χ 1):=hp₃ ▸ B
  have hΨ':AnalyticAt ℂ Ψ (ρ q₀):=hp₃ ▸ hΨ
  have hΨ0':Ψ (ρ q₀)=0:=hp₃ ▸ hΨ0
  have hΨD':(fderiv ℂ Ψ (ρ q₀)).comp ρ≠0:=hp₃ ▸ hAny hXb hVX₃
  have hClass':∀ᶠ q in 𝓝 (ρ q₀),Ψ q=0↔P.proj q=tanRestrict P.sub q:=by
    have hPproj:P.proj=B.proj:=actual_projection_base_transport_proj hp₃ B
    have hPsub:P.sub=B.sub:=Subsingleton.elim _ _
    rw[hPproj,hPsub,←hp₃]
    exact hClass
  have hNest:closure (cap d y H₁ (e 1))⊆(O∩W₁)∩W₂:=
    (closure_mono (show cap d y H₁ (e 1) ⊆ cap d y H₁ t from fun z hz=>hz.trans (he10.trans he0))).trans hTiny
  have hBaseP:EqOn (fn (ρ q₀)) (conjugateIter d y H₁) V₃:=by
    intro z hz
    rw[←hp₃,show fn p₃ z=fn q₀' z from fn_tanRestrict_eq A.sub q₀' (subset_closure hz),
      hBase₀ (subset_closure (A.sub hz))]
  let s:ℝ:=(c 1/(d:ℝ)+e 1)/2
  have hs:c 1/(d:ℝ)<s:=by dsimp[s];linarith[(hOrd 1).2.2.2.2.2]
  have hsE:s<e 1:=by dsimp[s];linarith[(hOrd 1).2.2.2.2.2]
  have hsB:s<b 1:=hsE.trans ((hOrd 1).2.1.trans (hOrd 1).2.2.1)
  have hUnit₁:=actual_same_core_scalar_unit_common hd hyM hH₁ hH₁ hH₁0 hH₁0
    hAE₁ hAE₁ rfl hUX hVX₃ hO hX hX0 (fun _ _=>rfl) hBaseP P₁
    ha' haa (hOrd 1).2.2.2.2.1 (hOrd 1).2.2.2.1 hs hsE hsB
    (hχ 1).2.2.1 (hχ 1).2.2.2.1 (hχ 1).2.2.2.2 P
    (hNest.trans (inter_subset_left.trans inter_subset_left))
    (subset_closure.trans (hNest.trans (inter_subset_left.trans inter_subset_right)))
    hΨ₁ hΨ' hΨ₁0 hΨ₁D hΨD' hClass₁ hClass'
  have hUnit₂:=actual_same_core_scalar_unit_common hd hyM hH₂ hH₁ hH₂0 hH₁0
    hAE₂ hAE₁ hCore.symm hVX hVX₃ hO hX hX0 hBase.symm hBaseP P₂
    ha' haa (hOrd 1).2.2.2.2.1 (hOrd 1).2.2.2.1 hs hsE hsB
    (hχ 1).2.2.1 (hχ 1).2.2.2.1 (hχ 1).2.2.2.2 P
    (hNest.trans (inter_subset_left.trans inter_subset_left))
    (subset_closure.trans (hNest.trans inter_subset_right))
    hΨ₂ hΨ' hΨ₂0 hΨ₂D hΨD' hClass₂ hClass'
  exact actual_common_analytic_unit_trans hUnit₁ hUnit₂
end GeneralMultibrot.ActualPrimitiveTwoExistingScalarUnitViaTiny
