/- Adjacent output bands on the SAME actual analytic input (possibly
restricted to the genuine smaller operating domain). A global finite
ladder can be chosen after the smallest scalar, retaining its exact
lower cutoff. No rank assumption on larger output bands. -/
module
public import GeneralMultibrot.ActualPrimitiveAdjacentProjectionIdentities
public import GeneralMultibrot.ActualPrimitiveTanGermIdentity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveTwoBandActualCompatibility
open GeneralMultibrot.ActualPrimitiveCofinalNestedIdentities
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
namespace GeneralMultibrot.ActualPrimitiveSharedInputAdjacentProjection
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_shared_input_adjacent_projection
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    {X V:Set ℂ}(hV:V⊆X){q₀:Tan d X}
    {a' a h₁ b₁ c₁ e₁ h₂ b₂ c₂ e₂ e:ℝ}
    (ha':0<a')(haa:a'<a)(hac₁:a<c₁/(d:ℝ))(hac₂:a<c₂/(d:ℝ))
    (hb₁c₁:b₁<c₁)(hb₂c₂:b₂<c₂)(he₂e₁:e₂≤e₁)
    (hcGap:max c₁ c₂/(d:ℝ)<e)(hee₂:e<e₂)(heB:e<min b₁ b₂)
    {χ₁ χ₂:ℂ→ℝ}
    (hLow:∀z,matedGreen d y H z≤a'→χ₁ z=0∧χ₂ z=0)
    (hCut:∀z,matedGreen d y H z≤min b₁ b₂→χ₁ z=χ₂ z)
    (hHigh₁:∀z,c₁≤matedGreen d y H z→χ₁ z=0)
    (hHigh₂:∀z,c₂≤matedGreen d y H z→χ₂ z=0)
    (A:Projection d y H X q₀ a' a h₁ b₁ c₁ e₁ χ₁)
    (B:Projection d y H V (tanRestrict hV q₀) a' a h₂ b₂ c₂ e₂ χ₂)
:
    let hSub:cap d y H e₂⊆cap d y H e₁:=fun z hz=>hz.trans_le he₂e₁
    ∀ᶠ q in 𝓝 q₀,B.proj (tanRestrict hV q)=tanRestrict hSub (A.proj q):=by
  dsimp only
  let W₁:=cap d y H e₁
  let W₂:=cap d y H e₂
  let hSub:W₂⊆W₁:=fun z hz=>hz.trans_le he₂e₁
  let ρ:=tanRestrict (d:=d) hV
  let ν:=tanRestrict (d:=d) hSub
  let Ω:={q:Tan d X|q∈ball q₀ A.ε∧ρ q∈ball (ρ q₀) B.ε}
  have hΩ:Ω∈𝓝 q₀:=Eventually.and (show ∀ᶠ q in 𝓝 q₀, q ∈ ball q₀ A.ε from ball_mem_nhds _ A.εpos)
    (ρ.continuous.continuousAt.tendsto.eventually_mem (ball_mem_nhds _ B.εpos))
  apply actual_cofinal_nested_identity hΩ
  intro p hp hpLim
  let p':ℕ→Tan d V:=fun j=>ρ (p j)
  have hp₁:∀j,p j∈ball q₀ A.ε:=fun j=>(hp j).1
  have hp₂:∀j,p' j∈ball (ρ q₀) B.ε:=fun j=>(hp j).2
  have hp'Lim:Tendsto p' atTop (𝓝 (ρ q₀)):=ρ.continuous.continuousAt.tendsto.comp hpLim
  obtain ⟨hM₁,hΦ₁,hΦ₁I,hJ₁,hJ₁I⟩:=A.seq p hp₁ hpLim
  obtain ⟨hM₂,hΦ₂,hΦ₂I,hJ₂,hJ₂I⟩:=B.seq p' hp₂ hp'Lim
  have hRet₁:∀j z,A.J (p j) z∈W₂→
    fn (ν (A.proj (p j))) (A.J (p j) z)=A.J (p j) (criticalIter d y z):=by
    intro j z hz
    rw[fn_tanRestrict_eq hSub _ (subset_closure hz),
      A.ret _ (hp₁ j) _ (subset_closure (hSub hz)),(A.J (p j)).symm_apply_apply]
  have hRet₂:∀j z,B.J (p' j) z∈W₂→
    fn (B.proj (p' j)) (B.J (p' j) z)=B.J (p' j) (criticalIter d y z):=by
    intro j z hz
    rw[B.ret _ (hp₂ j) _ (subset_closure hz),(B.J (p' j)).symm_apply_apply]
  have hBandV:∀z,matedGreen d y H z∈Icc a' c₂→z∈V:=
    fun z hz=>B.disk z hz (mem_closedBall_self B.rpos.le)
  have hMatch₂:∀j z,matedGreen d y H z∈Icc a' c₂→
      ∀w∈closedBall z B.r,fn (p' j) w=fn q₀ z→w=B.M (p' j,z):=by
    intro j z hz w hw heq
    have hq:fn (ρ q₀) z=fn q₀ z:=fn_tanRestrict_eq hV q₀ (subset_closure (hBandV z hz))
    exact ((B.matching _ (hp₂ j) z hz).2.2 w hw (heq.trans hq.symm))
  have hacMax:a<max c₁ c₂/(d:ℝ):=
    hac₁.trans_le (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  have hResult:=actual_two_band_actual_compatibility hd hy hH hH0 ha' haa hacMax hb₁c₁ hb₂c₂
    hcGap hee₂ heB B.rpos
    (fun j=>A.Φqc _ (hp₁ j)) (fun j=>B.Φqc _ (hp₂ j))
    (fun j=>A.Jqc _ (hp₁ j)) (fun j=>B.Jqc _ (hp₂ j))
    (fun j=>A.Jzero _ (hp₁ j)) (fun j=>B.Jzero _ (hp₂ j))
    (fun j=>A.hybrid _ (hp₁ j)) (fun j=>B.hybrid _ (hp₂ j))
    hJ₁ hJ₂ hJ₂I hΦ₁ hΦ₂I
    (fun j _ hz=>(fn_tanRestrict_eq hV (p j) (subset_closure hz)).symm)
    B.disk (fun j z hz=>(A.matching _ (hp₁ j) z hz).2.1) hMatch₂ hM₁
    (fun j=>A.Φeq _ (hp₁ j)) (fun j=>B.Φeq _ (hp₂ j))
    hLow hCut hHigh₁ hHigh₂ (fun j=>A.Leq _ (hp₁ j)) (fun j=>B.Leq _ (hp₂ j))
    (fun j=>A.Lhol _ (hp₁ j)) (fun j=>B.Lhol _ (hp₂ j)) hRet₁ hRet₂
  exact hResult.mono fun j hj=>hj.symm
end GeneralMultibrot.ActualPrimitiveSharedInputAdjacentProjection
