/- One adjacent pair of ALREADY constructed physical projectors.
The same actual middle object can participate in the next pair;
no rebuilding or independently choosing it during a rank argument.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
public import GeneralMultibrot.ActualPrimitiveTwoBandActualCompatibility
public import GeneralMultibrot.ActualPrimitiveFixedLabelIdempotenceActualData
public import GeneralMultibrot.ActualPrimitiveCofinalNestedIdentities
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveTwoBandActualCompatibility
open GeneralMultibrot.ActualPrimitiveFixedLabelIdempotenceActualData
open GeneralMultibrot.ActualPrimitiveCofinalNestedIdentities
open GeneralMultibrot.RigidityGlobalTransfer (conjugateIter)
namespace GeneralMultibrot.ActualPrimitiveAdjacentProjectionIdentities
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_adjacent_projection_identities
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    {X:Set ℂ}{q₀:Tan d X}
    (hBase:EqOn (fn q₀) (conjugateIter d y H) X)
    {a' a h₁ b₁ c₁ e₁ h₂ b₂ c₂ e₂ e:ℝ}
    (ha':0<a')(haa:a'<a)(hac₁:a<c₁/(d:ℝ))(hac₂:a<c₂/(d:ℝ))
    (hb₁c₁:b₁<c₁)(hb₂c₂:b₂<c₂)(hc₂e₁:c₂<e₁)
    (hcGap:max c₁ c₂/(d:ℝ)<e)(hee₂:e<e₂)(heB:e<min b₁ b₂)
    {χ₁ χ₂:ℂ→ℝ}
    (hLow:∀z,matedGreen d y H z≤a'→χ₁ z=0∧χ₂ z=0)
    (hCut:∀z,matedGreen d y H z≤min b₁ b₂→χ₁ z=χ₂ z)
    (hPlateau₂:∀z,matedGreen d y H z∈Icc a b₂→χ₂ z=1)
    (hHigh₁:∀z,c₁≤matedGreen d y H z→χ₁ z=0)
    (hHigh₂:∀z,c₂≤matedGreen d y H z→χ₂ z=0)
    (A:Projection d y H X q₀ a' a h₁ b₁ c₁ e₁ χ₁)
    (B:Projection d y H (cap d y H e₁) (tanRestrict A.sub q₀) a' a h₂ b₂ c₂ e₂ χ₂):
    let ρ:=tanRestrict (d:=d) A.sub
    let ν:=tanRestrict (d:=d) B.sub
    (∀ᶠ q in 𝓝 q₀,B.proj (ρ q)=ν (A.proj q))∧
      ∀ᶠ q in 𝓝 q₀,B.proj (A.proj q)=ν (A.proj q):=by
  dsimp only
  let W₁:=cap d y H e₁
  let W₂:=cap d y H e₂
  let ρ:=tanRestrict (d:=d) A.sub
  let ν:=tanRestrict (d:=d) B.sub
  let q₁:=ρ q₀
  have hd0:0<(d:ℝ):=by positivity
  have hc₂:0<c₂:=(div_pos_iff_of_pos_right hd0).1 ((ha'.trans haa).trans hac₂)
  have he:0<e:=(div_pos hc₂ hd0).trans
    ((div_le_div_of_nonneg_right (le_max_right _ _) hd0.le).trans_lt hcGap)
  have he₁:0<e₁:=hc₂.trans hc₂e₁
  have he₂:0<e₂:=he.trans hee₂
  have hacMax:a<max c₁ c₂/(d:ℝ):=
    hac₁.trans_le (div_le_div_of_nonneg_right (le_max_left _ _) hd0.le)
  have hc₂Gap:c₂/(d:ℝ)<e:=
    (div_le_div_of_nonneg_right (le_max_right _ _) hd0.le).trans_lt hcGap
  have hBase₁:EqOn (fn q₁) (conjugateIter d y H) W₁:=by
    intro z hz
    rw[show fn q₁ z=fn q₀ z from fn_tanRestrict_eq A.sub q₀ (subset_closure hz),
      hBase (A.sub hz)]
  have hACont:ContinuousAt A.proj q₀:=
    (A.projDiff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self A.εpos))).continuousAt
  have hAT:Tendsto A.proj (𝓝 q₀) (𝓝 q₁):=by
    have h := hACont.tendsto
    rw [A.base] at h
    exact h
  let Ω:={q:Tan d X|q∈ball q₀ A.ε∧ρ q∈ball q₁ B.ε∧A.proj q∈ball q₁ B.ε}
  have hΩ:Ω∈𝓝 q₀:=
    Filter.Eventually.and (Filter.eventually_mem_set.mpr (ball_mem_nhds q₀ A.εpos))
      (((ρ.continuous.tendsto q₀).eventually_mem (ball_mem_nhds q₁ B.εpos)).and
       (hAT.eventually_mem (ball_mem_nhds q₁ B.εpos)))
  constructor
  · apply actual_cofinal_nested_identity hΩ
    intro p hp hpLim
    let p':ℕ→Tan d W₁:=fun j=>ρ (p j)
    have hp₁:∀j,p j∈ball q₀ A.ε:=fun j=>(hp j).1
    have hp₂:∀j,p' j∈ball q₁ B.ε:=fun j=>(hp j).2.1
    have hp'Lim:Tendsto p' atTop (𝓝 q₁):=ρ.continuous.continuousAt.tendsto.comp hpLim
    obtain ⟨hM₁,hΦ₁,hΦ₁I,hJ₁,hJ₁I⟩:=A.seq p hp₁ hpLim
    obtain ⟨hM₂,hΦ₂,hΦ₂I,hJ₂,hJ₂I⟩:=B.seq p' hp₂ hp'Lim
    have hRet₁:∀j z,A.J (p j) z∈W₂→
      fn (ν (A.proj (p j))) (A.J (p j) z)=A.J (p j) (criticalIter d y z):=by
      intro j z hz
      rw[fn_tanRestrict_eq B.sub _ (subset_closure hz),
        A.ret _ (hp₁ j) _ (subset_closure (B.sub hz)),(A.J (p j)).symm_apply_apply]
    have hRet₂:∀j z,B.J (p' j) z∈W₂→
      fn (B.proj (p' j)) (B.J (p' j) z)=B.J (p' j) (criticalIter d y z):=by
      intro j z hz
      rw[B.ret _ (hp₂ j) _ (subset_closure hz),(B.J (p' j)).symm_apply_apply]
    have hMatch₂:∀j z,matedGreen d y H z∈Icc a' c₂→
      ∀w∈closedBall z B.r,fn (p' j) w=fn q₀ z→w=B.M (p' j,z):=by
      intro j z hz w hw heq
      have hzW₁:z∈W₁:=hz.2.trans_lt hc₂e₁
      have hq:fn q₁ z=fn q₀ z:=fn_tanRestrict_eq A.sub q₀ (subset_closure hzW₁)
      exact ((B.matching _ (hp₂ j) z hz).2.2 w hw (heq.trans hq.symm))
    have hResult:=actual_two_band_actual_compatibility hd hy hH hH0 ha' haa hacMax hb₁c₁ hb₂c₂
      hcGap hee₂ heB B.rpos
      (fun j=>A.Φqc _ (hp₁ j)) (fun j=>B.Φqc _ (hp₂ j))
      (fun j=>A.Jqc _ (hp₁ j)) (fun j=>B.Jqc _ (hp₂ j))
      (fun j=>A.Jzero _ (hp₁ j)) (fun j=>B.Jzero _ (hp₂ j))
      (fun j=>A.hybrid _ (hp₁ j)) (fun j=>B.hybrid _ (hp₂ j))
      hJ₁ hJ₂ hJ₂I hΦ₁ hΦ₂I
      (fun j _ hz=>(fn_tanRestrict_eq A.sub (p j) (subset_closure hz)).symm)
      B.disk (fun j z hz=>(A.matching _ (hp₁ j) z hz).2.1) hMatch₂ hM₁
      (fun j=>A.Φeq _ (hp₁ j)) (fun j=>B.Φeq _ (hp₂ j))
      hLow hCut hHigh₁ hHigh₂ (fun j=>A.Leq _ (hp₁ j)) (fun j=>B.Leq _ (hp₂ j))
      (fun j=>A.Lhol _ (hp₁ j)) (fun j=>B.Lhol _ (hp₂ j)) hRet₁ hRet₂
    exact hResult.mono fun j hj=>hj.symm
  · apply actual_cofinal_nested_identity hΩ
    intro p hp hpLim
    let p':ℕ→Tan d W₁:=fun j=>A.proj (p j)
    have hp₁:∀j,p j∈ball q₀ A.ε:=fun j=>(hp j).1
    have hp₂:∀j,p' j∈ball q₁ B.ε:=fun j=>(hp j).2.2
    have hp'Lim:Tendsto p' atTop (𝓝 q₁):=hAT.comp hpLim
    obtain ⟨hM₁,hΦ₁,hΦ₁I,hJ₁,hJ₁I⟩:=A.seq p hp₁ hpLim
    obtain ⟨hM₂,hΦ₂,hΦ₂I,hJ₂,hJ₂I⟩:=B.seq p' hp₂ hp'Lim
    have hRet₁:∀j z,A.J (p j) z∈W₁→
      fn (p' j) (A.J (p j) z)=A.J (p j) (criticalIter d y z):=by
      intro j z hz
      rw[A.ret _ (hp₁ j) _ (subset_closure hz),(A.J (p j)).symm_apply_apply]
    have hRet₂:∀j z,B.J (p' j) z∈W₂→
      fn (B.proj (p' j)) (B.J (p' j) z)=B.J (p' j) (criticalIter d y z):=by
      intro j z hz
      rw[B.ret _ (hp₂ j) _ (subset_closure hz),(B.J (p' j)).symm_apply_apply]
    exact actual_fixed_label_idempotence_from_actual_data hd hy hH hH0
      ha' haa hac₂ hb₂c₂ hc₂Gap hee₂ (heB.trans_le (min_le_right _ _)) B.sub hBase₁
      (fun j=>B.Φqc _ (hp₂ j)) (fun j=>B.Jqc _ (hp₂ j)) (fun j=>A.Jqc _ (hp₁ j))
      (fun j=>B.Jzero _ (hp₂ j)) (fun j=>A.Jzero _ (hp₁ j))
      (fun j=>B.hybrid _ (hp₂ j)) (fun j=>A.hybrid _ (hp₁ j))
      hJ₂ hJ₁I hJ₁ hΦ₂
      (fun j z hz=>(B.matching _ (hp₂ j) z hz).2.1)
      (fun j=>B.Φeq _ (hp₂ j)) (fun z hz=>(hLow z hz).2) hPlateau₂ hHigh₂
      (fun j=>B.Leq _ (hp₂ j)) (fun j=>B.Lhol _ (hp₂ j)) hRet₂ hRet₁
end GeneralMultibrot.ActualPrimitiveAdjacentProjectionIdentities
