/- Recover the genuine compact physical seed of an ALREADY constructed
fixed-label projection (including the exact existing middle object of
the triple). Reconstruct a local analytic matching collar, then use the
old certificate's actual uniqueness in its fixed radius to prove both
physical interpolations equal. No new projector chosen. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
public import GeneralMultibrot.ActualPrimitiveFixedLabelPhysicalPrincipalFullRatio
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric MeasureTheory
open NoWanderingDomains hiding dz dzbar
open GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitivePhysicalGreenCollarGeometry
open GeneralMultibrot.ActualPrimitivePhysicalSourceBand
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveCommonPhysicalCollar
open GeneralMultibrot.ActualPrimitiveFixedLabelPhysicalPrincipalFullRatio
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveJointCompactHolomorphic
namespace GeneralMultibrot.ActualPrimitiveProjectionRecoverSeedJoint
set_option autoImplicit false
set_option maxHeartbeats 6500000

theorem actual_projection_recover_same_physical_seed_joint
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d){H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)
    {X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)
    {q₀:Tan d X}(hBase:EqOn (fn q₀) (conjugateIter d y H) X)
    {ξ a' a h b c e:ℝ}(ha':0<a')(haa:a'<a)(hah:a<h)
    (hhb:h<b)(hbc:b<c)(hcξ:c<ξ)(had:a<c/(d:ℝ))
    (hce:c/(d:ℝ)<e)(heh:e<h)(hCap:cap d y H ξ⊆X)
    {χ:ℂ→ℝ}(hχ:ContDiff ℝ 1 χ)(hχI:∀z,χ z∈Icc (0:ℝ) 1)
    (hLow:∀z,matedGreen d y H z≤a'→χ z=0)
    (hPlateau:∀z,matedGreen d y H z∈Icc a b→χ z=1)
    (hHigh:∀z,c≤matedGreen d y H z→χ z=0)
    (P:Projection d y H X q₀ a' a h b c e χ):
    let B:={z:ℂ|matedGreen d y H z∈Icc b c}
    letI:CompactSpace B:=isCompact_iff_compactSpace.1 (isCompact_matedGreenSet hd y H isCompact_Icc)
    ∃r>0,∃μ:Tan d X→C(B,ℂ),ball q₀ r⊆ball q₀ P.ε∧
      DifferentiableOn ℂ μ (ball q₀ r)∧μ q₀=0∧
      ContinuousOn (fun p:Tan d X × ℂ=>P.Φ p.1 p.2) (ball q₀ r×ˢuniv)∧
      ∀q∈ball q₀ r,ContDiff ℝ 1 (⇑(P.Φ q):ℂ→ℂ)∧
        (∀z:B,μ q z=dzbar (P.Φ q) z/dz (P.Φ q) z)∧
        (∀z,c/(d:ℝ)<matedGreen d y H z→matedGreen d y H z∉Icc b c→
          dzbar (P.Φ q) z/dz (P.Φ q) z=0):=by
  dsimp only
  let τ:=matedGreen d y H
  let B:={z:ℂ|τ z∈Icc b c}
  let S:={z:ℂ|τ z∈Icc a' c}
  letI:CompactSpace B:=isCompact_iff_compactSpace.1 (isCompact_matedGreenSet hd y H isCompact_Icc)
  letI:CompleteSpace (Tan d X):=complete (by omega) hX hX0
  have hh:0<h:=ha'.trans (haa.trans hah)
  have hcd:c<(d:ℝ)*h:=by
    have hd0:0<(d:ℝ):=by positivity
    simpa[mul_comm] using (div_lt_iff₀ hd0).1 (hce.trans heh)
  have hBaseHol:DifferentiableOn ℂ (conjugateIter d y H) {z|τ z<h}:=
    ((fn_diff q₀).1.mono (fun z hz=>hCap ((show τ z < h from hz).trans (hhb.trans (hbc.trans hcξ))))).congr
      (fun z hz=>(hBase (hCap ((show τ z < h from hz).trans (hhb.trans (hbc.trans hcξ))))).symm)
  have hS:IsCompact S:=isCompact_matedGreenSet hd y H isCompact_Icc
  have hSX:S⊆X:=fun z hz=>hCap (hz.2.trans_lt hcξ)
  obtain ⟨z,hz⟩:=GeneralMultibrot.ActualPrimitiveConstructedFixedLabelProjector.actual_mated_positive_level_nonempty hd hy H (hh.trans hhb)
  have hSne:S.Nonempty:=⟨z,by change τ z∈Icc a' c;rw[show τ z=b from hz];exact ⟨(haa.trans (hah.trans hhb)).le,hbc.le⟩⟩
  have hReg:∀z∈S,deriv (fn q₀) z≠0:=by
    intro z hz
    refine physicalGreen_regular hd hy H.symm hX (fn_diff q₀).1 ?_ (hSX hz) ?_
    · intro w hw
      rw[hBase hw]
      simp [conjugateIter]
    · exact ha'.trans_le hz.1
  obtain ⟨R,r,η,M,hRc,hSR,hRX,hr,hη,hDisks,hMatch,hMId,hM⟩:=
    actual_common_physical_collar (by omega) hX hX0 hS hSne hSX q₀ hReg
  obtain ⟨δ,hδ,Φ,D,β,βΦ,μ,hδη,hμ,hμ0,hD0,hμB,hSupp,hPhys,hJoint,hRatio⟩:=
    actual_fixed_label_physical_principal_full_ratio hd hy hH ha' haa hah hhb hbc hcd had hBaseHol
      isOpen_ball (mem_ball_self hη) isOpen_interior hSR hM
      (fun z hz=>hMId z (interior_subset hz)) hχ hχI hLow hPlateau hHigh
  letI:CompactSpace S:=isCompact_iff_compactSpace.1 hS
  obtain ⟨m,hm,hmEq⟩:=actual_joint_holomorphic_compact_family isOpen_ball isOpen_interior hS hSR hM
  have hm0:∀z:S,m q₀ z=z:=fun z=>(hmEq q₀ (mem_ball_self hη) z).trans (hMId z (interior_subset (hSR z.2)))
  have hmCont:ContinuousAt m q₀:=(hm.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hη))).continuousAt
  have hNear:∀ᶠ q in 𝓝 q₀,q∈ball q₀ P.ε∧q∈ball q₀ δ∧dist (m q) (m q₀)<P.r:=
    by
      filter_upwards [ball_mem_nhds q₀ P.εpos,ball_mem_nhds q₀ hδ,
        hmCont.tendsto.eventually_mem (ball_mem_nhds _ P.rpos)] with q h₁ h₂ h₃
      exact ⟨h₁,h₂,h₃⟩
  obtain ⟨r',hr',hN⟩:=Metric.mem_nhds_iff.1 hNear
  have hOld:ball q₀ r'⊆ball q₀ P.ε:=fun p hp=>(hN hp).1
  have hNew:ball q₀ r'⊆ball q₀ δ:=fun p hp=>(hN hp).2.1
  have hΦeq(q:Tan d X)(hq:q∈ball q₀ r'):Φ q=P.Φ q:=by
    ext z
    rw[(hPhys q (hNew hq)).2.2.1 z,P.Φeq q (hOld hq) z]
    by_cases hz:z∈S
    · have hMq:M (q,z)=P.M (q,z):=by
        have hB:dist (M (q,z)) z<P.r:=by
          have hE:dist (m q ⟨z,hz⟩) (m q₀ ⟨z,hz⟩)≤dist (m q) (m q₀):=ContinuousMap.dist_apply_le_dist _
          rw[hmEq q (hδη (hNew hq)) _,hm0] at hE
          exact hE.trans_lt (hN hq).2.2
        exact (P.matching q (hOld hq) z hz).2.2 _ (mem_closedBall.2 hB.le)
          ((hMatch q (hδη (hNew hq)) z (interior_subset (hSR hz))).2.1)
      rw[hMq]
    · change ¬(a'≤τ z∧τ z≤c) at hz
      by_cases he:τ z≤a'
      · rw[hLow z he,zero_smul,zero_smul]
      · have hc:c<τ z:=lt_of_not_ge (fun hle=>hz ⟨(lt_of_not_ge he).le,hle⟩)
        rw[hHigh z hc.le,zero_smul,zero_smul]
  have hCont:ContinuousOn (fun p:Tan d X × ℂ=>P.Φ p.1 p.2) (ball q₀ r'×ˢuniv):=by
    intro p hp
    by_cases hz:p.2∈S
    · let U':Set (Tan d X × ℂ):=ball q₀ r'×ˢinterior R
      have hpU:p∈U':=⟨hp.1,hSR hz⟩
      have hUo:IsOpen U':=isOpen_ball.prod isOpen_interior
      have hMcont:ContinuousOn M U':=
        hM.continuousOn.mono (prod_mono (hNew.trans hδη) subset_rfl)
      have hC:ContinuousOn (fun v:Tan d X × ℂ=>v.2+χ v.2 • (M v-v.2)) U':=
        continuous_snd.continuousOn.add
          ((hχ.continuous.comp continuous_snd).continuousOn.smul (hMcont.sub continuous_snd.continuousOn))
      have hEq:EqOn (fun v:Tan d X × ℂ=>v.2+χ v.2 • (M v-v.2))
          (fun v:Tan d X × ℂ=>P.Φ v.1 v.2) U':=by
        intro v hv
        dsimp only
        rw[←hΦeq v.1 hv.1,(hPhys v.1 (hNew hv.1)).2.2.1 v.2]
      exact ((hC.congr (fun v hv=>(hEq hv).symm)).continuousAt (hUo.mem_nhds hpU)).continuousWithinAt
    · let U':Set (Tan d X × ℂ):=ball q₀ r'×ˢSᶜ
      have hSo:IsOpen Sᶜ:=hS.isClosed.isOpen_compl
      have hUo:IsOpen U':=isOpen_ball.prod hSo
      have hpU:p∈U':=⟨hp.1,hz⟩
      have hEq:EqOn (fun v:Tan d X × ℂ=>v.2)
        (fun v:Tan d X × ℂ=>P.Φ v.1 v.2) U':=by
        intro v hv
        dsimp only
        rw[P.Φeq v.1 (hOld hv.1) v.2]
        have he:v.2∉S:=hv.2
        change ¬(a'≤τ v.2∧τ v.2≤c) at he
        by_cases hl:τ v.2≤a'
        · rw[hLow _ hl,zero_smul,add_zero]
        · have hh:c<τ v.2:=lt_of_not_ge (fun hc'=>he ⟨(lt_of_not_ge hl).le,hc'⟩)
          rw[hHigh _ hh.le,zero_smul,add_zero]
      exact ((continuous_snd.continuousOn.congr (fun v hv=>(hEq hv).symm)).continuousAt
        (hUo.mem_nhds hpU)).continuousWithinAt
  refine ⟨r',hr',μ,hOld,hμ.mono hNew,hμ0,hCont,?_⟩
  intro q hq
  rw[←hΦeq q hq]
  exact hRatio q (hNew hq)
end GeneralMultibrot.ActualPrimitiveProjectionRecoverSeedJoint
