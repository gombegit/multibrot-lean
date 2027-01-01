/- Local true fixed-class input into an ALREADY transferred
moving projector at a fixed point. Its literal high identity
at the centered q_* fixes the comparison reference. Actual
canonical nearby hybrid charts may live on a smaller physical
domain, provided its Green height still strictly exceeds the
comparison annulus. Equality of normalized analytic germs then
extends to the original fixed physical output cap. -/
module
public import GeneralMultibrot.CompactFilter
public import GeneralMultibrot.ActualPrimitiveFixedMovedGermComparison
public import GeneralMultibrot.ActualPrimitiveMovingLabelAnnulusMatch
public import GeneralMultibrot.ActualPrimitiveMovingTwoBandCutoffs
public import GeneralMultibrot.ActualPrimitiveTanGermIdentity
public import GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveFixedMovedGermComparison
open GeneralMultibrot.ActualPrimitiveMovingLabelAnnulusMatch
open GeneralMultibrot.ActualPrimitiveMovingTwoBandCutoffs
open GeneralMultibrot.ActualPrimitiveTanGermIdentity
open GeneralMultibrot.ActualPrimitiveExteriorMating
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ExteriorCovering
namespace GeneralMultibrot.ActualPrimitiveFixedMovedLocalLeafFixedness
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_fixed_cap_room_of_image
    {d:ℕ}(hd:2≤d){y:ℂ}{H:ℂ≃ₜℂ}
    {J:ℕ→ℂ≃ₜℂ}(hJ:∀z,Joint (fun j=>⇑(J j)) H z)
    {l:ℝ}{W:Set ℂ}(hW:IsOpen W)
    (hRoom:∀z,greenPotential d y z≤l→H z∈W):
    ∀ᶠ j in atTop,∀z,greenPotential d y z≤l→J j z∈W:=by
  let K:={z:ℂ|greenPotential d y z≤l}
  have hK:IsCompact K:=by
    have he:K={z:ℂ|greenPotential d y z∈Icc 0 l}:=by
      ext z;exact ⟨fun hz=>⟨greenPotential_nonneg d hd y z,hz⟩,fun hz=>hz.2⟩
    rw[he]
    exact isCompact_greenSet hd y isCompact_Icc
  exact GeneralMultibrot.eventually_forall_on_compact hK (P:=fun j z => J j z∈W) fun z hz=>
    (hJ z).eventually_mem (hW.mem_nhds (hRoom z hz))

theorem actual_fixed_moved_local_leaf_fixedness
    {d:ℕ}(hd:2≤d){y aModel:ℂ}(hy:y∈multibrotSet d)(haModel:aModel∈multibrotSet d)
    {H Hstar:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)(hHstar0:Hstar 0=0)
    {X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)
    {q₀:Tan d X}(hBase:EqOn (fn q₀) (conjugateIter d y H) X)
    {a' a h b c e:ℝ}(ha':0<a')(haa:a'<a)(hah:a<h)(hhb:h<b)(hbc:b<c)
    (had:a<c/(d:ℝ))(hce:c/(d:ℝ)<e)(heh:e<h)
    {χ:ℂ→ℝ}(hLow:∀z,matedGreen d y H z≤a'→χ z=0)
    (hPlateau:∀z,matedGreen d y H z∈Icc a b→χ z=1)
    (hHigh:∀z,c≤matedGreen d y H z→χ z=0)
    (P:Projection d y H X q₀ a' a h b c e χ)
    {qstar:Tan d X}(hqstar:qstar∈ball q₀ P.ε)
    (hHighstar:∀z,c/(d:ℝ)<greenPotential d aModel z→
      Hstar z=P.Φ qstar (H (cross d hd aModel y z)))
    {q:ℕ→Tan d X}(hq:∀j,q j∈ball q₀ P.ε)
    (hΦJ:∀z,Joint (fun j=>⇑(P.Φ (q j))) (P.Φ qstar) z)
    {J₀ J₁:ℕ→ℂ≃ₜℂ}{β₀ β₁:ℕ→BeltramiCoeff}{L:ℕ→ℂ→ℂ}
    (hJ₀:∀j,IsQCAnalytic (J₀ j) (β₀ j))(hJ₁:∀j,IsQCAnalytic (J₁ j) (β₁ j))
    (hJ00:∀j,J₀ j 0=0)(hJ10:∀j,J₁ j 0=0)
    (hJ₀Lim:∀z,Joint (fun j=>⇑(J₀ j)) Hstar z)
    (hJ₁Lim:∀z,Joint (fun j=>⇑(J₁ j)) Hstar z)
    (hJ₁Inv:∀z,Joint (fun j=>⇑((J₁ j).symm)) Hstar.symm z)
    (hHy₀:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d aModel→DifferentiableAt ℂ (J₀ j) z)
    (hHy₁:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d aModel→DifferentiableAt ℂ (J₁ j) z)
    {g:ℕ→Tan d (cap d y H e)}
    (hConj₀:∀j z,J₀ j z∈cap d y H e→fn (g j) (J₀ j z)=J₀ j (criticalIter d aModel z))
    {U₁:Set ℂ}(hU₁:IsOpen U₁)(hU₁X:U₁⊆X)
    (hConj₁:∀j z,J₁ j z∈U₁→fn (q j) (J₁ j z)=J₁ j (criticalIter d aModel z))
    (hL:∀j z,c/(d:ℝ)<greenPotential d aModel z→
      L j (J₀ j z)=P.Φ (q j) (H (cross d hd aModel y z)))
    (hLhol:∀j,DifferentiableOn ℂ (L j) (J₀ j '' {z|c/(d:ℝ)<greenPotential d aModel z}))
    {eMid:ℝ}(hcMid:c/(d:ℝ)<eMid)(hMidE:eMid<e)
    (hRoom₀:∀z,greenPotential d aModel z≤eMid→Hstar z∈cap d y H e)
    (hRoom₁:∀z,greenPotential d aModel z≤eMid→Hstar z∈U₁):
    ∀ᶠ j in atTop,g j=tanRestrict P.sub (q j):=by
  let W:=cap d y H e
  have hc:0<c:=(ha'.trans (haa.trans hah)).trans (hhb.trans hbc)
  have hd0:0<(d:ℝ):=by positivity
  have hMid:0<eMid:=(div_pos hc hd0).trans hcMid
  have he:0<e:=hMid.trans hMidE
  have heb:e<b:=heh.trans hhb
  obtain ⟨hWo,hWs,hWb,hWk,hWcl,hW0⟩:=actual_mated_open_cap hd hy H he
  have hWzero:(0:ℂ)∈W:=hH0 ▸ hW0
  have hConn:IsPreconnected W:=hWs.isPathConnected.isConnected.isPreconnected
  obtain ⟨r,a₀,ell,t,u,b₀,S,s,l,v,hr,hra,haell,hellt,htu,hub,hbS,hPow,huPow,huE,
      hcs,hsl,hlv,hve,hsa,hsell,hLell,hVu,hcl⟩:=
    actual_moving_two_band_cutoffs hd hc hMid (by simpa[mul_comm] using (div_lt_iff₀ hd0).1 hcMid)
  have hs:0<c/(d:ℝ):=div_pos hc hd0
  have hsl':c/(d:ℝ)<l:=hcs.trans hsl
  have hal:a<l:=had.trans hsl'
  have hvb:v<b:=hve.trans (hMidE.trans heb)
  have hCap₀':∀ᶠ j in atTop,∀z,greenPotential d aModel z≤eMid→J₀ j z∈W:=
    actual_fixed_cap_room_of_image hd hJ₀Lim hWo hRoom₀
  have hCap₁':∀ᶠ j in atTop,∀z,greenPotential d aModel z≤eMid→J₁ j z∈U₁:=
    actual_fixed_cap_room_of_image hd hJ₁Lim hU₁ hRoom₁
  have hCap₀:∀ᶠ j in atTop,∀z,Real.exp (greenPotential d aModel z)<Real.exp eMid→J₀ j z∈W:=by
    filter_upwards[hCap₀'] with j hj z hz
    exact hj z (Real.exp_lt_exp.mp hz).le
  have hCap₁:∀ᶠ j in atTop,∀z,Real.exp (greenPotential d aModel z)<Real.exp eMid→J₁ j z∈U₁:=by
    filter_upwards[hCap₁'] with j hj z hz
    exact hj z (Real.exp_lt_exp.mp hz).le
  have hΦ0(j:ℕ):P.Φ (q j) 0=0:=by
    have hτ0:matedGreen d y H (H 0)=0:=by simp[matedGreen,greenPotential_zero_of_mem hd hy]
    rw[←hH0,P.Φeq _ (hq j),hLow _ (hτ0.symm ▸ ha'.le),zero_smul,add_zero]
  have hCompHeight:∀ᶠ j in atTop,∀z,l<greenPotential d aModel z→ greenPotential d aModel z<v→
      L j (fn (g j) (J₀ j z))=fn (q j) (L j (J₀ j z)):=by
    filter_upwards[hCap₀'] with j hjCap
    have hMatch':∀z,matedGreen d y H z∈Ioo l v→fn (q j) (P.M (q j,z))=fn q₀ z:=by
      intro z hz
      exact (P.matching _ (hq j) _ ⟨(haa.trans (hal.trans hz.1)).le,(hz.2.trans (hvb.trans hbc)).le⟩).2.1
    have hBase':∀z,matedGreen d y H z∈Ioo l v→fn q₀ z=conjugateIter d y H z:=by
      intro z hz
      exact hBase (P.sub ((hz.2.trans hve).trans hMidE))
    exact actual_moving_label_annulus_match hd hy haModel hs hsl' hlv hal hvb hcl
      hMatch' hBase' (P.Φeq _ (hq j)) hPlateau hHigh (hL j) (hConj₀ j)
      (fun z hz=>hjCap z (hz.trans hve).le)
  have hComp:∀ᶠ j in atTop,∀w,ell<‖w‖→‖w‖<u→
    L j (fn (g j) (J₀ j (globalChi d hd aModel w)))=
      fn (q j) (L j (J₀ j (globalChi d hd aModel w))):=by
    filter_upwards[hCompHeight] with j hj w hwL hwU
    have hRound:(aModel,w)∈dynamicalRound d:=by
      change Real.exp (greenPotential d aModel 0)<‖w‖
      rw[greenPotential_zero_of_mem hd haModel,Real.exp_zero]
      exact hr.trans (hra.trans (haell.trans hwL))
    let z:=globalChi d hd aModel w
    have hDom:(aModel,z)∈dynamicalDomain d:=(globalChart d hd).chi_maps (aModel,w) hRound
    have hNorm:Real.exp (greenPotential d aModel z)=‖w‖:=by
      have hN:‖globalPhi d hd aModel z‖=Real.exp (greenPotential d aModel z):=
        (globalChart d hd).phi_norm (aModel,z) hDom
      rw[(globalChart d hd).phi_chi (aModel,w) hRound] at hN
      exact hN.symm
    exact hj z (Real.exp_lt_exp.mp (hLell.trans_lt (hwL.trans_eq hNorm.symm)))
      (Real.exp_lt_exp.mp ((hNorm.trans_lt hwU).trans_eq hVu.symm))
  have hGerm:=actual_fixed_moved_germ_comparison hd hy haModel hH hH0 hHstar0
    hJ₀ hJ₁ (fun j=>P.Φqc _ (hq j)) hJ00 hJ10 hΦ0 hΦJ hJ₁Inv hJ₀Lim hHy₀ hHy₁
    (fun j=>fn_nrm (by omega) hWo hWzero (g j))
    (fun j=>fn_nrm (by omega) hX hX0 (q j))
    (fun _=>hWo) (fun _=>hU₁) (fun j=>(fn_diff (g j)).1) (fun j=>(fn_diff (q j)).1.mono hU₁X)
    hConj₀ hConj₁ hr hra (haell.trans hellt) (htu.trans hub) hbS haell hellt htu hub
    hPow huPow hs hsa huE huE hCap₀ hCap₁ hHighstar hLhol hL hComp
  filter_upwards[hGerm] with j hj
  have hEq:fn (tanRestrict P.sub (q j))=ᶠ[𝓝 (0:ℂ)]fn (q j):=
    Filter.eventually_of_mem (hWo.mem_nhds hWzero) (fun z hz=>fn_tanRestrict_eq P.sub (q j) (subset_closure hz))
  exact actual_tan_eq_of_germ hWo hConn hWzero (hj.1.trans hEq.symm)
end GeneralMultibrot.ActualPrimitiveFixedMovedLocalLeafFixedness
