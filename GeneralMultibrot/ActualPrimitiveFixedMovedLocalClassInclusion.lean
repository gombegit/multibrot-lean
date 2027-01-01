/- Genuine one-way local fixed-class inclusion at a fixed point of
the transferred moving projector. A true fixed-label projection
B at its ACTUAL centered return supplies the nearby hybrids.
They may be restricted to a narrower common physical cap, but
must contain the comparison Green height. The transported
moving residual then vanishes on the entire true local class
on the common Banach input, not just a physical parameter curve. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedMovedLocalLeafFixedness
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
open GeneralMultibrot.ActualPrimitiveFixedMovedLocalLeafFixedness
open GeneralMultibrot.ActualPrimitiveExteriorMating
namespace GeneralMultibrot.ActualPrimitiveFixedMovedLocalClassInclusion
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_fixed_moved_local_class_inclusion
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
    {O:Set (Tan d X)}(hO:IsOpen O)(hqO:qstar∈O)(hOP:O⊆ball q₀ P.ε)
    (g:Tan d X→Tan d (cap d y H e))
    (Jout:Tan d X→ℂ≃ₜℂ)(βout:Tan d X→BeltramiCoeff)(Lout:Tan d X→ℂ→ℂ)
    (hQout:∀q∈O,IsQCAnalytic (Jout q) (βout q)∧Jout q 0=0∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d aModel→DifferentiableAt ℂ (Jout q) z)∧
      EqOn (fn (g q)) (conjugateIter d aModel (Jout q)) (closure (cap d y H e))∧
      (∀z,c/(d:ℝ)<greenPotential d aModel z→Lout q (Jout q z)=P.Φ q (H (cross d hd aModel y z)))∧
      DifferentiableOn ℂ (Lout q) (Jout q '' {z|c/(d:ℝ)<greenPotential d aModel z}))
    (hJoint:∀q:ℕ→Tan d X,(∀j,q j∈O)→Tendsto q atTop (𝓝 qstar)→
      (∀z,Joint (fun j=>⇑(P.Φ (q j))) (P.Φ qstar) z)∧
      ∀z,Joint (fun j=>⇑(Jout (q j))) Hstar z)
    {V:Set ℂ}(hV:V⊆X)
    {a'₁ a₁ h₁ b₁ c₁ e₁:ℝ}{χ₁:ℂ→ℝ}
    (B:Projection d aModel Hstar V (tanRestrict hV qstar) a'₁ a₁ h₁ b₁ c₁ e₁ χ₁)
    {eMid:ℝ}(hcMid:c/(d:ℝ)<eMid)(hMidE:eMid<e)(hMidE₁:eMid<e₁)
    (hRoom:∀z,greenPotential d aModel z≤eMid→Hstar z∈cap d y H e):
    ∀ᶠ q in 𝓝 qstar,
      B.proj (tanRestrict hV q)=tanRestrict B.sub (tanRestrict hV q)→
      g q=tanRestrict P.sub q:=by
  let ρ:=tanRestrict (d:=d) hV
  let U₁:=cap d aModel Hstar e₁
  have hc:0<c:=(ha'.trans (haa.trans hah)).trans (hhb.trans hbc)
  have he₁:0<e₁:=((div_pos hc (by positivity:0<(d:ℝ))).trans hcMid).trans hMidE₁
  obtain ⟨hU₁,hU₁s,hU₁b,hU₁k,hU₁cl,hU₁z⟩:=actual_mated_open_cap hd haModel Hstar he₁
  have hρ:Tendsto ρ (𝓝 qstar) (𝓝 (ρ qstar)):=ρ.continuous.continuousAt.tendsto
  by_contra hN
  have hBad:∃ᶠ q in 𝓝 qstar,
      (B.proj (ρ q)=tanRestrict B.sub (ρ q)∧g q≠tanRestrict P.sub q)∧
      q∈O∧ρ q∈ball (ρ qstar) B.ε:=by
    have h:=not_eventually.1 hN
    have h':∃ᶠ q in 𝓝 qstar,B.proj (ρ q)=tanRestrict B.sub (ρ q)∧g q≠tanRestrict P.sub q:=
      h.mono fun q hq=>by
        refine ⟨?_,?_⟩
        · by_contra hn;exact hq (fun he=>False.elim (hn he))
        · intro he;exact hq (fun _=>he)
    exact h'.and_eventually (Filter.Eventually.and (Filter.eventually_mem_set.mpr (hO.mem_nhds hqO)) (hρ.eventually_mem (ball_mem_nhds _ B.εpos)))
  obtain ⟨q,hqT,hq⟩:=exists_seq_forall_of_frequently hBad
  let p(j:ℕ):=ρ (q j)
  have hpBall:∀j,p j∈ball (ρ qstar) B.ε:=fun j=>(hq j).2.2
  have hpLim:Tendsto p atTop (𝓝 (ρ qstar)):=hρ.comp hqT
  obtain ⟨_,_,_,hJ₁Lim,hJ₁Inv⟩:=B.seq p hpBall hpLim
  obtain ⟨hΦJ,hJ₀Lim⟩:=hJoint q (fun j=>(hq j).2.1) hqT
  have hConj₀:∀j z,Jout (q j) z∈cap d y H e→
      fn (g (q j)) (Jout (q j) z)=Jout (q j) (criticalIter d aModel z):=by
    intro j z hz
    rw[(hQout _ (hq j).2.1).2.2.2.1 (subset_closure hz)]
    simp[conjugateIter]
  have hConj₁:∀j z,B.J (p j) z∈U₁→
      fn (q j) (B.J (p j) z)=B.J (p j) (criticalIter d aModel z):=by
    intro j z hz
    have hzV:B.J (p j) z∈V:=B.sub hz
    rw[←fn_tanRestrict_eq hV _ (subset_closure hzV),
      ←fn_tanRestrict_eq B.sub _ (subset_closure hz),←(hq j).1.1,
      B.ret _ (hpBall j) _ (subset_closure hz),(B.J (p j)).symm_apply_apply]
  have hRoom₁:∀z,greenPotential d aModel z≤eMid→Hstar z∈U₁:=by
    intro z hz
    change greenPotential d aModel (Hstar.symm (Hstar z))<e₁
    rw[Hstar.symm_apply_apply]
    exact hz.trans_lt hMidE₁
  have hAll:=actual_fixed_moved_local_leaf_fixedness hd hy haModel hH hH0 hHstar0 hX hX0 hBase
    ha' haa hah hhb hbc had hce heh hLow hPlateau hHigh P hqstar hHighstar
    (fun j=>hOP (hq j).2.1) hΦJ
    (fun j=>(hQout _ (hq j).2.1).1) (fun j=>B.Jqc _ (hpBall j))
    (fun j=>(hQout _ (hq j).2.1).2.1) (fun j=>B.Jzero _ (hpBall j))
    hJ₀Lim hJ₁Lim hJ₁Inv
    (fun j=>(hQout _ (hq j).2.1).2.2.1) (fun j=>B.hybrid _ (hpBall j))
    hConj₀ hU₁ (B.sub.trans hV) hConj₁
    (fun j=>(hQout _ (hq j).2.1).2.2.2.2.1)
    (fun j=>(hQout _ (hq j).2.1).2.2.2.2.2)
    hcMid hMidE hRoom hRoom₁
  obtain ⟨j,hj⟩:=hAll.exists
  exact (hq j).1.2 hj
end GeneralMultibrot.ActualPrimitiveFixedMovedLocalClassInclusion
