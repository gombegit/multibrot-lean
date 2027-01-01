/- Actual moved boundary-label seed/weight chart. The canonical rank
scalar is selected on its arbitrarily small TRUE cap; the exact
finite ladder lifts its fixedness to the comparison cap. The original
moved projector need not be a genuine new fixed-label projector. -/
module
public import GeneralMultibrot.ActualPrimitiveCanonicalProjectionLiftHeight
public import GeneralMultibrot.ActualPrimitiveActualAttractingCanonicalSeedFull
public import GeneralMultibrot.ActualPrimitiveConstructedTripleLargeRankProjection
public import GeneralMultibrot.ActualPrimitiveFixedMovedLocalClassInclusion
public import GeneralMultibrot.ActualPrimitiveMatedJetNormalization
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Asymptotics Function
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatedJetNormalization
open GeneralMultibrot.ActualPrimitiveExteriorMating
open GeneralMultibrot.ActualPrimitiveCanonicalProjectionLiftHeight
open GeneralMultibrot.ActualPrimitiveActualAttractingCanonicalSeedFull
open GeneralMultibrot.ActualPrimitiveConstructedTripleLargeRankProjection
open GeneralMultibrot.ActualPrimitiveFixedMovedLocalClassInclusion
namespace GeneralMultibrot.ActualPrimitiveFixedMovedAttractingScalarSeed
set_option autoImplicit false
set_option maxHeartbeats 10000000

private theorem normalized_jet {d:ℕ}(hd:0<d){g:ℂ→ℂ}(hg:AnalyticAt ℂ g 0)
    (hN:Nrm d g):iteratedDeriv d g 0=(d.factorial:ℂ):=by
  let R:ℂ→ℂ:=fun z=>g z-g 0-z^d
  have hR:AnalyticAt ℂ R 0:=(hg.sub analyticAt_const).sub (analyticAt_id.pow d)
  have hOrd:((d+1:ℕ):ℕ∞)≤analyticOrderAt R 0:=by
    have he:=hR.analyticOrderAt_le_of_isBigO hN
    rw[show (fun z:ℂ=>z^(d+1))=(id:ℂ→ℂ)^(d+1) from rfl,
      analyticOrderAt_pow analyticAt_id,analyticOrderAt_id] at he
    simpa using he
  have hRder:iteratedDeriv d R 0=0:=(natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hR).1 hOrd d (by omega)
  change iteratedDeriv d ((fun z=>g z-g 0)-(fun z:ℂ=>z^d)) 0=0 at hRder
  rw[iteratedDeriv_sub (f := fun z => g z - g 0) (g := fun z : ℂ => z ^ d) (hg.sub analyticAt_const).contDiffAt (analyticAt_id.pow d).contDiffAt,
    actual_iteratedDeriv_sub_critical_value g hd,iteratedDeriv_fun_pow_zero,if_pos rfl] at hRder
  exact sub_eq_zero.1 hRder

theorem actual_fixed_moved_attracting_scalar_seed
    {d:ℕ}(hd:2≤d){y aModel:ℂ}(hy:y∈multibrotSet d)(haModel:aModel∈multibrotSet d)(ha0:aModel≠0)
    {w:ℂ}(hw:criticalIter d aModel w=w)(hw0:w≠0)(hAtt:‖(d:ℂ)*w^(d-1)‖<1)
    {H Hstar:ℂ≃ₜℂ}{βH βstar:BeltramiCoeff}
    (hH:IsQCAnalytic H βH)(hH0:H 0=0)(hHstar0:Hstar 0=0)
    (hStarQC:IsQCAnalytic Hstar βstar)
    (hStarHy:∀ᵐ z:ℂ,z∈filledJuliaSet d aModel→DifferentiableAt ℂ Hstar z)
    {X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)(hXb:Bornology.IsBounded X)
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
    (hStar:EqOn (fn qstar) (conjugateIter d aModel Hstar) (cap d y H e))
    {eMid ξext:ℝ}(hcMid:c/(d:ℝ)<eMid)(hMidExt:eMid<ξext)(hMidE:eMid<e)
    (hRoomExt:cap d aModel Hstar ξext⊆cap d y H e):
    ∃Fj:Tan d X→ℂ,AnalyticAt ℂ Fj qstar∧Fj qstar=0∧fderiv ℂ Fj qstar≠0∧
      (∀ᶠ q in 𝓝 qstar,Fj q=0→ g q=tanRestrict P.sub q)∧
      ∃s>0,∃hV:cap d aModel Hstar s⊆X,
      ∃ξfix μ:Tan d (cap d aModel Hstar s)→ℂ,
        AnalyticAt ℂ ξfix (tanRestrict hV qstar)∧ξfix (tanRestrict hV qstar)=Hstar w∧
        (∀ᶠ q in 𝓝 (tanRestrict hV qstar),fn q (ξfix q)=ξfix q∧ξfix q∈cap d aModel Hstar s)∧
        (∀q,μ q=deriv (fn q) (ξfix q))∧
        AnalyticAt ℂ μ (tanRestrict hV qstar)∧μ (tanRestrict hV qstar)=(d:ℂ)*w^(d-1)∧
        (∀q,Fj q=μ (tanRestrict hV q)-(d:ℂ)*w^(d-1)):=by
  have haM:aModel∈multibrotSet d:=haModel
  have hc:0<c:=(ha'.trans haa).trans (hah.trans (hhb.trans hbc))
  have hm:0<eMid:=(div_pos hc (by positivity)).trans hcMid
  let ξ:ℝ:=(eMid+ξext)/2
  let r:ℝ:=(ξ+ξext)/2
  have hξ:0<ξ:=by dsimp[ξ];linarith
  have hMidξ:eMid<ξ:=by dsimp[ξ];linarith
  have hξr:ξ<r:=by dsimp[r,ξ];linarith
  have hrExt:r<ξext:=by dsimp[r,ξ];linarith
  let V:=cap d aModel Hstar r
  obtain ⟨hVo,hVs,hVb,hVk,hVcl,hVzero⟩:=actual_mated_open_cap hd haM Hstar (hξ.trans hξr)
  have hV0:(0:ℂ)∈V:=hHstar0 ▸ hVzero
  have hVext:closure V⊆cap d aModel Hstar ξext:=fun z hz=>(hVcl hz).trans_lt hrExt
  have hV:V⊆X:=subset_closure.trans (hVext.trans (hRoomExt.trans P.sub))
  have hVcap:cap d aModel Hstar ξ⊆V:=fun z hz=>hz.trans hξr
  let qV:=tanRestrict hV qstar
  have hBaseV:EqOn (fn qV) (conjugateIter d aModel Hstar) (closure V):=by
    intro z hz
    rw[fn_tanRestrict_eq hV qstar hz]
    exact hStar (hRoomExt (hVext hz))
  have hExtHol:DifferentiableOn ℂ (conjugateIter d aModel Hstar) (cap d aModel Hstar ξext):=
    ((fn_diff qstar).1.mono (hRoomExt.trans P.sub)).congr (fun z hz=>(hStar (hRoomExt hz)).symm)
  have hJet:iteratedDeriv d (conjugateIter d aModel Hstar) (Hstar 0)=(d.factorial:ℂ):=by
    rw[hHstar0]
    have hEq:(fn qV)=ᶠ[𝓝 (0:ℂ)]conjugateIter d aModel Hstar:=
      Filter.eventually_of_mem (hVo.mem_nhds hV0) (fun z hz=>hBaseV (subset_closure hz))
    rw[←hEq.iteratedDeriv_eq d]
    exact normalized_jet (by omega) ((fn_diff qV).1.analyticAt (hVo.mem_nhds hV0))
      (fn_nrm (by omega) hVo hV0 qV)
  obtain ⟨ξfix,μ,hξfix,hξfix0,hξEq,hμFormula,hμ,hμ0,hμD,E,hE,hSmallFix⟩:=
    actual_attracting_canonical_scalar_seed_full hd haM ha0 hw hw0 hAtt hStarQC hHstar0 hStarHy
      hVo hV0 hVb qV (hBaseV.mono subset_closure) hξ hVcap
  let ζ:ℝ:=min (ξ/2) (E/2)
  have hζ:0<ζ:=lt_min (half_pos hξ) (half_pos hE)
  have hζξ:ζ<ξ:=(min_le_left _ _).trans_lt (half_lt_self hξ)
  have hζE:ζ<E:=(min_le_right _ _).trans_lt (half_lt_self hE)
  have hζcap:cap d aModel Hstar ζ⊆V:=fun z hz=>hVcap (hz.trans hζξ)
  obtain ⟨Es,Ht,Bnd,Cnd,A',A,Ch,hEp,hE21,hE10,hE0,hA',hA,hOrd,hC0,hC1,hC2,hCh,
    A0,B0,C0,Γ,hComp₀,hRet₀,hComp₁,hRet₁⟩:=
    actual_constructed_triple_large_rank_projection hd haM hStarQC hHstar0 hStarHy
      hVo hV0 qV (hBaseV.mono subset_closure) hJet hζ hζcap
  let eMid₀:ℝ:=(Cnd 0/(d:ℝ)+Es 0)/2
  have hSmall₁:Cnd 0/(d:ℝ)<eMid₀:=by dsimp[eMid₀];linarith[(hOrd 0).2.2.2.2.2]
  have hSmall₂:eMid₀<Es 0:=by dsimp[eMid₀];linarith[(hOrd 0).2.2.2.2.2]
  have hSmall₃:eMid₀<Bnd 0:=hSmall₂.trans ((hOrd 0).2.1.trans (hOrd 0).2.2.1)
  have hFixA:=hSmallFix hA' hA (hOrd 0).2.2.2.2.1 (hOrd 0).2.2.2.1
    hSmall₁ hSmall₂ hSmall₃ ((hE0.trans hζE).le)
    (hCh 0).2.2.1 (hCh 0).2.2.2.1 (hCh 0).2.2.2.2 A0
  let «λ»:ℂ:=(d:ℂ)*w^(d-1)
  let Ψ:Tan d V→ℂ:=fun p=>μ p-«λ»
  have hΨ:AnalyticAt ℂ Ψ qV:=hμ.sub analyticAt_const
  have hΨ0:Ψ qV=0:=sub_eq_zero.2 hμ0
  have hDΨ:fderiv ℂ Ψ qV=fderiv ℂ μ qV:=by
    exact ((hμ.differentiableAt.hasFDerivAt.sub_const «λ»)).fderiv
  let ρ:=tanRestrict (d:=d) hV
  have hΨX:AnalyticAt ℂ (Ψ∘ρ) qstar:=hΨ.comp (ρ.analyticAt _)
  have hΨX0:(Ψ∘ρ) qstar=0:=hΨ0
  have hΨXD:fderiv ℂ (Ψ∘ρ) qstar≠0:=by
    rw[(hΨ.differentiableAt.hasFDerivAt.comp qstar ρ.hasFDerivAt).fderiv,hDΨ]
    exact hμD hXb hV
  have he0ξ:Es 0<ξ:=hE0.trans hζξ
  let T:ℝ:=(max eMid (Es 0)+ξ)/2
  have hTMid:eMid<T:=by dsimp[T];nlinarith[le_max_left eMid (Es 0),max_lt hMidξ he0ξ]
  have hTE:Es 0<T:=by dsimp[T];nlinarith[le_max_right eMid (Es 0),max_lt hMidξ he0ξ]
  have hTξ:T<ξ:=by dsimp[T];linarith[max_lt hMidξ he0ξ]
  have hId:(tanRestrict (d:=d) (Subset.rfl:V⊆V))=(ContinuousLinearMap.id ℂ (Tan d V)):=by
    ext p z
    rfl
  have hId0:tanRestrict (d:=d) (Subset.rfl:V⊆V) qV=qV:=by rw[hId];rfl
  let A0':Projection d aModel Hstar V (tanRestrict (Subset.rfl:V⊆V) qV)
      A' A (Ht 0) (Bnd 0) (Cnd 0) (Es 0) (Ch 0):=A0
  obtain ⟨h1,b1,c1,χ1,L,hL⟩:=actual_canonical_projection_lift_height
    hd haM hStarQC hHstar0 hStarHy hVo hV0 (Subset.rfl:V⊆V) qV
    (hBaseV.mono subset_closure) hJet
    hA' hA (hEp 0) (hOrd 0).2.1 (hOrd 0).2.2.1 (hOrd 0).2.2.2.1
    (hC0.trans hζξ) (hOrd 0).2.2.2.2.2 (hOrd 0).2.2.2.2.1 hTE hTξ hVcap
    (hCh 0).1 (hCh 0).2.1 (hCh 0).2.2.1 (hCh 0).2.2.2.1 (hCh 0).2.2.2.2 A0'
  have hL':∀ᶠ p in 𝓝 qV,(A0.proj p=tanRestrict A0.sub p↔L.proj p=tanRestrict L.sub p):=by
    filter_upwards[hL] with p hp
    exact hp
  have hLbig:∀ᶠ q in 𝓝 qstar,Ψ (ρ q)=0→
      L.proj (tanRestrict hV q)=tanRestrict L.sub (tanRestrict hV q):=by
    have hv:Tendsto ρ (𝓝 qstar) (𝓝 qV):=ρ.continuous.continuousAt.tendsto
    filter_upwards[hv.eventually hFixA,hv.eventually hL'] with q hq hq'
    exact fun hz=>hq'.1 (hq hz)
  have hRoom:∀z,greenPotential d aModel z≤eMid→Hstar z∈cap d y H e:=by
    intro z hz
    apply hRoomExt
    change greenPotential d aModel (Hstar.symm (Hstar z))<ξext
    rw[Hstar.symm_apply_apply]
    exact hz.trans_lt hMidExt
  have hBig:=actual_fixed_moved_local_class_inclusion hd hy haM
    hH hH0 hHstar0 hX hX0 hBase ha' haa hah hhb hbc had hce heh
    hLow hPlateau hHigh P hqstar hHighstar hO hqO hOP g Jout βout Lout
    hQout hJoint hV L hcMid hMidE hTMid hRoom
  refine ⟨Ψ∘ρ,hΨX,hΨX0,hΨXD,?_,?_⟩
  · filter_upwards[hLbig,hBig] with q hq hq'
    exact fun hz=>hq' (hq hz)
  · exact ⟨r,hξ.trans hξr,hV,ξfix,μ,hξfix,hξfix0,hξEq,hμFormula,hμ,hμ0,fun _=>rfl⟩
end GeneralMultibrot.ActualPrimitiveFixedMovedAttractingScalarSeed
