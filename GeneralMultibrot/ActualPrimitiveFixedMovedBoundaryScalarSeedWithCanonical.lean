/- Actual moved boundary-label seed/weight chart. The canonical rank
scalar is selected on its arbitrarily small TRUE cap; the exact
finite ladder lifts its fixedness to the comparison cap. The original
moved projector need not be a genuine new fixed-label projector. -/
module
public import GeneralMultibrot.ActualPrimitiveCanonicalProjectionLiftHeight
public import GeneralMultibrot.ActualPrimitiveBoundaryNondegenerateAnyCommonScalar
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
open GeneralMultibrot.ActualPrimitiveBoundaryNondegenerateAnyCommonScalar
open GeneralMultibrot.ActualPrimitiveFixedMovedLocalClassInclusion
namespace GeneralMultibrot.ActualPrimitiveFixedMovedBoundaryScalarSeedWithCanonical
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

theorem actual_fixed_moved_boundary_scalar_seed_with_canonical
    {d:ℕ}(hd:2≤d){y aModel:ℂ}(hy:y∈multibrotSet d)(haModel:aModel∈frontier (multibrotSet d))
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
      ∃s E₁ A' A H₁ B₁ C₁:ℝ,∃Ch:ℂ→ℝ,
        0<E₁∧E₁<H₁∧H₁<B₁∧B₁<C₁∧C₁<s∧0<A'∧A'<A∧A<C₁/(d:ℝ)∧C₁/(d:ℝ)<E₁∧
        ContDiff ℝ 1 Ch∧(∀z,Ch z∈Icc (0:ℝ) 1)∧
        (∀z,matedGreen d aModel Hstar z≤A'→Ch z=0)∧
        (∀z,matedGreen d aModel Hstar z∈Icc A B₁→Ch z=1)∧
        (∀z,C₁≤matedGreen d aModel Hstar z→Ch z=0)∧
        ∃hU:cap d aModel Hstar s⊆X,
        ∃B0:Projection d aModel Hstar (cap d aModel Hstar s) (tanRestrict hU qstar)
          A' A H₁ B₁ C₁ E₁ Ch,
        ∃Ψ:Tan d (cap d aModel Hstar s)→ℂ,
          AnalyticAt ℂ Ψ (tanRestrict hU qstar)∧Ψ (tanRestrict hU qstar)=0∧
          (∀{Z:Set ℂ},Bornology.IsBounded Z→∀hUZ:cap d aModel Hstar s⊆Z,
            (fderiv ℂ Ψ (tanRestrict hU qstar)).comp (tanRestrict hUZ)≠0)∧
          (∀ᶠ q in 𝓝 (tanRestrict hU qstar),Ψ q=0↔B0.proj q=tanRestrict B0.sub q)∧
          (∀q,Fj q=Ψ (tanRestrict hU q)):=by
  have haM:aModel∈multibrotSet d:=(isClosed_multibrotSet d).frontier_subset haModel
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
  obtain ⟨E,Ht,Bnd,Cnd,A',A,Ch,hEp,hE21,hE10,hE0,hA',hA,hOrd,hC0,hC1,hC2,hCh,
    A0,B0,C0,Γ,hComp₀,hRet₀,hComp₁,hRet₁,Ψ,hΨ,hΨ0,hDΨ,hDΨV,hDΨAll,hΨClass⟩:=
    actual_boundary_nondegenerate_any_common_scalar hd haModel hStarQC hHstar0 hStarHy
      hVo hVb hV0 hξ (hξr.trans hrExt) hVcap hVext hExtHol qV hBaseV hJet
  let U:=cap d aModel Hstar (E 0)
  have hUV:U⊆V:=A0.sub
  have hUX:U⊆X:=hUV.trans hV
  let ρ:=tanRestrict (d:=d) hUX
  have hρbase:ρ qstar=tanRestrict A0.sub qV:=by
    apply Subtype.ext
    ext z
    rfl
  have hΨX:AnalyticAt ℂ (Ψ∘ρ) qstar:= (hρbase.symm ▸ hΨ).comp (ρ.analyticAt _)
  have hΨX0:(Ψ∘ρ) qstar=0:=by simpa[Function.comp_def,hρbase] using hΨ0
  have hΨXD:fderiv ℂ (Ψ∘ρ) qstar≠0:=by
    have hd':HasFDerivAt Ψ (fderiv ℂ Ψ (ρ qstar)) (ρ qstar):=
      (hρbase.symm ▸ hΨ).differentiableAt.hasFDerivAt
    rw[(hd'.comp qstar ρ.hasFDerivAt).fderiv,hρbase]
    exact hDΨAll hXb hUX
  have hΨCls:∀ᶠ q in 𝓝 qstar,Ψ (ρ q)=0→B0.proj (ρ q)=tanRestrict B0.sub (ρ q):=by
    have ht:Tendsto ρ (𝓝 qstar) (𝓝 (tanRestrict A0.sub qV)):=by
      rw[←hρbase];exact ρ.continuous.continuousAt.tendsto
    exact (ht.eventually hΨClass).mono fun q hq=>hq.1
  have he1ξ:E 1<ξ:=hE10.trans hE0
  let T:ℝ:=(max eMid (E 1)+ξ)/2
  have hTMid:eMid<T:=by dsimp[T];nlinarith[le_max_left eMid (E 1),max_lt hMidξ he1ξ]
  have hTE:E 1<T:=by dsimp[T];nlinarith[le_max_right eMid (E 1),max_lt hMidξ he1ξ]
  have hTξ:T<ξ:=by dsimp[T];linarith[max_lt hMidξ he1ξ]
  obtain ⟨h1,b1,c1,χ1,L,hL⟩:=actual_canonical_projection_lift_height
    hd haM hStarQC hHstar0 hStarHy hVo hV0 hUV qV (hBaseV.mono subset_closure) hJet
    hA' hA (hEp 1) (hOrd 1).2.1 (hOrd 1).2.2.1 (hOrd 1).2.2.2.1
    (hC1.trans hE0) (hOrd 1).2.2.2.2.2 (hOrd 1).2.2.2.2.1 hTE hTξ hVcap
    (hCh 1).1 (hCh 1).2.1 (hCh 1).2.2.1 (hCh 1).2.2.2.1 (hCh 1).2.2.2.2 B0
  have hLbig:∀ᶠ q in 𝓝 qstar,Ψ (ρ q)=0→
      L.proj (tanRestrict hV q)=tanRestrict L.sub (tanRestrict hV q):=by
    have hv:Tendsto (tanRestrict (d:=d) hV) (𝓝 qstar) (𝓝 qV):=
      (tanRestrict hV).continuous.continuousAt.tendsto
    filter_upwards[hΨCls,hv.eventually hL] with q hq hq'
    have he:tanRestrict A0.sub (tanRestrict hV q)=ρ q:=by
      apply Subtype.ext
      ext z
      rfl
    rw[he] at hq'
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
  · let Bcanon:Projection d aModel Hstar U (ρ qstar) A' A (Ht 1) (Bnd 1) (Cnd 1) (E 1) (Ch 1):=
      B0
    refine ⟨E 0,E 1,A',A,Ht 1,Bnd 1,Cnd 1,Ch 1,hEp 1,(hOrd 1).2.1,
      (hOrd 1).2.2.1,(hOrd 1).2.2.2.1,hC1,hA',hA,(hOrd 1).2.2.2.2.1,
      (hOrd 1).2.2.2.2.2,(hCh 1).1,(hCh 1).2.1,(hCh 1).2.2.1,
      (hCh 1).2.2.2.1,(hCh 1).2.2.2.2,hUX,Bcanon,Ψ,?_,?_,?_,?_,?_⟩
    · exact hΨ
    · exact hΨ0
    · intro Z hZ hUZ
      exact hDΨAll hZ hUZ
    · exact hΨClass
    · intro q
      rfl
end GeneralMultibrot.ActualPrimitiveFixedMovedBoundaryScalarSeedWithCanonical
