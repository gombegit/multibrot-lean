/- Literal moving own-class upper inclusion after re-centering.
The old hybrid input is the actual original analytic return, in
its own positive Green collar. Transport the genuine centralizer
to the varying models, compose without changing the physical
cores, extract raw joint QC limits on a fixed exterior anchor,
and transfer the same physical W into BOTH true collars.
The resulting equality uses the very same P and moving projector
family, not a separately chosen projector at each parameter. -/
module
public import GeneralMultibrot.ActualPrimitiveMovingProjectionOwnClassHigh
public import GeneralMultibrot.ActualPrimitiveMovingRecenterRawSubsequence
public import GeneralMultibrot.ActualPrimitiveMovingRecenterStrictRoom
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMovingRecenterCandidate
open GeneralMultibrot.ActualPrimitiveMovingRecenterRawSubsequence
open GeneralMultibrot.ActualPrimitiveMovingRecenterStrictRoom
open GeneralMultibrot.ActualPrimitiveMovingProjectionOwnClassHigh
open GeneralMultibrot.ActualPrimitiveExteriorMating
open GeneralMultibrot.ActualDynamicalBoettcher (globalChi globalPhi)
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction (tanRestrict)
namespace GeneralMultibrot.ActualPrimitiveMovingRecenterOwnClassHigh
set_option autoImplicit false
set_option maxHeartbeats 7000000

theorem actual_moving_recenter_projector_own_class_high
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {labels:ℕ→ℂ}(hl:∀j,labels j∈multibrotSet d)
    (hll:Tendsto labels atTop (𝓝 y))
    {H C H₁:ℂ≃ₜℂ}{βH:BeltramiCoeff}
    (hH:IsQCAnalytic H βH)(hH0:H 0=0)
    (hCore:C ''filledJuliaSet d y=filledJuliaSet d y)
    (hCH:∀z,H₁ (C z)=H z)
    {X:Set ℂ}{q₀:Tan d X}(hBase:EqOn (fn q₀) (conjugateIter d y H) X)
    {a' a h b c e:ℝ}(ha':0<a')(haa:a'<a)(hah:a<h)(hhb:h<b)(hbc:b<c)
    (had:a<c/(d:ℝ))(hce:c/(d:ℝ)<e)(heh:e<h)
    {χ:ℂ→ℝ}(hLow:∀z,matedGreen d y H z≤a'→χ z=0)
    (hPlateau:∀z,matedGreen d y H z∈Icc a b→χ z=1)
    (hHigh:∀z,c≤matedGreen d y H z→χ z=0)
    (P:Projection d y H X q₀ a' a h b c e χ)
    {q:ℕ→Tan d X}(hq:∀j,q j∈ball q₀ P.ε)(hqLim:Tendsto q atTop (𝓝 q₀))
    {R:ℕ→ℂ≃ₜℂ}{G:ℂ≃ₜℂ}(hG0:G 0=0)
    (hR:∀z,Joint (fun j=>⇑(R j)) G z)
    (hGExt:∀z∉filledJuliaSet d y,G z=H z)
    {D:(ℕ×Tan d X)→ℂ≃ₜℂ}{u:(ℕ×Tan d X)→ℂ}
    (hD:∀ε>0,∀ᶠ i in atTop×ˢ𝓝 q₀,∀z,dist (D i z) z<ε)
    (hu:Tendsto u (atTop×ˢ𝓝 q₀) (𝓝 1))
    {g:ℕ→Tan d (cap d y H e)}
    (hData:∀j,∃Q:ℂ≃ₜℂ,∃β:BeltramiCoeff,∃L:ℂ→ℂ,
      IsQCAnalytic Q β∧Q 0=0∧
      (∀z,Q z=u (j,q j)*(D (j,q j) (R j z)-D (j,q j) (R j 0)))∧
      (∀ᵐ z:ℂ,z∈filledJuliaSet d (labels j)→DifferentiableAt ℂ Q z)∧
      EqOn (fn (g j)) (conjugateIter d (labels j) Q) (closure (cap d y H e))∧
      (∀z,c/(d:ℝ)<greenPotential d (labels j) z→
        L (Q z)=P.Φ (q j) (H (cross d hd (labels j) y z)))∧
      DifferentiableOn ℂ L (Q '' {z|c/(d:ℝ)<greenPotential d (labels j) z}))
    {B J:ℕ→ℂ≃ₜℂ}{βB βJ:ℕ→BeltramiCoeff}{K L t ξ:ℝ}
    (hK:1≤K)(hL:1≤L)
    (hB:∀j,IsQCAnalytic (B j) (βB j))(hBK:∀j,(βB j).K≤K)
    (hJ:∀j,IsQCAnalytic (J j) (βJ j))(hJK:∀j,(βJ j).K≤L)
    (hBId:∀j,EqOn (B j) id (filledJuliaSet d (labels j)))
    (hBhy:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d (labels j)→DifferentiableAt ℂ (B j) z)
    (hJhy:∀j,∀ᵐ z:ℂ,z∈filledJuliaSet d (labels j)→DifferentiableAt ℂ (J j) z)
    (hJ0:∀j,J j 0=0)
    {Kphys:ℕ→Set ℂ}(hJcore:∀j,J j ''filledJuliaSet d (labels j)=Kphys j)
    (hFormula:∀j,∀z∉filledJuliaSet d (labels j),
      B j z=globalChi d hd (labels j)
        (globalPhi d hd y (C (globalChi d hd y (globalPhi d hd (labels j) z)))))
    {R₁:ℂ≃ₜℂ}(hJraw:∀z,Joint (fun j=>⇑(J j)) R₁ z)
    (hJrawI:∀z,Joint (fun j=>⇑((J j).symm)) R₁.symm z)
    (hR₁ext:∀z∉filledJuliaSet d y,R₁ z=H₁ z)
    (hR₁core:R₁ ''filledJuliaSet d y=H₁ ''filledJuliaSet d y)
    (hComm:∀j z,Real.exp (greenPotential d (labels j) z)≤t→
      criticalIter d (labels j) (B j z)=B j (criticalIter d (labels j) z))
    (hConj:∀j z,J j z∈cap d y H e→ greenPotential d (labels j) z<ξ→
      fn (q j) (J j z)=J j (criticalIter d (labels j) z))
    (hOldRoom:∀w∈closure (cap d y H e),Real.exp (matedGreen d y H₁ w)<Real.exp ξ)
    (hNewRoom:∀w∈closure (cap d y H e),Real.exp (matedGreen d y H w)<t):
    ∃σ:ℕ→ℕ,StrictMono σ∧
      ∀ᶠ j in atTop,g (σ j)=tanRestrict P.sub (q (σ j))∧
        ∀z,c/(d:ℝ)<greenPotential d (labels (σ j)) z→
          P.Φ (q (σ j)) (H (cross d hd (labels (σ j)) y z))=
            u (σ j,q (σ j))*(D (σ j,q (σ j)) (R (σ j) z)-D (σ j,q (σ j)) (R (σ j) 0)):=by
  let W:=cap d y H e
  have he:0<e:=by
    have hdp:0<(d:ℝ):=by positivity
    have hc:0<c:=lt_trans (ha'.trans (haa.trans hah)) (hhb.trans hbc)
    exact (div_pos hc hdp).trans hce
  obtain ⟨hWo,hWs,hWb,hWcompact,hWcl,hW0⟩:=actual_mated_open_cap hd hy H he
  have hOld:∀ᶠ j in atTop,∀z,J j z∈W→ greenPotential d (labels j) z<ξ:=by
    filter_upwards[actual_recenter_narrow_physical_room_strict hd hll hJrawI hR₁core hR₁ext
      hWcompact hOldRoom] with j hj z hz
    exact Real.exp_lt_exp.mp (hj z hz)
  let V(j:ℕ):Set ℂ:={w:ℂ|w∈W∧greenPotential d (labels j) ((J j).symm w)<ξ}
  have hConjV:∀j z,J j z∈V j→fn (q j) (J j z)=J j (criticalIter d (labels j) z):=by
    intro j z hz
    exact hConj j z hz.1 (by simpa using hz.2)
  have hJE:∀z∉filledJuliaSet d y,Joint (fun j=>⇑(J j)) H₁ z:=by
    intro z hz
    unfold Joint
    rw[←hR₁ext z hz]
    exact hJraw z
  have hJEI:∀z∉filledJuliaSet d y,Joint (fun j=>⇑((J j).symm)) H₁.symm (H₁ z):=by
    intro z hz
    unfold Joint
    rw[H₁.symm_apply_apply,←hR₁ext z hz]
    have he:=hJrawI (R₁ z)
    unfold Joint at he
    rwa[R₁.symm_apply_apply] at he
  obtain ⟨E,γ,hE,hEQ,hEhy,hEext,hEInv,hEconj⟩:=
    actual_moving_recenter_candidate hd hy hl hll hCore hCH hB hBK hJ hJK hBId hBhy hJhy
      hJ0 hJcore hFormula hJE hJEI hComm hConjV
  have hKL:1≤L*K:=one_le_mul_of_one_le_of_one_le hL hK
  obtain ⟨σ,S,κ,hσ,hS,hSJoint,hSInv,hSExt,hSCore,hSRoom⟩:=
    actual_recenter_subsequence_narrow_room hd hy hll hH0 hKL (fun j=>(hEQ j).1)
      (fun j=>(hEQ j).2.1) (fun j=>(hEQ j).2.2.1) hEext hWcompact hNewRoom
  have hCurr:∀ᶠ j in atTop,∀z,E (σ j) z∈W→
      fn (q (σ j)) (E (σ j) z)=E (σ j) (criticalIter d (labels (σ j)) z):=by
    filter_upwards[hSRoom,hσ.tendsto_atTop.eventually hOld] with j hjNew hjOld z hz
    have ht:=hjNew z hz
    have hEqE:E (σ j) z=J (σ j) (B (σ j) z):=by rw[hE];rfl
    have hzOld:J (σ j) (B (σ j) z)∈W:=hEqE ▸ hz
    have hV:E (σ j) z∈V (σ j):=by
      refine ⟨hz,?_⟩
      rw[hEqE,(J (σ j)).symm_apply_apply]
      exact hjOld _ hzOld
    exact hEconj _ _ hV ht
  obtain ⟨N,hN⟩:=eventually_atTop.1 hCurr
  let τ(j:ℕ):ℕ:=j+N
  have hτ:StrictMono τ:=fun i j hij=>Nat.add_lt_add_right hij _
  let ψ:=σ∘τ
  have hψ:StrictMono ψ:=hσ.comp hτ
  have hNN(j:ℕ):N≤τ j:=by dsimp[τ];omega
  have reindex {F:ℕ→ℂ→ℂ}{S':ℂ→ℂ}(hJ:∀z,Joint F S' z):
      ∀z,Joint (fun j=>F (ψ j)) S' z:=fun z=>(hJ z).at
        (hψ.tendsto_atTop.comp tendsto_fst) tendsto_snd
  have hIdx:Tendsto (fun p:ℕ×Tan d X=>(ψ p.1,p.2))
      (atTop×ˢ𝓝 q₀) (atTop×ˢ𝓝 q₀):=
    (hψ.tendsto_atTop.comp tendsto_fst).prodMk tendsto_snd
  let D':(ℕ×Tan d X)→ℂ≃ₜℂ:=fun p=>D (ψ p.1,p.2)
  let u':(ℕ×Tan d X)→ℂ:=fun p=>u (ψ p.1,p.2)
  have hD':∀ε>0,∀ᶠ i in atTop×ˢ𝓝 q₀,∀z,dist (D' i z) z<ε:=
    fun eps he=>hIdx.eventually (hD eps he)
  have hu':Tendsto u' (atTop×ˢ𝓝 q₀) (𝓝 1):=hu.comp hIdx
  have hNewRaw:∀z,Joint (fun j=>⇑(E (ψ j))) S z:=
    fun z=>(hSJoint z).at (hτ.tendsto_atTop.comp tendsto_fst) tendsto_snd
  have hNewInv:∀z,Joint (fun j=>⇑((E (ψ j)).symm)) S.symm z:=
    fun z=>(hSInv z).at (hτ.tendsto_atTop.comp tendsto_fst) tendsto_snd
  refine ⟨ψ,hψ,?_⟩
  exact actual_moving_projector_own_class_on_diagonal_high hd hy (fun j=>hl (ψ j))
    (hll.comp hψ.tendsto_atTop) hH hH0 hBase ha' haa hah hhb hbc had hce heh hLow hPlateau hHigh P
    (fun j=>hq (ψ j)) (hqLim.comp hψ.tendsto_atTop) hG0 (reindex hR) hGExt
    (D:=D') (u:=u') hD' hu' (fun j=>hData (ψ j))
    (fun j=>(hEQ (ψ j)).1) (fun j=>(hEQ (ψ j)).2.2.1) (fun j=>hEhy (ψ j))
    hNewRaw hNewInv hSExt (fun j=>(hN _ (hNN j)))
end GeneralMultibrot.ActualPrimitiveMovingRecenterOwnClassHigh
