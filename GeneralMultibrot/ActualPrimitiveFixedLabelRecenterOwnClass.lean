/- Fixed-label eligible incoming samples. Recenter their genuine
corrected limit exactly as in the moving-label argument, but compare
against the ACTUAL already chosen fixed projector J itself (not a
new moving family). Raw interior equality is unnecessary. -/
module
public import GeneralMultibrot.ActualPrimitiveFiniteIncomingRecenterBranches
public import GeneralMultibrot.ActualPrimitiveCanonicalSameMatingBase
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMovingRecenterCandidate
open GeneralMultibrot.ActualPrimitiveMovingRecenterStrictRoom
open GeneralMultibrot.ActualPrimitiveMovingRecenterRawSubsequence
open GeneralMultibrot.ActualPrimitiveMovingLabelIdempotenceHigh
open GeneralMultibrot.ActualPrimitiveFiniteIncomingRecenterBranches
open GeneralMultibrot.ActualPrimitiveCanonicalSameMatingBase
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveExteriorMating
namespace GeneralMultibrot.ActualPrimitiveFixedLabelRecenterOwnClass
set_option autoImplicit false
set_option maxHeartbeats 7000000

theorem actual_fixed_label_recenter_own_class
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    {X:Set ℂ}{q₀:Tan d X}(hBase:EqOn (fn q₀) (conjugateIter d y H) X)
    {a' a h b c e:ℝ}(ha':0<a')(haa:a'<a)(hah:a<h)(hhb:h<b)(hbc:b<c)
    (had:a<c/(d:ℝ))(hce:c/(d:ℝ)<e)(heh:e<h)
    {χ:ℂ→ℝ}(hLow:∀z,matedGreen d y H z≤a'→χ z=0)
    (hPlateau:∀z,matedGreen d y H z∈Icc a b→χ z=1)
    (hHigh:∀z,c≤matedGreen d y H z→χ z=0)
    (P:Projection d y H X q₀ a' a h b c e χ)
    {q:ℕ→Tan d X}(hq:∀j,q j∈ball q₀ P.ε)(hqLim:Tendsto q atTop (𝓝 q₀))
    (T:IncomingBranch d hd y (fun _:ℕ=>y) H X q)
    (hRoom:∀w∈closure (cap d y H e),
      Real.exp (matedGreen d y T.H₁ w)<Real.exp T.ξ∧Real.exp (matedGreen d y H w)<T.t):
    ∃φ:ℕ→ℕ,StrictMono φ∧∀ᶠ j in atTop,
      P.proj (q (φ j))=tanRestrict P.sub (q (φ j)):=by
  let W:=cap d y H e
  have he:0<e:=(div_pos (ha'.trans (haa.trans (hah.trans (hhb.trans hbc)))) (by positivity)).trans hce
  obtain ⟨hWo,hWs,hWb,hWcompact,hWcl,hW0⟩:=actual_mated_open_cap hd hy H he
  have hOld:∀ᶠ j in atTop,∀z,T.J j z∈W→ greenPotential d y z<T.ξ:=by
    filter_upwards[actual_recenter_narrow_physical_room_strict hd
      (tendsto_const_nhds:Tendsto (fun _:ℕ=>y) atTop (𝓝 y)) T.JrawI T.R₁core T.R₁ext
      hWcompact (fun w hw=>(hRoom w hw).1)] with j hj z hz
    exact Real.exp_lt_exp.mp (hj z hz)
  let V(j:ℕ):Set ℂ:={w|w∈W∧greenPotential d y ((T.J j).symm w)<T.ξ}
  have hConjV:∀j z,T.J j z∈V j→fn (q j) (T.J j z)=T.J j (criticalIter d y z):=by
    intro j z hz
    exact T.conj j z (P.sub hz.1) (by simpa using hz.2)
  have hJE:∀z∉filledJuliaSet d y,Joint (fun j=>⇑(T.J j)) T.H₁ z:=by
    intro z hz;unfold Joint;rw[←T.R₁ext z hz];exact T.Jraw z
  have hJEI:∀z∉filledJuliaSet d y,Joint (fun j=>⇑((T.J j).symm)) T.H₁.symm (T.H₁ z):=by
    intro z hz
    unfold Joint
    rw[T.H₁.symm_apply_apply,←T.R₁ext z hz]
    have he:=T.JrawI (T.R₁ z)
    unfold Joint at he
    rwa[T.R₁.symm_apply_apply] at he
  obtain ⟨E,γ,hE,hEQ,hEhy,hEext,hEInv,hEconj⟩:=
    actual_moving_recenter_candidate hd hy (fun _=>hy) tendsto_const_nhds
      T.core T.align T.Bqc T.BK T.Jqc T.JK T.BId T.Bhy T.Jhy
      T.J0 T.Jcore T.formula hJE hJEI T.comm hConjV
  obtain ⟨σ,S,κ,hσ,hS,hSJoint,hSInv,hSExt,hSCore,hSRoom⟩:=
    actual_recenter_subsequence_narrow_room hd hy tendsto_const_nhds hH0
      (one_le_mul_of_one_le_of_one_le T.Lpos T.Kpos) (fun j=>(hEQ j).1)
      (fun j=>(hEQ j).2.1) (fun j=>(hEQ j).2.2.1) hEext hWcompact (fun w hw=>(hRoom w hw).2)
  have hCurr:∀ᶠ j in atTop,∀z,E (σ j) z∈W→fn (q (σ j)) (E (σ j) z)=E (σ j) (criticalIter d y z):=by
    filter_upwards[hSRoom,hσ.tendsto_atTop.eventually hOld] with j hjNew hjOld z hz
    have ht:=hjNew z hz
    have hEqE:E (σ j) z=T.J (σ j) (T.B (σ j) z):=by rw[hE];rfl
    have hzOld:T.J (σ j) (T.B (σ j) z)∈W:=hEqE ▸ hz
    have hV:E (σ j) z∈V (σ j):=by
      refine ⟨hz,?_⟩
      rw[hEqE,(T.J (σ j)).symm_apply_apply]
      exact hjOld _ hzOld
    exact hEconj _ _ hV ht
  obtain ⟨N,hN⟩:=eventually_atTop.1 hCurr
  let τ(j:ℕ):ℕ:=j+N
  have hτ:StrictMono τ:=fun i j hij=>Nat.add_lt_add_right hij _
  let φ:=σ∘τ
  have hφ:StrictMono φ:=hσ.comp hτ
  have hNewRaw:∀z,Joint (fun j=>⇑(E (φ j))) S z:=
    fun z=>(hSJoint z).at (hτ.tendsto_atTop.comp tendsto_fst) tendsto_snd
  have hNewInv:∀z,Joint (fun j=>⇑((E (φ j)).symm)) S.symm z:=
    fun z=>(hSInv z).at (hτ.tendsto_atTop.comp tendsto_fst) tendsto_snd
  obtain ⟨hM,hΦJ,hΦI,hPJ,hPJI⟩:=P.seq (fun j=>q (φ j)) (fun j=>hq (φ j)) (hqLim.comp hφ.tendsto_atTop)
  let e':ℝ:=(c/(d:ℝ)+e)/2
  have hce':c/(d:ℝ)<e':=by dsimp[e'];linarith
  have he'e:e'<e:=by dsimp[e'];linarith
  have he'b:e'<b:=he'e.trans (heh.trans hhb)
  have hConjP:∀j z,P.J (q (φ j)) z∈W→
      fn (P.proj (q (φ j))) (P.J (q (φ j)) z)=P.J (q (φ j)) (criticalIter d y z):=by
    intro j z hz
    rw[P.ret _ (hq (φ j)) _ (subset_closure hz),(P.J (q (φ j))).symm_apply_apply]
  have hL:∀j z,c/(d:ℝ)<greenPotential d y z→
      P.L (q (φ j)) (P.J (q (φ j)) z)=P.Φ (q (φ j)) (H (cross d hd y y z)):=by
    intro j z hz
    rw[P.Leq _ (hq (φ j))]
    have hc:0<c:=ha'.trans (haa.trans (hah.trans (hhb.trans hbc)))
    have hExt:z∉filledJuliaSet d y:=by
      intro hZ;rw[greenPotential_zero_of_mem_filled hd hZ] at hz
      exact (not_lt_of_ge (div_pos hc (by positivity)).le) hz
    rw[actual_cross_same_exterior hd hy hExt,id_eq]
  have hFinal:=actual_moving_label_idempotence_high hd hy
    (fun _=>hy) tendsto_const_nhds hH hH0 ha' haa had hbc hce' he'e he'b P.sub hBase
    (fun j=>P.Φqc _ (hq (φ j))) (fun j=>P.Jqc _ (hq (φ j))) (fun j=>(hEQ (φ j)).1)
    (fun j=>P.Jzero _ (hq (φ j))) (fun j=>(hEQ (φ j)).2.2.1)
    (fun j=>P.hybrid _ (hq (φ j))) (fun j=>hEhy (φ j))
    hPJ hNewRaw hNewInv rfl hSCore (fun _ _=>rfl) hSExt hΦJ
    (fun j z hz=>(P.matching _ (hq (φ j)) z hz).2.1)
    (fun j=>P.Φeq _ (hq (φ j))) hLow hPlateau hHigh hL (fun j=>P.Lhol _ (hq (φ j)))
    hConjP (fun j=>hN _ (by dsimp[τ];omega))
  exact ⟨φ,hφ,hFinal.mono (fun j hj=>hj.1)⟩
end GeneralMultibrot.ActualPrimitiveFixedLabelRecenterOwnClass
