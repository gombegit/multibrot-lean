/- Actual H4 zero exclusion at the LONG depth. The selected
raw proper lower access alone supplies its genuine physical
ordinary mark and terminal window; an already positive old
prefix is NOT assumed. The deepest window is disjoint from
the entire original bush, by the actual first contact and
the true disjointness of R0 from every deeper window.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualDLRawLongZeroExclusion
public import GeneralMultibrot.ActualDLH4ZeroReferenceNativePhase
public import GeneralMultibrot.ActualDLOriginalLongMarkerWindow
public import GeneralMultibrot.ActualDLH4NativeLongWindow
public import GeneralMultibrot.ActualALTopologicalEndTransport
public import GeneralMultibrot.ActualDLPhysicalRegistryCohort
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLPhysicalExactWindowBand
open GeneralMultibrot.ActualDLPhysicalWindowTerminal GeneralMultibrot.ActualALTopologicalEndTransport
open GeneralMultibrot.ExteriorWinding GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualALMeasuredSelection GeneralMultibrot.ActualDLContextFatBundle
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualDynamicalSectorSeparation (completedRay)
open GeneralMultibrot.ActualGRLocalReturnShrink (MarkedReturnData)
namespace GeneralMultibrot.ActualDLRealAttachment
set_option autoImplicit false
set_option maxHeartbeats 2700000

theorem actual_H4_raw_canonical_phase
    {U E:Set ℂ}(A:RingCoordinates U E)(RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    {h:ℝ}{P F:ℂ→ℂ}(C:EndTransport P A.P F h A.h)
    {J K:Set ℝ}{H:ℝ}(β:ProperIdealPath h 0 H J K)(γ:C(I,ℂ))
    (hTrace:∀r∈Ioo (0:I) 1,γ r=F (P (β.path r)))
    :Tendsto (A.theta∘(γ∘Set.projIcc 0 1 zero_le_one))
      (𝓝[>] (0:ℝ)) (𝓝 (RA.axisPhase (C.k (β.path 0).re))) :=by
  let pr:ℝ→I:=Set.projIcc 0 1 zero_le_one
  let z:ℝ→ℂ:=β.path∘pr
  let v:ℝ→ℂ:=γ∘pr
  let x:ℝ:=(β.path 0).re
  have hpr:pr 0=(0:I):=projIcc_of_mem _ (by norm_num)
  have hzc:Continuous z:=β.path.continuous.comp continuous_projIcc
  have hvc:Continuous v:=γ.continuous.comp continuous_projIcc
  have hz0:z 0=(x:ℂ):=by
    change β.path (pr 0)=(x:ℂ)
    rw[hpr]
    apply Complex.ext <;> simp[x,β.start.2]
  have hInt:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),pr t∈Ioo (0:I) 1:=by
    filter_upwards[Ioo_mem_nhdsGT one_pos] with t ht
    rw [show pr t=(⟨t,ht.1.le,ht.2.le⟩:I) from projIcc_of_mem _ ⟨ht.1.le,ht.2.le⟩]
    exact ht
  have hzi:∀ᶠ t in 𝓝[>] (0:ℝ),z t∈S h:=hInt.mono fun t ht=>β.interior _ ht
  have hz:Tendsto z (𝓝[>] (0:ℝ)) (𝓝[S h] (x:ℂ)):=by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,hzi⟩
    rw [←hz0]
    exact hzc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hC:Tendsto (C.T∘z) (𝓝[>] (0:ℝ)) (𝓝[S A.h] (C.k x:ℂ)):=
    tendsto_nhdsWithin_iff.2 ⟨(C.low x).comp hz,hzi.mono (fun _ ht=>C.m ht)⟩
  have hMark:Tendsto (A.theta∘v) (𝓝[>] (0:ℝ)) (𝓝 (RA.axisPhase (C.k x))):=by
    have hexp: Tendsto (fun t:ℝ=>exp (RA.l (C.T (z t)))) (𝓝[>] (0:ℝ))
        (𝓝 (RA.axisPhase (C.k x))):=
      (continuous_exp.tendsto _).comp ((actual_reflected_ordinary_log_limit RA (C.k x)).comp hC)
    apply hexp.congr'
    filter_upwards [hInt] with t ht
    have hz':z t∈S h:=β.interior _ ht
    change exp (RA.l (C.T (z t)))=A.theta (γ (pr t))
    rw [RA.le _ (C.m hz'),C.c _ hz',hTrace _ ht]
    rfl
  exact hMark

/-- Local collar reflection on an arbitrary raw access; no
noncut or local simplicity assumption, nor positive split. -/
theorem actual_H4_raw_native_phase_reflection
    {d t e:ℕ}{c:ℂ}{Y K E B:Set ℂ}(A:FilledEnd Y K)(hEc:IsCompact E)
    (D:RingCoordinates A.D (A.H ''E))(C:RingCoordinates A.D (A.H ''B))
    (G:NativeReturnData (d:=d) (t:=t) (e:=e) (c:=c) A D C)
    (RD:ReflectedOrdinaryEnd D.theta D.P D.h)
    (R₀:ReflectedOrdinaryEnd G.source.theta G.source.P G.source.h)
    {z u:ℂ}(Γ:Path z u)(hz:z∈E)
    (hΓ:∀v:I,0<v→Γ v∈Eᶜ)
    {a₀:ℝ}(hOrd:Tendsto (D.theta∘A.H∘Γ.extend) (𝓝[>] (0:ℝ))
       (𝓝 (RD.axisPhase (G.Es.k a₀)))) :
    Tendsto (G.source.theta∘Γ.extend) (𝓝[>] (0:ℝ))
       (𝓝 (R₀.axisPhase a₀)):=by
  have hU:G.I.U∈𝓝 z:=G.I.openU.mem_nhds (G.I.containsK hz)
  have hG:Γ.extend 0=z:=by simp
  have hNear:Γ.extend⁻¹'G.I.U∈𝓝 (0:ℝ):=
    Γ.continuous_extend.continuousAt.preimage_mem_nhds (hG.symm ▸ hU)
  obtain ⟨δ,hδ,hBall⟩:=Metric.mem_nhds_iff.1 hNear
  let r:ℝ:=min (δ/2) (1/2)
  have hr:0<r:=lt_min (half_pos hδ) (by norm_num)
  have hrδ:r<δ:=(min_le_left _ _).trans_lt (half_lt_self hδ)
  have hr1:r≤1:=(min_le_right _ _).trans (by norm_num)
  let v:I:=⟨r,hr.le,hr1⟩
  let Λ:Path z (Γ v):=(Γ.subpath 0 v).cast Γ.source.symm rfl
  let shortParam:I→I:=fun t=>Icc.convexComb (0:I) v t
  have hshortParam(t:I):((shortParam t):ℝ)=(t:ℝ)*r:=by simp [shortParam,v,Icc.coe_convexComb]
  have hΛ(t:I):Λ t=Γ (shortParam t):=rfl
  have hshortParampos(t:I)(ht:0<t):0<shortParam t:=by
    have ht':0<(t:ℝ):=ht
    change 0<((shortParam t):ℝ)
    rw [hshortParam]
    exact mul_pos ht' hr
  have hshortParamle(t:I):((shortParam t):ℝ)≤r:=by rw [hshortParam];exact mul_le_of_le_one_left hr.le t.2.2
  have hΛU:∀t:I,Λ t∈G.I.U:=by
    intro t
    rw [hΛ]
    have hB:((shortParam t):ℝ)∈Metric.ball (0:ℝ) δ:=by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (shortParam t).2.1]
      exact (hshortParamle t).trans_lt hrδ
    have h:=hBall hB
    change Γ.extend ((shortParam t):ℝ)∈G.I.U at h
    rwa [Path.extend_apply Γ (shortParam t).2] at h
  have hΛout:∀t:I,0<t→Λ t∈Eᶜ:=by
    intro t ht
    rw [hΛ]
    exact hΓ _ (hshortParampos t ht)
  have hScale:Tendsto (fun t:ℝ=>r*t) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=
    actual_positive_scale_lower_nhds hr
  have hL:Tendsto (D.theta∘A.H∘Λ.extend) (𝓝[>] (0:ℝ)) (𝓝 (RD.axisPhase (G.Es.k a₀))):=by
    apply (hOrd.comp hScale).congr'
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have htR:r*t∈Icc (0:ℝ) 1:=⟨mul_nonneg hr.le ht.1.le,(mul_le_of_le_one_right hr.le ht.2.le).trans hr1⟩
    change D.theta (A.H (Γ.extend (r*t)))=D.theta (A.H (Λ.extend t))
    rw [Path.extend_apply Γ htR,Path.extend_apply Λ ⟨ht.1.le,ht.2.le⟩,hΛ]
    apply congrArg (fun v:I=>D.theta (A.H (Γ v)))
    apply Subtype.ext
    rw [hshortParam]
    ring

  have hΛL:=actual_H4_reference_phase_reflect_local G.I.openU hEc G.source D R₀ RD G.Es Λ hz
    (fun t ht=>⟨hΛU t,hΛout t ht.1⟩) hL
  have hi:0<r⁻¹:=inv_pos.mpr hr
  apply (hΛL.comp (actual_positive_scale_lower_nhds hi)).congr'
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  have htR:t∈Icc (0:ℝ) 1:=⟨ht.1.le,ht.2.le.trans hr1⟩
  have hv:r⁻¹*t∈Icc (0:ℝ) 1:=⟨mul_nonneg hi.le ht.1.le,(inv_mul_le_one₀ hr).2 ht.2.le⟩
  change G.source.theta (Λ.extend (r⁻¹*t))=G.source.theta (Γ.extend t)
  rw [Path.extend_apply Λ hv,Path.extend_apply Γ htR,hΛ]
  apply congrArg (fun v:I=>G.source.theta (Γ v))
  apply Subtype.ext
  rw [hshortParam]
  field_simp [hr.ne'] <;> ring


/-- The physical initial terminal of the raw canonical proper
access is off the WHOLE original base in the long alternative.
Uses the same native return calibration and fixed genuine zero
marker, independently of existence of any positive prefix. -/
theorem actual_H4_native_raw_long_off_base
    {d p q s:ℕ}{hd:2≤d}{c:ℂ}
    (hc:c∈multibrotSet d)
    {O:MarkedReturnData d p c}{N:MarkedReturnData d (p*q) c}
    (F:OriginalFatStagePacket (hd:=hd) O N)(k:Fin p)
    {Y K E:Set ℂ}(hD:36<d^s)(Win:OriginalLongWindow (s:=s) F k E hD)
    (A:FilledEnd Y K)
    (hEc:IsCompact E)(hEG:E⊆filledJuliaSet d c)
    (hBc:IsCompact (actualFlower N.L k))(hBG:actualFlower N.L k⊆filledJuliaSet d c)
    (D:RingCoordinates A.D (A.H ''E))(B:RingCoordinates A.D (A.H ''actualFlower N.L k))
    (G:NativeReturnData (d:=d) (t:=p*s) (e:=d^s) (c:=c) A D B)
    (RD:ReflectedOrdinaryEnd D.theta D.P D.h)
    (R₀:ReflectedOrdinaryEnd G.source.theta G.source.P G.source.h)
    (R₁:ReflectedOrdinaryEnd G.target.theta G.target.P G.target.h)
    {a₀ η₀:ℝ}(hRef:G.Es.k a₀=η₀)
    (hZero:Tendsto (G.source.theta∘completedRay hd c (Win.P ⟨0,by omega⟩).A (Win.P ⟨0,by omega⟩).x)
      (𝓝[>] (0:ℝ)) (𝓝 (R₀.axisPhase a₀)))
    {h H:ℝ}{P ρ:ℂ→ℂ}(C:EndTransport P D.P ρ h D.h)
    {J L:Set ℝ}(β:ProperIdealPath h 0 H J L){z u:ℂ}(Γ:Path z u)
    (hz:z∈E)(hΓ:∀t:I,0<t→Γ t∈Eᶜ)
    (hTrace:∀r∈Ioo (0:I) 1,A.H (Γ r)=ρ (P (β.path r)))
    (hBand:|G.ν (C.k (β.path 0).re)-G.ν η₀|≤(18:ℝ)):
    z∉actualFlower N.L k:=by
  let γ:ContinuousMap I ℂ:=⟨A.H∘Γ, A.H.continuous.comp Γ.continuous⟩
  have hCanon:=actual_H4_raw_canonical_phase D RD C β γ hTrace
  have hOrd:Tendsto (D.theta∘A.H∘Γ.extend) (𝓝[>] (0:ℝ))
      (𝓝 (RD.axisPhase (C.k (β.path 0).re))):=by
    apply hCanon.congr'
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    change D.theta (A.H (Γ (Set.projIcc 0 1 zero_le_one t)))=D.theta (A.H (Γ.extend t))
    rw [Path.extend_apply Γ ⟨ht.1.le,ht.2.le⟩,
      show Set.projIcc 0 1 zero_le_one t=(⟨t,ht.1.le,ht.2.le⟩:I) from
        projIcc_of_mem _ ⟨ht.1.le,ht.2.le⟩]
  obtain ⟨a,ha⟩:=G.Es.ks (C.k (β.path 0).re)
  have hPhase:=actual_H4_raw_native_phase_reflection A hEc D B G RD R₀ Γ hz hΓ
    (show Tendsto (D.theta∘A.H∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (RD.axisPhase (G.Es.k a))) from
      ha.symm ▸ hOrd)
  obtain ⟨v,hv,_,hW⟩:=actual_exact_physical_integer_window_band (M:=18) hc (by omega) (by omega)
    hEc hEG hBc hBG G.I.openU G.I.containsK
    G.source G.target R₀ R₁ G.ret Win.Base Win.baseMember Win.P Win.W
    Win.pinj Win.marks Win.pW Win.Wmem Win.material Win.ordered Win.oneTurn Win.right Win.left Win.power
  have hEq:R₀.axisPhase v=R₀.axisPhase a₀:=tendsto_nhds_unique hv hZero
  have hW':=actual_window_band_shift_anchor G.source G.target R₀ G.ret hEq hW
  have hR:|G.ret.ν a-G.ret.ν a₀|≤(18:ℝ):=by
    rw [←ha,←hRef,G.calibrate,G.calibrate] at hBand
    exact (actual_integer_band_under_real_degree_one G.Et.km G.Et.kp (G.ret.ν a) (G.ret.ν a₀) 18).mp hBand
  have hExt:∀ᶠ t in 𝓝[>] (0:ℝ),Γ.extend t∈Eᶜ:=by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [Path.extend_apply Γ ⟨ht.1.le,ht.2.le⟩]
    exact hΓ _ ht.1
  have hLim:Tendsto Γ.extend (𝓝[>] (0:ℝ)) (𝓝 z):=by
    simpa only [Path.extend_zero] using (Γ.continuous_extend.continuousAt (x:=(0:ℝ))).tendsto.mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  have hWin:=actual_window_band_terminal G.source R₀ hLim hExt hPhase (hW' a hR)
  exact fun hb=>disjoint_left.1 (actual_DL_original_deep_window_disjoint_base F k (2*q+2) (by omega))
    hb (Win.deepest z hz hWin)

theorem actual_H4_native_raw_long_off_base_of_phase
    {d p q s:ℕ}{hd:2≤d}{c:ℂ}
    (hc:c∈multibrotSet d)
    {O:MarkedReturnData d p c}{N:MarkedReturnData d (p*q) c}
    (F:OriginalFatStagePacket (hd:=hd) O N)(k:Fin p)
    {Y K E:Set ℂ}(hD:36<d^s)(Win:OriginalLongWindow (s:=s) F k E hD)
    (A:FilledEnd Y K)
    (hEc:IsCompact E)(hEG:E⊆filledJuliaSet d c)
    (hBc:IsCompact (actualFlower N.L k))(hBG:actualFlower N.L k⊆filledJuliaSet d c)
    (D:RingCoordinates A.D (A.H ''E))(B:RingCoordinates A.D (A.H ''actualFlower N.L k))
    (G:NativeReturnData (d:=d) (t:=p*s) (e:=d^s) (c:=c) A D B)
    (RD:ReflectedOrdinaryEnd D.theta D.P D.h)
    (R₀:ReflectedOrdinaryEnd G.source.theta G.source.P G.source.h)
    (R₁:ReflectedOrdinaryEnd G.target.theta G.target.P G.target.h)
    {a₀ η₀:ℝ}(hRef:G.Es.k a₀=η₀)
    (hZero:Tendsto (G.source.theta∘completedRay hd c (Win.P ⟨0,by omega⟩).A (Win.P ⟨0,by omega⟩).x)
      (𝓝[>] (0:ℝ)) (𝓝 (R₀.axisPhase a₀)))
    {z u:ℂ}(Γ:Path z u)
    (hz:z∈E)(hΓ:∀t:I,0<t→Γ t∈Eᶜ)
    {η:ℝ}
    (hOrd:Tendsto (D.theta∘A.H∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (RD.axisPhase η)))
    (hBand:|G.ν η-G.ν η₀|≤(18:ℝ)):
    z∉actualFlower N.L k:=by
  obtain ⟨a,ha⟩:=G.Es.ks (η)
  have hPhase:=actual_H4_raw_native_phase_reflection A hEc D B G RD R₀ Γ hz hΓ
    (show Tendsto (D.theta∘A.H∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (RD.axisPhase (G.Es.k a))) from
      ha.symm ▸ hOrd)
  obtain ⟨v,hv,_,hW⟩:=actual_exact_physical_integer_window_band (M:=18) hc (by omega) (by omega)
    hEc hEG hBc hBG G.I.openU G.I.containsK
    G.source G.target R₀ R₁ G.ret Win.Base Win.baseMember Win.P Win.W
    Win.pinj Win.marks Win.pW Win.Wmem Win.material Win.ordered Win.oneTurn Win.right Win.left Win.power
  have hEq:R₀.axisPhase v=R₀.axisPhase a₀:=tendsto_nhds_unique hv hZero
  have hW':=actual_window_band_shift_anchor G.source G.target R₀ G.ret hEq hW
  have hR:|G.ret.ν a-G.ret.ν a₀|≤(18:ℝ):=by
    rw [←ha,←hRef,G.calibrate,G.calibrate] at hBand
    exact (actual_integer_band_under_real_degree_one G.Et.km G.Et.kp (G.ret.ν a) (G.ret.ν a₀) 18).mp hBand
  have hExt:∀ᶠ t in 𝓝[>] (0:ℝ),Γ.extend t∈Eᶜ:=by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [Path.extend_apply Γ ⟨ht.1.le,ht.2.le⟩]
    exact hΓ _ ht.1
  have hLim:Tendsto Γ.extend (𝓝[>] (0:ℝ)) (𝓝 z):=by
    simpa only [Path.extend_zero] using (Γ.continuous_extend.continuousAt (x:=(0:ℝ))).tendsto.mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  have hWin:=actual_window_band_terminal G.source R₀ hLim hExt hPhase (hW' a hR)
  exact fun hb=>disjoint_left.1 (actual_DL_original_deep_window_disjoint_base F k (2*q+2) (by omega))
    hb (Win.deepest z hz hWin)

end GeneralMultibrot.ActualDLRealAttachment
