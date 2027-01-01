/- Actual Fat-context instantiation of the Jordan half-reference pair.
Source and target proper halves stay in their true host complements
and share their fixed beta at the upper end. -/
module
public import GeneralMultibrot.ActualDLH4JordanMatchedReferenceSimple
public import GeneralMultibrot.ActualDLH4JordanMatchedReference
public import GeneralMultibrot.ActualDLReferenceActualContextHost
@[expose] public section
open Set Filter Topology Function Complex Metric unitInterval
open GeneralMultibrot
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDLBetaWindowHost
open GeneralMultibrot.ActualDLReferenceRayArm GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDLContextFiniteConjugacy
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment

theorem actual_H4_beta_host_pair_jordan_simple {d p q:ℕ}{hd:2≤d}{c a:ℂ}
    (C:Context d p q hd c a)(s:ℕ)
    (V:ℕ→RaySector hd a){A B:ℝ}(hA:A<0)(hB:0<B)
    (hAL:∀t,(V t).A=A/(d:ℝ)^t)(hBL:∀t,(V t).B=B/(d:ℝ)^t)
    (hV:∀t,criticalIter d a (V (t+1)).x=(V t).x)
    {β:ℂ}(hβ:criticalIter d a β=β)(hβ0:(0:ℝ)∈landingAngles d hd a β)
    (hβV:∀t,β∈(V t).reg)(hβne:(V 0).x≠β)
    (hNo:∀t,(V t).x≠a)(hCf:∀t,a∉(V t).reg)
    (hNest:(V (s+1)).reg⊆(V 1).reg)
    {Ω W X Y Z K Ephys:Set ℂ}(hΩ:TauCeti.IsJordanDomain Ω)(hW:IsOpen W)
    (hMW:C.H.symm ''(closure (V 1).reg∩filledJuliaSet d a)⊆W)
    (hKΩ:C.K\{C.H.symm β}⊆Ω)
    (hBetaFr:C.H.symm β∈frontier Ω)
    (hK:IsCompact K)(hKJ:K⊆C.K)(hBetaOut:C.H.symm β∉K)
    (hX:IsOpen X)(hZ:IsOpen Z)(hZY:Z⊆Y)(hZc:IsPreconnected Z)
    (hFM:MapsTo ((criticalIter d c)^[p])^[s] X Y)(hCov:IsCoveringMap hFM.restrict)
    {g:ℂ→ℂ}(hg:ContinuousOn g Z)(hgm:MapsTo g Z X)
    (hgF:∀z∈Z,((criticalIter d c)^[p])^[s] (g z)=z)
    (hαZ:C.H.symm β∈Z)(hgα:g (C.H.symm β)=C.H.symm β)
    (hEret:MapsTo ((criticalIter d c)^[p])^[s] Ephys K):
    ∃Γ:Path (C.H.symm (V (s+1)).x) (C.H.symm β),
      ∃Λ:Path (C.H.symm (V 1).x) (C.H.symm β),
      (∀t:I,((criticalIter d c)^[p])^[s] (Γ t)=Λ t)∧
      (∀t∈Ioo (0:I) 1,Λ t∈Ω\K)∧
      (∀t∈Ioo (0:I) 1,Γ t∈connectedComponentIn ((((criticalIter d c)^[p])^[s])⁻¹'Ω)
        (C.H.symm (V (s+1)).x)\Ephys)∧
      (∀t:I,0<t→ Γ t∈W∧Λ t∈W)∧
      (∀t:I,0<t→ Γ t∈C.H.symm '' (V 1).reg∧Λ t∈C.H.symm '' (V 1).reg)∧
      InjOn Γ (Icc (0:I) ⟨1/8,by norm_num,by norm_num⟩)∧
      InjOn Λ (Icc (0:I) ⟨1/8,by norm_num,by norm_num⟩):=by
  let F:=((criticalIter d c)^[p])^[s]
  let α:=C.H.symm β
  let Z₀:=W∩(C.H.symm ''(V 1).reg)
  let M:=C.H.symm ''(closure (V (s+1)).reg∩filledJuliaSet d a)
  let Q:=C.H.symm ''(closure (V 1).reg∩filledJuliaSet d a)
  have hMQ:M⊆Q:=image_mono (fun w hw=>⟨closure_mono hNest hw.1,hw.2⟩)
  have hVL:Tendsto (fun t=>physicalStrip hd a (t,(V 1).A)) (𝓝[>] 0) (𝓝 (V 1).x):=by
    simp only [physicalStrip_eq_angle_ray];exact (V 1).Al
  have hVR:Tendsto (fun t=>physicalStrip hd a (t,(V 1).B)) (𝓝[>] 0) (𝓝 (V 1).x):=by
    simp only [physicalStrip_eq_angle_ray];exact (V 1).Bl
  have hVo:IsOpen (V 1).reg:=(actual_closed_pair_line hd C.ha hVL hVR).1.isOpen_compl.connectedComponentIn
  have hZ₀o:IsOpen Z₀:=hW.inter (C.H.symm.isOpenMap _ hVo)
  have hβK:β∈filledJuliaSet d a:=periodicPoint_bounded_orbit ⟨one_pos,hβ⟩
  have hαM:α∈M:=mem_image_of_mem _ ⟨subset_closure (hβV _),hβK⟩
  have hαZ₀:α∈Z₀:=⟨hMW (hMQ hαM),mem_image_of_mem _ (hβV 1)⟩
  have hFc:Continuous F:=(LittleReturnGeometry.return_continuous d c p).iterate s
  obtain ⟨D,E,hD,hE,hαD,hαE,hDZ,hEZ,hgD,hFi⟩:=actual_H4_local_section_neighborhoods
    hX hZ hZY hZc hFM hFc.continuousOn hCov hg hgm hgF hαZ hgα hZ₀o hαZ₀
  have hAL':∀t,(V t).A<0:=fun t=>by rw [hAL];exact div_neg_of_neg_of_pos hA (by positivity)
  have hBL':∀t,0<(V t).B:=fun t=>by rw [hBL];exact div_pos hB (by positivity)
  have hA':∀t,(V (t+1)).A=(V t).A/(d:ℝ):=by intro t;rw [hAL,hAL,pow_succ,div_div]
  have hB':∀t,(V (t+1)).B=(V t).B/(d:ℝ):=by intro t;rw [hBL,hBL,pow_succ,div_div]
  have hQK:Q⊆C.K:=by
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨v,hv,he⟩:=(C.Himg.symm ▸ hw.2 : w∈C.H ''C.K)
    rw [←he,C.H.symm_apply_apply];exact hv
  have hHost:Q\{α}⊆Ω:=fun z hz=>hKΩ ⟨hQK hz.1,hz.2⟩
  obtain ⟨hMc,hMK,_,hBij,hFα,_,_,_⟩:=actual_context_beta_window_inverse_host
    C hβ0 hβ V hAL' hBL' hA' hB' hβV hNo hCf s hHost
  obtain ⟨U,hU,hKU,hCon⟩:=actual_context_finite_conjugacy C s
  have hOnly:∀z∈M,F z=α→z=α:=fun z hz he=>hBij.injOn hz hαM (he.trans hFα.symm)
  have hMark:∀t:ℕ,(criticalIter d a)^[t] (V (t+1)).x=(V 1).x:=by
    intro t;induction t with
    | zero=>rfl
    | succ t ih=>rw [iterate_succ_apply,hV];exact ih
  have hAng:(V 1).A=(d:ℝ)^s*(V (s+1)).A+(0:ℤ):=by
    rw [hAL,hAL]
    simp only [pow_one,Int.cast_zero,add_zero,pow_succ]
    have hd0:(d:ℝ)≠0:=by positivity
    have hp0:(d:ℝ)^s≠0:=pow_ne_zero _ hd0
    field_simp
  have hS0:(0:ℝ)∈Ioo (V (s+1)).A (V (s+1)).B:=⟨hAL' _,hBL' _⟩
  have hT0:(0:ℝ)∈Ioo (V 1).A (V 1).B:=⟨hAL' _,hBL' _⟩
  have hSL:Tendsto (fun t=>physicalStrip hd a (t,(V (s+1)).A)) (𝓝[>] 0) (𝓝 (V (s+1)).x):=by
    simp only [physicalStrip_eq_angle_ray];exact (V (s+1)).Al
  have hβL:Tendsto (fun t=>physicalStrip hd a (t,0)) (𝓝[>] 0) (𝓝 β):=by
    simp only [physicalStrip_eq_angle_ray];exact hβ0
  have hβ1:(V 1).x≠β:=by
    intro he;exact hβne ((hV 0).symm.trans (by rw [he,hβ]))
  have hTarget: C.H.symm (V 1).x∈Q:=mem_image_of_mem _ (((V 1).closed_filled C.ha).symm ▸ Or.inr (mem_singleton _))
  have hTargetΩ:C.H.symm (V 1).x∈Ω:=hHost ⟨hTarget,fun h=>hβ1 (C.H.symm.injective h)⟩
  obtain ⟨Γ,Λ,hMatch,hΛ,hW',hSector,hΓi,hΛi⟩:=
    actual_H4_matched_jordan_host_reference_simple C.ha (V (s+1)) (V 1) C.H C.Himg hU hΩ hD hE hW hK hKJ
      (fun z hz=>(hDZ hz).2.1) (fun z hz=>(hEZ hz).2.1) s hFc
      (fun z hz=>hCon z hz s le_rfl) (hg.mono (hEZ.trans inter_subset_left)) hgD
      (fun z hz=>hgF _ (hEZ hz).1) hFi hAng (by simp) ⟨le_rfl,(V (s+1)).AB.le⟩ hS0
      ⟨le_rfl,(V 1).AB.le⟩ hT0 (hMark s) (Function.iterate_fixed hβ s)
      (hβV _) (hβV _) hSL hβL hαD hαE hβ1 hBetaFr hBetaOut hTargetΩ hMc
      (fun z hz=>⟨hKU (hMK hz),hMW (hMQ hz)⟩) hMW
      (fun z hz=>hKΩ ⟨hMK hz.1,hz.2⟩) hHost hOnly hNest
      (fun z hz=>(hDZ hz).2.2) (fun z hz=>(hEZ hz).2.2)
  exact ⟨Γ,Λ,hMatch,hΛ,actual_H4_matched_half_reference_fine_host Γ Λ hMatch hTargetΩ hΛ hEret,hW',hSector,hΓi,hΛi⟩
end GeneralMultibrot.ActualDLRealAttachment
