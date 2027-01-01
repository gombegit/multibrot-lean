/- Genuine actual normalized beta windows and the selected fixed
old star-cover inverse give the complete paired physical host
reference, including the exact physical connector through the
common divider. The old whole phase punctured host, actual
closed-window bijection and true local inverse component
discharge all auxiliary geometric inputs. -/
module
public import GeneralMultibrot.ActualDLReferenceContextBetaPair
public import GeneralMultibrot.ActualDLReferenceLocalSectionNeighborhood
@[expose] public section
open Set Filter Topology Function Complex Metric unitInterval
open GeneralMultibrot
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDLBetaWindowHost
open GeneralMultibrot.ActualDLReferenceRayArm GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualSectorSimplyConnected
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1900000

theorem actual_H4_physical_context_host_pair {d p q:ℕ}{hd:2 ≤ d}{c a:ℂ}
    (C:Context d p q hd c a)(s:ℕ)
    (V:ℕ → RaySector hd a){A B:ℝ}(hA:A<0)(hB:0<B)
    (hAL:∀t,(V t).A=A/(d:ℝ)^t)(hBL:∀t,(V t).B=B/(d:ℝ)^t)
    (hV:∀t,criticalIter d a (V (t+1)).x=(V t).x)
    {β:ℂ}(hβ:criticalIter d a β=β)(hβ0:(0:ℝ)∈landingAngles d hd a β)
    (hβV:∀t,β∈(V t).reg)(hβne:(V 0).x≠β)
    (hNo:∀t,(V t).x≠a)(hCf:∀t,a∉(V t).reg)
    (hNest:(V (s+1)).reg⊆(V 1).reg)
    {Ω W X Y Z:Set ℂ}(hΩ:IsOpen Ω)(hW:IsOpen W)
    (hKW:C.K⊆W)(hKΩ:C.K\{C.H.symm β}⊆Ω)
    (hX:IsOpen X)(hZ:IsOpen Z)(hZY:Z⊆Y)(hZc:IsPreconnected Z)
    (hFM:MapsTo ((criticalIter d c)^[p])^[s] X Y)(hCov:IsCoveringMap hFM.restrict)
    {g:ℂ → ℂ}(hg:ContinuousOn g Z)(hgm:MapsTo g Z X)
    (hgF:∀z∈Z,((criticalIter d c)^[p])^[s] (g z)=z)
    (hαZ:C.H.symm β∈Z)(hgα:g (C.H.symm β)=C.H.symm β):
    ∃u v:ℂ,∃Γ:Path (C.H.symm (V (s+1)).x) u,∃Λ:Path (C.H.symm (V 1).x) v,
      ∃γ:Path u (C.H.symm β),∃lp:Path v (C.H.symm β),
      (∀t:I,((criticalIter d c)^[p])^[s] (Γ t)=Λ t ∧ g (lp t)=γ t)∧
      (∀t:I,0<t → Γ t∈Ω\C.K ∧ Λ t∈Ω\C.K)∧
      (∀t:I,γ t∈Z∩W ∧ lp t∈Z∩W)∧
      (∀t:I,0<t → (Γ.trans γ) t∈(C.H.symm '' (V 1).reg)∩W∧
        (Λ.trans lp) t∈(C.H.symm '' (V 1).reg)∩W)∧
      InjOn Γ (Icc (0:I) ⟨1/4,by norm_num,by norm_num⟩)∧
      InjOn Λ (Icc (0:I) ⟨1/4,by norm_num,by norm_num⟩):=by
  let F:=((criticalIter d c)^[p])^[s]
  let α:=C.H.symm β
  let Z₀:=W∩(C.H.symm ''(V 1).reg)
  have hVL:Tendsto (fun t=>physicalStrip hd a (t,(V 1).A)) (𝓝[>] 0) (𝓝 (V 1).x):=by
    simp only [physicalStrip_eq_angle_ray];exact (V 1).Al
  have hVR:Tendsto (fun t=>physicalStrip hd a (t,(V 1).B)) (𝓝[>] 0) (𝓝 (V 1).x):=by
    simp only [physicalStrip_eq_angle_ray];exact (V 1).Bl
  have hVo:IsOpen (V 1).reg:=(actual_closed_pair_line hd C.ha hVL hVR).1.isOpen_compl.connectedComponentIn
  have hZ₀o:IsOpen Z₀:=hW.inter (C.H.symm.isOpenMap _ hVo)
  have hβK:β∈filledJuliaSet d a:=periodicPoint_bounded_orbit ⟨one_pos,hβ⟩
  have hαK:α∈C.K:=by
    obtain ⟨v,hv,he⟩:=(C.Himg.symm ▸ hβK : β∈C.H ''C.K)
    change C.H.symm β∈C.K;rw [←he,C.H.symm_apply_apply];exact hv
  have hαZ₀:α∈Z₀:=⟨hKW hαK,mem_image_of_mem _ (hβV 1)⟩
  have hFc:Continuous F:=(LittleReturnGeometry.return_continuous d c p).iterate s
  obtain ⟨D,E,hD,hE,hαD,hαE,hDZ,hEZ,hgD,hFi⟩:=actual_H4_local_section_neighborhoods
    hX hZ hZY hZc hFM hFc.continuousOn hCov hg hgm hgF hαZ hgα hZ₀o hαZ₀
  have hAL':∀t,(V t).A<0:=fun t=>by rw [hAL];exact div_neg_of_neg_of_pos hA (by positivity)
  have hBL':∀t,0<(V t).B:=fun t=>by rw [hBL];exact div_pos hB (by positivity)
  have hA':∀t,(V (t+1)).A=(V t).A/(d:ℝ):=by intro t;rw [hAL,hAL,pow_succ,div_div]
  have hB':∀t,(V (t+1)).B=(V t).B/(d:ℝ):=by intro t;rw [hBL,hBL,pow_succ,div_div]
  have hHost:(C.H.symm ''(closure (V 1).reg∩filledJuliaSet d a))\{α}⊆Ω:=by
    rintro z ⟨⟨w,hw,rfl⟩,hne⟩
    apply hKΩ
    obtain ⟨v,hv,he⟩:=(C.Himg.symm ▸ hw.2 : w∈C.H ''C.K)
    exact ⟨by rw [←he,C.H.symm_apply_apply];exact hv,hne⟩
  have hBij:=(actual_context_beta_window_inverse_host C hβ0 hβ V hAL' hBL' hA' hB' hβV hNo hCf s hHost).2.2.2.1
  have hβ1:(V 1).x≠β:=by intro he;exact hβne ((hV 0).symm.trans (by rw [he,hβ]))
  obtain ⟨u,v,Γ,Λ,γ,lp,hF,hNear,hConn,hInside,hInj₀,hInj₁⟩:=actual_H4_context_beta_host_reference_pair C s V hA hB hAL hBL hV
    hβ hβ0 (hβV (s+1)) (hβV 1) hβ1 hNest hΩ hD hE hW hKW hKΩ
    (fun z hz=>(hDZ hz).2.1) (fun z hz=>(hEZ hz).2.1) (hg.mono (hEZ.trans inter_subset_left))
    hgD (fun z hz=>hgF _ (hEZ hz).1) hFi hαD hαE
    (fun z hz=>(hDZ hz).2.2) (fun z hz=>(hEZ hz).2.2) hBij
  exact ⟨u,v,Γ,Λ,γ,lp,fun t=>⟨(hF t).1,hFi (hgD (hConn t).2) (hConn t).1
    ((hgF _ (hEZ (hConn t).2).1).trans (hF t).2.symm)⟩,
    hNear,fun t=>⟨⟨(hDZ (hConn t).1).1,(hDZ (hConn t).1).2.1⟩,
      ⟨(hEZ (hConn t).2).1,(hEZ (hConn t).2).2.1⟩⟩,hInside,hInj₀,hInj₁⟩

end GeneralMultibrot.ActualDLRealAttachment
