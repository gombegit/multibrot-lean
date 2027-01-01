/- Actual selected normalized beta-window pair at a genuine
positive phase. The relative return, exact divided angles,
compact material, actual local hybrid conjugacy and physical
host membership instantiate the paired inside reference. -/
module
public import GeneralMultibrot.ActualDLReferenceMatchedHostPair
public import GeneralMultibrot.ActualDLContextFiniteConjugacy
public import GeneralMultibrot.ActualDLBetaWindowHost

@[expose] public section
open Set Filter Topology Function Complex Metric unitInterval
open GeneralMultibrot
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDLPhysicalWindowFromModel GeneralMultibrot.ActualDLPhysicalMarkContext
open GeneralMultibrot.ActualDLContextFiniteConjugacy GeneralMultibrot.ActualDLBetaWindowHost
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualRayStripPullback
noncomputable section
namespace GeneralMultibrot.ActualDLReferenceRayArm
set_option maxHeartbeats 2400000

/-- True relative beta inverse windows: the source zero-bin
vertex, target zero-bin vertex, and beta endpoint are all
literal physical ones. The local host pair has the exact
original return of period p*s and matching physical parameter. -/
theorem actual_H4_context_beta_host_reference_pair {d p q:ℕ}{hd:2 ≤ d}{c a:ℂ}
    (C:Context d p q hd c a)(s:ℕ)
    (V:ℕ → RaySector hd a){A B:ℝ}(hA:A<0)(hB:0<B)
    (hAL:∀t,(V t).A=A/(d:ℝ)^t)(hBL:∀t,(V t).B=B/(d:ℝ)^t)
    (hV:∀t,criticalIter d a (V (t+1)).x=(V t).x)
    {β:ℂ}(hβ:criticalIter d a β=β)(hβ0:(0:ℝ)∈landingAngles d hd a β)
    (hβS:β∈(V (s+1)).reg)(hβT:β∈(V 1).reg)(hβne:(V 1).x≠β)
    (hNest:(V (s+1)).reg⊆(V 1).reg)
    {Ω D E W:Set ℂ}(hΩ:IsOpen Ω)(hD:IsOpen D)(hE:IsOpen E)(hW:IsOpen W)
    (hKW:C.K⊆W)(hKΩ:C.K\{C.H.symm β}⊆Ω)(hDW:D⊆W)(hEW:E⊆W)
    {g:ℂ → ℂ}
    (hg:ContinuousOn g E)(hgD:MapsTo g E D)
    (hgF:∀z∈E,((criticalIter d c)^[p])^[s] (g z)=z)
    (hFinj:InjOn ((criticalIter d c)^[p])^[s] D)
    (hβD:C.H.symm β∈D)(hβE:C.H.symm β∈E)
    (hDbase:D⊆C.H.symm '' (V 1).reg)(hEbase:E⊆C.H.symm '' (V 1).reg)
    (hBij:BijOn ((criticalIter d c)^[p])^[s]
      (C.H.symm '' (closure (V (s+1)).reg∩filledJuliaSet d a))
      (C.H.symm '' (closure (V 1).reg∩filledJuliaSet d a))):
    ∃u v:ℂ,∃Γ:Path (C.H.symm (V (s+1)).x) u,∃Λ:Path (C.H.symm (V 1).x) v,
      ∃γ:Path u (C.H.symm β),∃lp:Path v (C.H.symm β),
      (∀t:I,((criticalIter d c)^[p])^[s] (Γ t)=Λ t ∧ ((criticalIter d c)^[p])^[s] (γ t)=lp t)∧
      (∀t:I,0<t → Γ t∈Ω\C.K ∧ Λ t∈Ω\C.K)∧
      (∀t:I,γ t∈D ∧ lp t∈E)∧
      (∀t:I,0<t → (Γ.trans γ) t∈(C.H.symm '' (V 1).reg)∩W∧
        (Λ.trans lp) t∈(C.H.symm '' (V 1).reg)∩W)∧
      InjOn Γ (Icc (0:I) ⟨1/4,by norm_num,by norm_num⟩)∧
      InjOn Λ (Icc (0:I) ⟨1/4,by norm_num,by norm_num⟩):=by
  let F:ℂ → ℂ:=((criticalIter d c)^[p])^[s]
  let S:=V (s+1)
  let T:=V 1
  let α:=C.H.symm β
  let M:=C.H.symm '' (closure S.reg∩filledJuliaSet d a)
  let Q:=C.H.symm '' (closure T.reg∩filledJuliaSet d a)
  have hMd:M⊆C.K:=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=hz
    have hwIm:w∈C.H '' C.K:=C.Himg.symm ▸ hw.2
    obtain ⟨v,hv,he⟩:=hwIm
    rw [←he,C.H.symm_apply_apply];exact hv
  have hQd:Q⊆C.K:=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=hz
    have hwIm:w∈C.H '' C.K:=C.Himg.symm ▸ hw.2
    obtain ⟨v,hv,he⟩:=hwIm
    rw [←he,C.H.symm_apply_apply];exact hv
  have ha:=C.ha
  obtain ⟨U,hU,hKU,hCon⟩:=actual_context_finite_conjugacy C s
  have hF:Continuous F:=(LittleReturnGeometry.return_continuous d c p).iterate s
  have hβFix:(criticalIter d a)^[s] β=β:=Function.iterate_fixed hβ _
  have hβK:β∈filledJuliaSet d a:=by
    have h:=completedRay_green hd ha (show Tendsto (fun t=>physicalStrip hd a (t,0)) (𝓝[>] 0) (𝓝 β) from by
      simp only [physicalStrip_eq_angle_ray];exact hβ0) 0 le_rfl
    have h':greenPotential d a β=0:=by simpa [completedRay,extendLanding] using h
    by_contra hn;exact (greenPotential_pos_of_not_mem_filled hd hn).ne' h'
  have hαM:α∈M:=mem_image_of_mem _ ⟨subset_closure hβS,hβK⟩
  have hFα:F α=α:=C.H.injective (by rw [hCon _ (hKU (hMd hαM)) s le_rfl,show C.H α=β from C.H.apply_symm_apply _,hβFix])
  have hOnly:∀z∈M,F z=α → z=α:=fun z hz he=>hBij.injOn hz hαM (he.trans hFα.symm)
  have hMark:∀t:ℕ,(criticalIter d a)^[t] (V (t+1)).x=(V 1).x:=by
    intro t;induction t with
    | zero=>rfl
    | succ t ih=>rw [iterate_succ_apply,hV];exact ih
  have hAng:T.A=(d:ℝ)^s*S.A+(0:ℤ):=by
    dsimp [S,T];rw [hAL,hAL]
    simp only [pow_one,Int.cast_zero,add_zero,pow_succ]
    have hd0:(d:ℝ)≠0:=by positivity
    have hp0:(d:ℝ)^s≠0:=pow_ne_zero _ hd0
    field_simp
  have hS0:(0:ℝ)∈Ioo S.A S.B:=by dsimp [S];rw [hAL,hBL];exact ⟨div_neg_of_neg_of_pos hA (by positivity),div_pos hB (by positivity)⟩
  have hT0:(0:ℝ)∈Ioo T.A T.B:=by dsimp [T];rw [hAL,hBL];exact ⟨div_neg_of_neg_of_pos hA (by positivity),div_pos hB (by positivity)⟩
  have hSL:Tendsto (fun t=>physicalStrip hd a (t,S.A)) (𝓝[>] 0) (𝓝 S.x):=by simp only [physicalStrip_eq_angle_ray];exact S.Al
  have hβL:Tendsto (fun t=>physicalStrip hd a (t,0)) (𝓝[>] 0) (𝓝 β):=by simp only [physicalStrip_eq_angle_ray];exact hβ0
  exact actual_H4_matched_inside_host_pair ha S T C.H C.Himg hU hΩ hD hE hW hDW hEW s hF
    (fun z hz=>hCon z hz s le_rfl) hg hgD hgF hFinj hAng (by simp)
    ⟨le_rfl,S.AB.le⟩ hS0 ⟨le_rfl,T.AB.le⟩ hT0 (hMark s) hβFix hβS hβT hSL hβL hβD hβE hβne
    ((isCompact_filledJuliaSet hd a).inter_left isClosed_closure |>.image C.H.symm.continuous)
    (fun z hz=>⟨hKU (hMd hz),hKW (hMd hz)⟩) (hQd.trans hKW)
    (fun z hz=>hKΩ ⟨hMd hz.1,hz.2⟩) (fun z hz=>hKΩ ⟨hQd hz.1,hz.2⟩)
    hOnly hNest hDbase hEbase

end GeneralMultibrot.ActualDLReferenceRayArm
