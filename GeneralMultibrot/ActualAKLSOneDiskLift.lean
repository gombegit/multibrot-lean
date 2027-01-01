/- The true QC induction step for a marked power-covering collar.
Interior distortion becomes max(K,Δ²), not K multiplied by Δ².
Everything is a global QC composition and the exterior bound
may grow; the sharp local calculation is on the actual disk. -/
module
public import GeneralMultibrot.ActualAKLSQCLocalDistortion
public import GeneralMultibrot.ActualAKLSBlaschkeBoundaryLift

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot.ActualAKLSQCLocalDistortion
open GeneralMultibrot.ActualAKLSPowerQCLift GeneralMultibrot.ActualAKLSLocalQCGlobal
open GeneralMultibrot.ActualUniformGRTubingQC
namespace GeneralMultibrot.ActualAKLSOneDiskLift
set_option maxHeartbeats 4200000

/-- One concrete collar ambient homeomorphism with conformal
outer part, inverse, actual round disk and center fixing. -/
structure Tube (s r Δ:ℝ) where
  A:ℂ≃ₜℂ
  b:NoWanderingDomains.BeltramiCoeff
  qc:NoWanderingDomains.IsQCAnalytic A b
  K:b.K ≤ Δ
  fix:∀z:ℂ,‖z‖ ≤ r → A z=z
  disk:BijOn A (ball (0:ℂ) 1) (ball 0 1)
  outer:∀z:ℂ,s < ‖z‖→‖z‖ < 1 → DifferentiableAt ℂ A z
  inverseOuter:∀z:ℂ,s < ‖A.symm z‖→‖A.symm z‖ < 1 → DifferentiableAt ℂ A.symm z

lemma ratio_bound_mono {K L:ℝ}(hK:1 ≤ K)(hKL:K ≤ L):
    (K-1)/(K+1) ≤ (L-1)/(L+1):=by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith

lemma tube_inverse_fixed {s r Δ:ℝ}(T:Tube s r Δ){z:ℂ}(hz:‖z‖ ≤ r):T.A.symm z=z:=by
  apply T.A.injective
  rw [T.A.apply_symm_apply,T.fix z hz]

lemma tube_inverse_disk {s r Δ:ℝ}(T:Tube s r Δ){z:ℂ}(hz:z∈ball (0:ℂ) 1):
    T.A.symm z∈ball (0:ℂ) 1:=by
  obtain ⟨w,hw,he⟩:=T.disk.surjOn hz
  rwa [←he,T.A.symm_apply_apply]

theorem actual_one_marked_disk_lift_of_power {d:ℕ}(hd:2 ≤ d){s r Δ K:ℝ}
    (hs:0 < s)(hs₁:s < 1)(hr:s^d < r)(hr₁:r < 1)(hΔ:1 ≤ Δ)(hK:1 ≤ K)
    (A B:Tube s r Δ)
    {H:ℂ→ℂ}{bH:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H bH)
    (hHD:BijOn H (ball (0:ℂ) 1) (ball 0 1))
    (hHfix:∀z:ℂ,‖z‖ ≤ r → H z=z)(hHi:DiskDistortion H K)
    {L:ℂ→ℂ}{bL:NoWanderingDomains.BeltramiCoeff}(hL:NoWanderingDomains.IsQCAnalytic L bL)
    (hPow:∀w:ℂ,(L w)^d=H (w^d))(hLf:∀w:ℂ,‖w‖^d < r → L w=w):
    ∃bNew:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic (B.A ∘ L ∘ A.A.symm) bNew∧
      BijOn (B.A ∘ L ∘ A.A.symm) (ball (0:ℂ) 1) (ball 0 1)∧
      (∀z:ℂ,‖z‖ ≤ r→(B.A ∘ L ∘ A.A.symm) z=z)∧
      DiskDistortion (B.A ∘ L ∘ A.A.symm) (max K (Δ^2)):=by
  have hr₀:0 < r:=(pow_pos hs d).trans hr
  have hL0:L 0=0:=hLf 0 (by rw [norm_zero,zero_pow (by omega:d ≠ 0)];exact hr₀)
  have hLdist:DiskDistortion L K:=actual_power_lift_disk_distortion hd hH hL hL0 hPow hHi
  have hLD:BijOn L (ball (0:ℂ) 1) (ball 0 1):=by
    have hEq(w:ℂ):L w∈ball (0:ℂ) 1↔w∈ball (0:ℂ) 1:=by
      have he:‖L w‖^d=‖H (w^d)‖:=by rw [←norm_pow,hPow]
      constructor
      · intro hw
        have hP:H (w^d)∈ball (0:ℂ) 1:=mem_ball_zero_iff.2
          (he ▸ pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw) (by omega:d ≠ 0))
        obtain ⟨v,hv,hev⟩:=hHD.surjOn hP
        have heq:v=w^d:=hH.1.1.injective hev
        have hwPow:‖w‖^d < 1:=by simpa [heq,norm_pow] using mem_ball_zero_iff.1 hv
        apply mem_ball_zero_iff.2
        by_contra! hn
        exact not_lt_of_ge (one_le_pow₀ hn) hwPow
      · intro hw
        have hP:=hHD.mapsTo (show w^d∈ball (0:ℂ) 1 by rw [mem_ball_zero_iff,norm_pow];exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw) (by omega:d ≠ 0))
        have hwPow:‖L w‖^d < 1:=he.symm ▸ mem_ball_zero_iff.1 hP
        apply mem_ball_zero_iff.2
        by_contra! hn
        exact not_lt_of_ge (one_le_pow₀ hn) hwPow
    exact ⟨fun w hw=>(hEq w).2 hw,hL.1.1.injective.injOn,fun w hw=>by
      obtain ⟨v,he⟩:=hL.1.1.surjective w
      exact ⟨v,(hEq v).1 (he.symm ▸ hw),he⟩⟩
  obtain ⟨bAi,hAi,hAiK⟩:=actual_qc_inversion_K A.qc
  have hAE:A.qc.1.1.homeomorph (⇑A.A)=A.A:=by ext z;exact IsHomeomorph.homeomorph_apply _ _ _
  rw [hAE] at hAi
  obtain ⟨bMid,hMid,_⟩:=actual_qc_comp_bound hL hAi
  obtain ⟨bNew,hNew,_⟩:=actual_qc_comp_bound B.qc hMid
  let N:ℂ→ℂ:=B.A ∘ L ∘ A.A.symm
  have hNew':NoWanderingDomains.IsQCAnalytic N bNew:=hNew
  have hAiD:BijOn A.A.symm (ball (0:ℂ) 1) (ball 0 1):=
    ⟨fun z hz=>tube_inverse_disk A hz,A.A.symm.injective.injOn,
      fun z hz=>⟨A.A z,A.disk.mapsTo hz,A.A.symm_apply_apply z⟩⟩
  have hND:BijOn N (ball (0:ℂ) 1) (ball 0 1):=B.disk.comp (hLD.comp hAiD)
  have hNfix(z:ℂ)(hz:‖z‖ ≤ r):N z=z:=by
    change B.A (L (A.A.symm z))=z
    rw [tube_inverse_fixed A hz,hLf z ?_,B.fix z hz]
    have hRD:r^d < r:=by
      have h1:r^(d-1) < 1:=pow_lt_one₀ hr₀.le hr₁ (by omega:d-1 ≠ 0)
      rw [show d=d-1+1 by omega,pow_succ]
      simpa using mul_lt_mul_of_pos_right h1 hr₀
    exact (pow_le_pow_left₀ (norm_nonneg _) hz d).trans_lt hRD
  obtain ⟨bI,hI,hIK⟩:=actual_qc_comp_bound B.qc hAi
  have hIK':bI.K ≤ Δ^2:=by
    calc bI.K ≤ B.b.K*bAi.K:=hIK
         _ ≤ Δ*Δ:=mul_le_mul B.K (hAiK.trans A.K) (by linarith [bAi.one_le_K]) (by linarith)
         _=_:=by ring
  have hΔ2:1 ≤ Δ^2:=by nlinarith [sq_nonneg (Δ-1)]
  have hInner:=local_qc_ae_ratio hI hΔ2 hIK'
  have hOuter:=actual_conformal_sandwich_ratio hAi B.qc hL
  have hPull:=actual_qc_ae_pull hAi hLdist
  refine ⟨bNew,hNew',hND,hNfix,?_⟩
  filter_upwards [hInner,hOuter,hPull] with z hIn hOut hD hzD
  let w:=A.A.symm z
  have hwD:w∈ball (0:ℂ) 1:=hAiD.mapsTo hzD
  by_cases hw:‖w‖ ≤ s
  · have hWp:‖w‖^d < r:=(pow_le_pow_left₀ (norm_nonneg _) hw d).trans_lt hr
    have hOpen:IsOpen {v:ℂ|‖v‖^d < r}:=isOpen_lt (continuous_norm.pow d) continuous_const
    have hNear:∀ᶠ t in 𝓝 z,‖A.A.symm t‖^d < r:=
      (A.A.symm.continuous.continuousAt.tendsto).eventually (hOpen.mem_nhds hWp)
    have he:N=ᶠ[𝓝 z] (B.A ∘ A.A.symm):=by
      filter_upwards [hNear] with t ht
      change B.A (L (A.A.symm t))=B.A (A.A.symm t)
      rw [hLf _ ht]
    change ratio N z ≤ _
    rw [actual_ratio_eq_on_eventual_eq he]
    exact hIn.2.2.trans (ratio_bound_mono hΔ2 (le_max_right _ _))
  · have hw₀:s < ‖w‖:=lt_of_not_ge hw
    have hw₁:‖w‖ < 1:=mem_ball_zero_iff.1 hwD
    have hLwD:L w∈ball (0:ℂ) 1:=hLD.mapsTo hwD
    have hLw₁:‖L w‖ < 1:=mem_ball_zero_iff.1 hLwD
    have hLw₀:s < ‖L w‖:=by
      by_contra! h
      have hP:‖L w‖^d < r:=(pow_le_pow_left₀ (norm_nonneg _) h d).trans_lt hr
      have hEq:L (L w)=L w:=hLf _ hP
      have he:L w=w:=hL.1.1.injective hEq
      rw [he] at h
      exact hw h
    change ratio N z ≤ _
    rw [hOut (A.inverseOuter z hw₀ hw₁) (B.outer (L w) hLw₀ hLw₁)]
    exact (hD hwD).trans (ratio_bound_mono hK (le_max_left _ _))


theorem actual_one_marked_disk_lift {d:ℕ}(hd:2 ≤ d){s r Δ K:ℝ}
    (hs:0 < s)(hs₁:s < 1)(hr:s^d < r)(hr₁:r < 1)(hΔ:1 ≤ Δ)(hK:1 ≤ K)
    (A B:Tube s r Δ)
    {H:ℂ→ℂ}{bH:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H bH)
    (hHD:BijOn H (ball (0:ℂ) 1) (ball 0 1))
    (hHfix:∀z:ℂ,‖z‖ ≤ r → H z=z)(hHi:DiskDistortion H K):
    ∃L:ℂ→ℂ,∃bL:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic L bL∧
      (∀w:ℂ,(L w)^d=H (w^d))∧
      ∃bNew:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic (B.A ∘ L ∘ A.A.symm) bNew∧
      BijOn (B.A ∘ L ∘ A.A.symm) (ball (0:ℂ) 1) (ball 0 1)∧
      (∀z:ℂ,‖z‖ ≤ r→(B.A ∘ L ∘ A.A.symm) z=z)∧
      DiskDistortion (B.A ∘ L ∘ A.A.symm) (max K (Δ^2)):=by
  have hr₀:0 < r:=(pow_pos hs d).trans hr
  obtain ⟨L,bL,hL,_,hPow,hLf,_⟩:=actual_power_qc_lift hd hH hr₀
    (fun z hz=>hHfix z (mem_ball_zero_iff.1 hz).le)
  exact ⟨L,bL,hL,hPow,actual_one_marked_disk_lift_of_power hd hs hs₁ hr hr₁ hΔ hK A B
    hH hHD hHfix hHi hL hPow hLf⟩

end GeneralMultibrot.ActualAKLSOneDiskLift
