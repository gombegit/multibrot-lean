/- The round comparison family is built with ONE fixed Böttcher
extension of the same actual polynomial model. Joint moving
physical/straightening charts at the canonical base produce
uniform near-identity on every compact comparison collar. The full
outer correspondence is recovered from the actual radius sphere,
not independently selected. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveSameLabelRoundComparison
public import GeneralMultibrot.ActualPrimitiveMatingJointLimits
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualPrimitiveBoettcherExteriorGlobalQC
open GeneralMultibrot.ActualPrimitiveSameLabelRoundComparison
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.RigidityLocalQC (qc_comp)
namespace GeneralMultibrot.ActualPrimitiveSameLabelRoundJoint

theorem actual_same_label_round_joint
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H₀ H₁ G:ℕ→ℂ≃ₜℂ}{H:ℂ≃ₜℂ}{β₁ βG:ℕ→BeltramiCoeff}
    (hH₁:∀j,IsQCAnalytic (H₁ j) (β₁ j))
    (hG:∀j,IsQCAnalytic (G j) (βG j))
    (hH10:∀j,H₁ j 0=0)(hG0:∀j,G j 0=0)
    (hGI:∀z,Joint (fun j=>⇑(G j)) H z)
    (hHI:∀z,Joint (fun j=>⇑(H₁ j).symm) H.symm z)
    {r₀ a b:ℝ}(hr₀:1<r₀)(ha:r₀<a)(hab:a≤b)
    {J:ℕ→ℂ→ℂ}
    (hJ:∀j,∀z∉filledJuliaSet d y,a≤‖globalPhi d hd y z‖→J j (H₀ j z)=G j z):
    ∃A:ℕ→ℂ≃ₜℂ,∃β:ℕ→BeltramiCoeff,
      (∀j,IsQCAnalytic (A j) (β j))∧(∀j,A j 0=0)∧
      (∀z,Joint (fun j=>⇑(A j)) id z)∧
      (∀η>0,∀ᶠ j in atTop,∀w,a≤‖w‖→‖w‖≤b→‖A j w-w‖<η)∧
      ∀ᶠ j in atTop,
        (∀w,a≤‖w‖ → r₀<‖A j w‖)∧
        (∀w,a≤‖w‖→A j w=globalPhi d hd y
          ((H₁ j).symm (G j (globalChi d hd y w))))∧
        ∀z∉filledJuliaSet d y,a≤‖globalPhi d hd y z‖→
          J j (H₀ j z)=H₁ j (globalChi d hd y (A j (globalPhi d hd y z))):=by
  obtain ⟨E,βE,βI,hE,hI,hE0,hEx,hEi⟩:=actual_boettcher_QC_extension_pair hd hy hr₀
  let A(j:ℕ):ℂ≃ₜℂ:=((E.trans (G j)).trans (H₁ j).symm).trans E.symm
  have hQC(j:ℕ):∃β:BeltramiCoeff,IsQCAnalytic (A j) β:=by
    have hHome:(hH₁ j).1.1.homeomorph (⇑(H₁ j))=H₁ j:=
      Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
    obtain ⟨δ,hInv⟩:=(hH₁ j).inverse_isQCAnalytic
    rw[hHome] at hInv
    obtain ⟨δ₁,hGE⟩:=qc_comp (hG j) hE
    obtain ⟨δ₂,hInner⟩:=qc_comp hInv hGE
    obtain ⟨β,hA⟩:=qc_comp hI hInner
    exact ⟨β,hA⟩
  choose β hβ using hQC
  have hA0(j:ℕ):A j 0=0:=by
    change E.symm ((H₁ j).symm (G j (E 0)))=0
    have hI0:(H₁ j).symm 0=0:=by apply (H₁ j).injective;rw[(H₁ j).apply_symm_apply,hH10 j]
    have hEI0:E.symm 0=0:=by apply E.injective;rw[E.apply_symm_apply,hE0]
    rw[hE0,hG0,hI0,hEI0]
  have hAJ:∀z,Joint (fun j=>⇑(A j)) id z:=by
    intro z
    have hFirst:= (hGI (E z)).at
      (show Tendsto Prod.fst (atTop ×ˢ 𝓝 z) atTop from tendsto_fst)
      (E.continuous.continuousAt.tendsto.comp
        (show Tendsto Prod.snd (atTop ×ˢ 𝓝 z) (𝓝 z) from tendsto_snd))
    have hSecond:= (hHI (H (E z))).at
      (show Tendsto Prod.fst (atTop ×ˢ 𝓝 z) atTop from tendsto_fst) hFirst
    have hThird:=E.symm.continuous.continuousAt.tendsto.comp hSecond
    simp only [Homeomorph.symm_apply_apply] at hThird
    exact hThird
  let C:Set ℂ:={w:ℂ|a≤‖w‖∧‖w‖≤b}
  have hC:IsCompact C:=by
    have he:C=closedBall (0:ℂ) b∩{w:ℂ|a≤‖w‖}:=by
      ext w;simp[C,mem_closedBall_zero_iff,and_comm]
    rw[he]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hLocal:TendstoLocallyUniformlyOn (fun j=>⇑(A j)) id atTop C:=
    actual_joint_local_on continuous_id.continuousOn (fun z _=>hAJ z)
  have hU:∀η>0,∀ᶠ j in atTop,∀w,a≤‖w‖→‖w‖≤b→‖A j w-w‖<η:=by
    intro η hη
    have hUnif:=(tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hC).1 hLocal
    filter_upwards[Metric.tendstoUniformlyOn_iff.1 hUnif η hη] with j hj w hw₁ hw₂
    have h:=hj w ⟨hw₁,hw₂⟩
    simpa only[id_eq,dist_eq_norm,norm_sub_rev] using h
  refine ⟨A,β,hβ,hA0,hAJ,hU,?_⟩
  filter_upwards[hU (a-r₀) (sub_pos.2 ha)] with j hj
  have hSphere:∀w,‖w‖=a → r₀<‖A j w‖:=by
    intro w hw
    have hClose:=hj w hw.ge (hw.trans_le hab)
    have hUp:=norm_sub_le (A j w) (A j w-w)
    rw[show A j w-(A j w-w)=w by ring,hw] at hUp
    linarith
  have hFar:∀w,a≤‖w‖ → r₀<‖A j w‖:=actual_homeomorph_outer_radius (hA0 j)
    (zero_lt_one.trans hr₀) (zero_lt_one.trans (hr₀.trans ha)) hSphere
  have hChiBack:∀w,a≤‖w‖→ globalChi d hd y (A j w)=
      (H₁ j).symm (G j (globalChi d hd y w)):=by
    intro w hw
    rw[←hEx _ (hFar w hw).le]
    change E (E.symm ((H₁ j).symm (G j (E w))))=_
    rw[E.apply_symm_apply,hEx _ (ha.le.trans hw)]
  refine ⟨hFar,?_,?_⟩
  · intro w hw
    rw[←hChiBack w hw]
    exact ((globalChart d hd).phi_chi (y,A j w) (by
      change Real.exp (greenPotential d y 0)<‖A j w‖
      rw[greenPotential_zero_of_mem hd hy,Real.exp_zero];exact hr₀.trans (hFar w hw))).symm
  · intro z hz hzFar
    have hzInv:globalChi d hd y (globalPhi d hd y z)=z:=
      (globalChart d hd).chi_phi (y,z) (by
        change greenPotential d y 0<greenPotential d y z
        rw[greenPotential_zero_of_mem hd hy]
        exact greenPotential_pos_of_not_mem_filled hd hz)
    rw[hJ j z hz hzFar,hChiBack _ hzFar,hzInv,(H₁ j).apply_symm_apply]
end GeneralMultibrot.ActualPrimitiveSameLabelRoundJoint
