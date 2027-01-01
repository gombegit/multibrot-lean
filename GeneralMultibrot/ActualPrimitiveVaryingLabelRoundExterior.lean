/- Variable-label round charts only need their positive-height
annuli to converge. The QC extensions inside the circles can be
chosen independently at each index: no continuity of filled
Julia interiors, no convergence of the artificial extensions. -/
module
public import GeneralMultibrot.ActualPrimitiveSameLabelRoundJoint
public import GeneralMultibrot.ActualPrimitiveVaryingTargetCorrectedExterior
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualPrimitiveBoettcherExteriorGlobalQC
open GeneralMultibrot.ActualPrimitiveSameLabelRoundComparison
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.RigidityLocalQC (qc_comp)
namespace GeneralMultibrot.ActualPrimitiveVaryingLabelRoundExterior
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem actual_varying_label_round_exterior
    {d:ℕ}(hd:2≤d){y₀:ℂ}(hy₀:y₀∈multibrotSet d)
    {y:ℕ→ℂ}(hy:∀j,y j∈multibrotSet d)(hyLim:Tendsto y atTop (𝓝 y₀))
    {H₀ H₁ G:ℕ→ℂ≃ₜℂ}{β₁ βG:ℕ→BeltramiCoeff}
    (hH₁:∀j,IsQCAnalytic (H₁ j) (β₁ j))
    (hG:∀j,IsQCAnalytic (G j) (βG j))
    (hH10:∀j,H₁ j 0=0)(hG0:∀j,G j 0=0)
    {r₀ a b:ℝ}(hr₀:1<r₀)(ha:r₀<a)(hab:a≤b)
    (hExterior:∀w:ℂ,a≤‖w‖→‖w‖≤b→
      Tendsto (fun q:ℕ × ℂ=>(H₁ q.1).symm
        (G q.1 (globalChi d hd (y q.1) q.2)))
        (atTop×ˢ𝓝 w) (𝓝 (globalChi d hd y₀ w)))
    {J:ℕ→ℂ→ℂ}
    (hJ:∀j,∀z∉filledJuliaSet d (y j),a≤‖globalPhi d hd (y j) z‖→
      J j (H₀ j z)=G j z):
    ∃A:ℕ→ℂ≃ₜℂ,∃β:ℕ→BeltramiCoeff,
      (∀j,IsQCAnalytic (A j) (β j))∧(∀j,A j 0=0)∧
      (∀η>0,∀ᶠ j in atTop,∀w,a≤‖w‖→‖w‖≤b→‖A j w-w‖<η)∧
      ∀ᶠ j in atTop,
        (∀w,a≤‖w‖ → r₀<‖A j w‖)∧
        (∀w,a≤‖w‖→A j w=globalPhi d hd (y j)
          ((H₁ j).symm (G j (globalChi d hd (y j) w))))∧
        ∀z∉filledJuliaSet d (y j),a≤‖globalPhi d hd (y j) z‖→
          J j (H₀ j z)=H₁ j (globalChi d hd (y j) (A j (globalPhi d hd (y j) z))):=by
  choose E βE βI hE hI hE0 hEx hEi using fun j=>actual_boettcher_QC_extension_pair hd (hy j) hr₀
  let A(j:ℕ):ℂ≃ₜℂ:=(((E j).trans (G j)).trans (H₁ j).symm).trans (E j).symm
  have hQC(j:ℕ):∃β:BeltramiCoeff,IsQCAnalytic (A j) β:=by
    have hHome:(hH₁ j).1.1.homeomorph (⇑(H₁ j))=H₁ j:=
      Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
    obtain ⟨δ,hInv⟩:=(hH₁ j).inverse_isQCAnalytic
    rw[hHome] at hInv
    obtain ⟨δ₁,hGE⟩:=qc_comp (hG j) (hE j)
    obtain ⟨δ₂,hInner⟩:=qc_comp hInv hGE
    obtain ⟨β,hA⟩:=qc_comp (hI j) hInner
    exact ⟨β,hA⟩
  choose β hβ using hQC
  have hA0(j:ℕ):A j 0=0:=by
    change (E j).symm ((H₁ j).symm (G j (E j 0)))=0
    have hI0:(H₁ j).symm 0=0:=by apply (H₁ j).injective;rw[(H₁ j).apply_symm_apply,hH10 j]
    have hEI0:(E j).symm 0=0:=by apply (E j).injective;rw[(E j).apply_symm_apply,hE0 j]
    rw[hE0,hG0,hI0,hEI0]
  let C:Set ℂ:={w:ℂ|a≤‖w‖∧‖w‖≤b}
  have hC:IsCompact C:=by
    have he:C=closedBall (0:ℂ) b∩{w:ℂ|a≤‖w‖}:=by
      ext w;simp[C,mem_closedBall_zero_iff,and_comm]
    rw[he]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hAJ:∀w∈C,Joint (fun j=>⇑(A j)) id w:=by
    intro w hw
    have hwR:(y₀,w)∈dynamicalRound d:=by
      change Real.exp (greenPotential d y₀ 0)<‖w‖
      rw[greenPotential_zero_of_mem hd hy₀,Real.exp_zero]
      exact hr₀.trans (ha.trans_le hw.1)
    let z:=globalChi d hd y₀ w
    have hzD:(y₀,z)∈dynamicalDomain d:=(globalChart d hd).chi_maps (y₀,w) hwR
    have hzPhi:globalPhi d hd y₀ z=w:=(globalChart d hd).phi_chi (y₀,w) hwR
    have hOpen:IsOpen (dynamicalDomain d):=by
      unfold dynamicalDomain
      exact isOpen_lt ((continuous_greenPotential d hd).comp (continuous_fst.prodMk continuous_const))
        (continuous_greenPotential d hd)
    let V:ℕ × ℂ→ℂ:=fun q=>(H₁ q.1).symm (G q.1 (globalChi d hd (y q.1) q.2))
    have hV:Tendsto V (atTop×ˢ𝓝 w) (𝓝 z):=hExterior w hw.1 hw.2
    have hPair:Tendsto (fun q:ℕ × ℂ=>(y q.1,V q)) (atTop×ˢ𝓝 w) (𝓝 (y₀,z)):=
      (hyLim.comp tendsto_fst).prodMk_nhds hV
    have hPhi:Tendsto (fun q:ℕ × ℂ=>globalPhi d hd (y q.1) (V q))
      (atTop×ˢ𝓝 w) (𝓝 w):=by
      have he:=((globalChart d hd).phi_cont.continuousAt (hOpen.mem_nhds hzD)).tendsto.comp hPair
      rwa[hzPhi] at he
    have hRadius:∀ᶠ q:ℕ × ℂ in atTop×ˢ𝓝 w,r₀<‖q.2‖:=
      tendsto_snd.eventually ((isOpen_lt continuous_const continuous_norm).mem_nhds (ha.trans_le hw.1))
    have hDom:∀ᶠ q:ℕ × ℂ in atTop×ˢ𝓝 w,(y q.1,V q)∈dynamicalDomain d:=
      hPair.eventually (hOpen.mem_nhds hzD)
    have hFar:∀ᶠ q:ℕ × ℂ in atTop×ˢ𝓝 w,r₀<‖globalPhi d hd (y q.1) (V q)‖:=
      hPhi.eventually ((isOpen_lt continuous_const continuous_norm).mem_nhds (ha.trans_le hw.1))
    unfold Joint
    apply hPhi.congr'
    filter_upwards[hRadius,hDom,hFar] with q hR hD hF
    have hOutside:V q∉filledJuliaSet d (y q.1):=by
      change greenPotential d (y q.1) 0<greenPotential d (y q.1) (V q) at hD
      rw[greenPotential_zero_of_mem hd (hy q.1)] at hD
      intro he
      rw[greenPotential_zero_of_mem_filled hd he] at hD
      exact (lt_irrefl 0 hD)
    change globalPhi d hd (y q.1) (V q)=(E q.1).symm
      ((H₁ q.1).symm (G q.1 (E q.1 q.2)))
    rw[hEx q.1 _ hR.le]
    exact (hEi q.1 _ hOutside hF.le).symm
  have hLocal:TendstoLocallyUniformlyOn (fun j=>⇑(A j)) id atTop C:=
    actual_joint_local_on continuous_id.continuousOn hAJ
  have hU:∀η>0,∀ᶠ j in atTop,∀w,a≤‖w‖→‖w‖≤b→‖A j w-w‖<η:=by
    intro η hη
    have hUnif:=(tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hC).1 hLocal
    filter_upwards[Metric.tendstoUniformlyOn_iff.1 hUnif η hη] with j hj w hw₁ hw₂
    simpa only[id_eq,dist_eq_norm,norm_sub_rev] using hj w ⟨hw₁,hw₂⟩
  refine ⟨A,β,hβ,hA0,hU,?_⟩
  filter_upwards[hU (a-r₀) (sub_pos.2 ha)] with j hj
  have hSphere:∀w,‖w‖=a → r₀<‖A j w‖:=by
    intro w hw
    have hClose:=hj w hw.ge (hw.trans_le hab)
    have hUp:=norm_sub_le (A j w) (A j w-w)
    rw[show A j w-(A j w-w)=w by ring,hw] at hUp
    linarith
  have hFar:∀w,a≤‖w‖ → r₀<‖A j w‖:=actual_homeomorph_outer_radius (hA0 j)
    (zero_lt_one.trans hr₀) (zero_lt_one.trans (hr₀.trans ha)) hSphere
  have hChiBack:∀w,a≤‖w‖→ globalChi d hd (y j) (A j w)=
      (H₁ j).symm (G j (globalChi d hd (y j) w)):=by
    intro w hw
    rw[←hEx j _ (hFar w hw).le]
    change E j ((E j).symm ((H₁ j).symm (G j (E j w))))=_
    rw[(E j).apply_symm_apply,hEx j _ (ha.le.trans hw)]
  refine ⟨hFar,?_,?_⟩
  · intro w hw
    rw[←hChiBack w hw]
    exact ((globalChart d hd).phi_chi (y j,A j w) (by
      change Real.exp (greenPotential d (y j) 0)<‖A j w‖
      rw[greenPotential_zero_of_mem hd (hy j),Real.exp_zero];exact hr₀.trans (hFar w hw))).symm
  · intro z hz hzFar
    have hzInv:globalChi d hd (y j) (globalPhi d hd (y j) z)=z:=
      (globalChart d hd).chi_phi (y j,z) (by
        change greenPotential d (y j) 0<greenPotential d (y j) z
        rw[greenPotential_zero_of_mem hd (hy j)]
        exact greenPotential_pos_of_not_mem_filled hd hz)
    rw[hJ j z hz hzFar,hChiBack _ hzFar,hzInv,(H₁ j).apply_symm_apply]
end GeneralMultibrot.ActualPrimitiveVaryingLabelRoundExterior
