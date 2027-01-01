/- A recentered actual candidate possesses a genuine both-direction
raw QC subsequence, extracted using one fixed nonzero EXTERIOR
anchor. Exterior agreement with the chosen corrected reference
then forces equality of their physical core images. No assumption
of global equality on filled interiors. -/
module
public import GeneralMultibrot.ActualPrimitiveMovingJointCompactness
public import GeneralMultibrot.ActualPrimitiveMovingRecenterNarrowRoom
public import GeneralMultibrot.ActualPrimitiveMovingRecenterCandidate
public import GeneralMultibrot.ActualPrimitiveVaryingTargetCorrectedExterior
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMovingJointCompactness
open GeneralMultibrot.ActualPrimitiveMovingRecenterNarrowRoom
open GeneralMultibrot.ActualPrimitiveVaryingTargetCorrectedExterior
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualAKLSLocalQCGlobal (normInf_bound_of_K_le)
namespace GeneralMultibrot.ActualPrimitiveMovingRecenterRawSubsequence
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_recenter_raw_joint_subsequence
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}(hH0:H 0=0)
    {J:ℕ→ℂ≃ₜℂ}{β:ℕ→BeltramiCoeff}{K:ℝ}(hK:1≤K)
    (hJ:∀j,IsQCAnalytic (J j) (β j))
    (hJK:∀j,(β j).K≤K)(hJ0:∀j,J j 0=0)
    (hExt:∀z∉filledJuliaSet d y,Joint (fun j=>⇑(J j)) H z):
    ∃σ:ℕ→ℕ,∃R:ℂ≃ₜℂ,∃γ:BeltramiCoeff,
      StrictMono σ∧IsQCAnalytic R γ∧
      (∀z,Joint (fun j=>⇑(J (σ j))) R z)∧
      (∀z,Joint (fun j=>⇑((J (σ j)).symm)) R.symm z)∧
      (∀z∉filledJuliaSet d y,R z=H z)∧
      R ''filledJuliaSet d y=H ''filledJuliaSet d y:=by
  let F:=filledJuliaSet d y
  obtain ⟨B,hB⟩:=(isCompact_filledJuliaSet hd y).isBounded.exists_norm_le
  let w:ℂ:=((max B 0+1:ℝ):ℂ)
  have hwB:B<‖w‖:=by
    dsimp[w]
    rw[Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    linarith[le_max_left B 0]
  have hw:w∉F:=fun he=>not_lt_of_ge (hB w he) hwB
  have hw0:w≠0:=fun he=>hw (he.symm ▸ (mem_multibrotSet_iff_zero_mem_filled d y).1 hy)
  have hHw:H w≠0:=fun he=>hw0 (H.injective (he.trans hH0.symm))
  have hLim:Tendsto (fun j=>J j w) atTop (𝓝 (H w)):=(hExt w hw).pt
  have hNLim:Tendsto (fun j=>‖J j w‖) atTop (𝓝 ‖H w‖):=hLim.norm
  let δ:ℝ:=‖H w‖/2
  let M:ℝ:=‖H w‖+1
  have hδ:0<δ:=half_pos (norm_pos_iff.2 hHw)
  have hBounds:∀ᶠ j in atTop,δ≤‖J j w‖∧‖J j w‖≤M:=by
    have hdlt:δ<‖H w‖:=by dsimp[δ];linarith[norm_pos_iff.2 hHw]
    have hlt:‖H w‖<M:=by dsimp[M];linarith
    filter_upwards[hNLim.eventually_mem (Ioo_mem_nhds hdlt hlt)] with j hj
    exact ⟨hj.1.le,hj.2.le⟩
  obtain ⟨N,hN⟩:=eventually_atTop.1 hBounds
  let τ:ℕ→ℕ:=fun j=>j+N
  have hτ:StrictMono τ:=fun i j hij=>Nat.add_lt_add_right hij _
  have hTail:∀j,IsQCGeometric (J (τ j)) K:=fun j=>
    isQCGeometric_of_isQCAnalytic hK (normInf_bound_of_K_le hK (hJK _)) (hJ _)
  obtain ⟨s,R,γ,hs,hR,hRaw,hRawInv⟩:=actual_qc_moving_joint_subseq hTail hw0.symm hδ
    (fun j=>by rw[hJ0,norm_zero];dsimp[M];positivity)
    (fun j=>(hN _ (by dsimp[τ];omega)).2)
    (fun j=>by rw[hJ0,sub_zero];exact (hN _ (by dsimp[τ];omega)).1)
  let σ:=τ∘s
  have hσ:StrictMono σ:=hτ.comp hs
  have hExtR:∀z∉F,R z=H z:=by
    intro z hz
    exact tendsto_nhds_unique (hRaw z).pt ((hExt z hz).pt.comp hσ.tendsto_atTop)
  have hFill:R ''F=H ''F:=
    (corrected_exterior_image_and_inverse (Kphys:=F) (Kmodel:=H ''F)
      (H:=H) (Jraw:=R) rfl (fun z hz=>(hExtR z hz).symm)).1
  exact ⟨σ,R,γ,hσ,hR,hRaw,hRawInv,hExtR,hFill⟩

theorem actual_recenter_subsequence_narrow_room
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {a:ℕ→ℂ}(ha:Tendsto a atTop (𝓝 y))
    {H:ℂ≃ₜℂ}(hH0:H 0=0)
    {J:ℕ→ℂ≃ₜℂ}{β:ℕ→BeltramiCoeff}{K:ℝ}(hK:1≤K)
    (hJ:∀j,IsQCAnalytic (J j) (β j))
    (hJK:∀j,(β j).K≤K)(hJ0:∀j,J j 0=0)
    (hExt:∀z∉filledJuliaSet d y,Joint (fun j=>⇑(J j)) H z)
    {W:Set ℂ}(hW:IsCompact (closure W)){t:ℝ}
    (hCap:∀z∈closure W,Real.exp (matedGreen d y H z)<t):
    ∃σ:ℕ→ℕ,∃R:ℂ≃ₜℂ,∃γ:BeltramiCoeff,
      StrictMono σ∧IsQCAnalytic R γ∧
      (∀z,Joint (fun j=>⇑(J (σ j))) R z)∧
      (∀z,Joint (fun j=>⇑((J (σ j)).symm)) R.symm z)∧
      (∀z∉filledJuliaSet d y,R z=H z)∧
      R ''filledJuliaSet d y=H ''filledJuliaSet d y∧
      ∀ᶠ j in atTop,∀z,J (σ j) z∈W→Real.exp (greenPotential d (a (σ j)) z)≤t:=by
  obtain ⟨σ,R,γ,hσ,hR,hRaw,hInv,hExtR,hFill⟩:=
    actual_recenter_raw_joint_subsequence hd hy hH0 hK hJ hJK hJ0 hExt
  refine ⟨σ,R,γ,hσ,hR,hRaw,hInv,hExtR,hFill,?_⟩
  exact actual_recenter_narrow_physical_room hd (ha.comp hσ.tendsto_atTop) hInv hFill hExtR hW hCap
end GeneralMultibrot.ActualPrimitiveMovingRecenterRawSubsequence
