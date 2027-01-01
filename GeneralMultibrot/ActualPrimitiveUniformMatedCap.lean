/- Common physical filled-cap room and bounded return values over a moving
actual mated-reference sequence, under uniform small principal perturbations.
No continuity of principal solutions on K is inferred from exterior convergence:
the independent uniform MRMT displacement theorem supplies both directions.
SOURCE ONLY. -/
module
public import GeneralMultibrot.CompactFilter
public import GeneralMultibrot.ActualPrimitiveUniformMatedGreenSupport
public import GeneralMultibrot.ActualPrimitiveUniformSmallPrincipal
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.RigidityGlobalTransfer
namespace GeneralMultibrot.ActualPrimitiveUniformMatedCap
set_option autoImplicit false
set_option maxHeartbeats 420000

theorem actual_uniform_mated_compact_cap
    {d:ℕ}(hd:2≤d){a:ℕ→ℂ}{a₀:ℂ}(ha:Tendsto a atTop (𝓝 a₀))
    {H:ℕ→ℂ≃ₜℂ}{H₀:ℂ≃ₜℂ}
    (hH:∀z,Joint (fun j=>⇑(H j)) H₀ z)
    (hHi:∀z,Joint (fun j=>⇑((H j).symm)) H₀.symm z)
    {C:Set ℂ}(hC:IsCompact C){h:ℝ}
    (hCap:∀z∈C,matedGreen d a₀ H₀ z<h):
    ∃δ>0,∃B:ℝ,0<B∧∀ᶠ j in atTop,∀D:ℂ≃ₜℂ,
      (∀z,dist (D z) z<δ)→∀z∈C,
      matedGreen d (a j) (H j) (D.symm z)<h∧
      ‖D (conjugateIter d (a j) (H j) (D.symm z))‖≤B:=by
  let t:=matedGreen d a₀ H₀
  let tJ(j:ℕ):ℂ→ℝ:=matedGreen d (a j) (H j)
  let Q₀:=conjugateIter d a₀ H₀
  let Q(j:ℕ):ℂ→ℂ:=conjugateIter d (a j) (H j)
  have ht:Continuous t:=by
    have hc:= (continuous_greenPotential d hd).comp
      ((continuous_const : Continuous (fun _ : ℂ => a₀)).prodMk H₀.symm.continuous)
    exact hc
  have hQ:Continuous Q₀:=by
    have hq:=H₀.continuous.comp ((show Continuous (criticalIter d a₀) by unfold criticalIter;fun_prop).comp H₀.symm.continuous)
    exact hq
  obtain ⟨δ₀,hδ₀,hBuf⟩:=hC.exists_cthickening_subset_open
    (isOpen_lt ht continuous_const) hCap
  let K:=cthickening δ₀ C
  have hK:IsCompact K:=hC.cthickening
  have hTJoint(z:ℂ):Tendsto (fun u:ℕ × ℂ=>tJ u.1 u.2)
      (atTop×ˢ𝓝 z) (𝓝 (t z)):=by
    have hh:= ((continuous_greenPotential d hd).tendsto (a₀,H₀.symm z)).comp
      ((ha.comp (show Tendsto (@Prod.fst ℕ ℂ) (atTop×ˢ𝓝 z) atTop from tendsto_fst)).prodMk_nhds (hHi z))
    exact hh
  have hQJoint(z:ℂ):Joint Q Q₀ z:=by
    have hIt:Tendsto (fun u:ℕ × ℂ=>criticalIter d (a u.1) ((H u.1).symm u.2))
        (atTop×ˢ𝓝 z) (𝓝 (criticalIter d a₀ (H₀.symm z))):=by
      have hC:Continuous (fun v:ℂ × ℂ=>criticalIter d v.1 v.2):=by unfold criticalIter;fun_prop
      exact (hC.tendsto (a₀,H₀.symm z)).comp ((ha.comp tendsto_fst).prodMk_nhds (hHi z))
    exact (hH (criticalIter d a₀ (H₀.symm z))).at tendsto_fst hIt
  obtain ⟨B₀,hB₀⟩:=(hK.image hQ).isBounded.exists_norm_le
  let B:=max B₀ 0+2
  have hB:0<B:=by dsimp[B];positivity
  have hUniform:∀ᶠ j in atTop,∀w∈K,tJ j w<h∧‖Q j w‖<B-1:=by
    apply GeneralMultibrot.eventually_forall_on_compact hK
    intro w hw
    have htw:t w<h:=hBuf hw
    have hqw:‖Q₀ w‖<B-1:=by
      have hb:=hB₀ _ (mem_image_of_mem Q₀ hw)
      dsimp[B];linarith only [hb,le_max_left B₀ 0]
    exact ((hTJoint w).eventually_mem (Iio_mem_nhds htw)).and
      (((continuous_norm.tendsto (Q₀ w)).comp (hQJoint w)).eventually_mem (Iio_mem_nhds hqw))
  let δ:=min δ₀ 1
  refine ⟨δ,lt_min hδ₀ zero_lt_one,B,hB,?_⟩
  filter_upwards[hUniform] with j hj D hD z hz
  have hInv:dist (D.symm z) z<δ:=by
    simpa [dist_comm] using hD (D.symm z)
  have hW:D.symm z∈K:=by
    apply thickening_subset_cthickening _ _
    exact Metric.mem_thickening_iff.2 ⟨z,hz,(lt_of_lt_of_le hInv (min_le_left _ _))⟩
  have hJ:=hj _ hW
  refine ⟨hJ.1,le_of_lt ?_⟩
  have hdq:dist (D (Q j (D.symm z))) (Q j (D.symm z))<1:=
    (hD _).trans_le (min_le_right _ _)
  have hTri:=norm_sub_norm_le (D (Q j (D.symm z))) (Q j (D.symm z))
  rw[dist_eq_norm] at hdq
  change ‖D (Q j (D.symm z))‖<B
  linarith only [hJ.2,hTri,hdq]

end GeneralMultibrot.ActualPrimitiveUniformMatedCap
