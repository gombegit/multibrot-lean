/- The actual normalized moving filled core lies in a fixed
physical Banach domain if an enclosing compact Green contour
was chosen inside that domain BEFORE the perturbation. Exterior
joint continuity on the contour suffices, no interior MRMT
continuity is assumed. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMatedBanachProjector
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.SimplyConnected
public import GeneralMultibrot.ActualPrimitiveAdmissibleSourceDisk
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open TauCeti GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
namespace GeneralMultibrot.ActualPrimitiveMatedProjectorCoreCapture
set_option autoImplicit false
set_option maxHeartbeats 5000000
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]

/-- Generic actual ambient homeomorphism family; only its trace
on the compact separating frontier needs joint continuity. -/
theorem actual_capture_from_frontier_family
    {P:Set E}(hP:IsOpen P){p₀:E}(hp₀:p₀∈P)
    {O W:Set ℂ}(hOb:Bornology.IsBounded O)
    (hW:IsOpen W)(hWfull:filledHull W⊆W)
    (H:E→ℂ≃ₜℂ)
    (hC:∀z∈frontier O,ContinuousAt (fun q:E × ℂ=>H q.1 q.2) (p₀,z))
    (hBase:∀z∈frontier O,H p₀ z∈W):
    ∀ᶠ p in 𝓝 p₀,(H p) '' closure O⊆W:=by
  have hFrK:IsCompact (frontier O):=isCompact_of_isClosed_isBounded
    isClosed_frontier (hOb.closure.subset frontier_subset_closure)
  have hNear:∀ᶠ p in 𝓝 p₀,∀z∈frontier O,H p z∈W:=by
    apply hFrK.eventually_forall_of_forall_eventually
    intro z hz
    exact (hC z hz).tendsto.eventually_mem (hW.mem_nhds (hBase z hz))
  filter_upwards[hNear] with p hp
  have hImgB:Bornology.IsBounded ((H p) '' closure O):=
    (hOb.isCompact_closure.image (H p).continuous).isBounded
  have hFr:frontier ((H p) '' closure O)⊆(H p) '' frontier O:=by
    rw[←(H p).image_frontier]
    exact image_mono frontier_closure_subset
  have hIn:frontier ((H p) '' closure O)⊆W:=hFr.trans (fun z hz=>by
    obtain ⟨w,hw,rfl⟩:=hz;exact hp w hw)
  exact (TauCeti.subset_filledHull_of_frontier_subset hImgB hIn).trans hWfull

/-- Exact filled core recovery for the same principal and affine
normalizing families. The baseline lower cap is a genuine Green
cap in the fixed reference, and its frontier lies in the true
support gap. -/
theorem actual_mated_projector_core_capture
    {d:ℕ}(hd:2≤d){a:ℂ}(R:ℂ≃ₜℂ)
    {b c h l:ℝ}(hh:0<h)(hhb:h<b)(hbc:b≤c)
    (hcl:c/(d:ℝ)<l)(hlh:l<h)
    {P:Set E}(hP:IsOpen P){p₀:E}(hp₀:p₀∈P)
    (F:E→ℂ→ℂ)(D:E→ℂ≃ₜℂ)
    (hF:AnalyticOnNhd ℂ (fun q:E × ℂ=>F q.1 q.2)
      (P×ˢ {z|matedGreen d a R z∈Icc 0 (c/(d:ℝ))∪Icc b c}ᶜ))
    (hD:∀p∈P,(⇑(D p):ℂ→ℂ)=F p)
    (hD0:D p₀=Homeomorph.refl ℂ)
    (u:E→ℂ)(hu:ContinuousAt u p₀)(hu0:u p₀≠0)
    (hA:ContinuousAt (fun p=>D p (R 0)) p₀)
    {W:Set ℂ}(hW:IsOpen W)(hWs:IsSimplyConnected W)
    (hRoom:∀z,matedGreen d a R z=l→u p₀*(z-R 0)∈W):
    ∀ᶠ p in 𝓝 p₀,(fun z=>u p*(D p (R z)-D p (R 0))) '' filledJuliaSet d a⊆W:=by
  let t:=matedGreen d a R
  let O:={z:ℂ|t z<l}
  let L:={z:ℂ|t z∈Icc 0 (c/(d:ℝ))∪Icc b c}
  have hl:0<l:=(div_pos (hh.trans (hhb.trans_le hbc)) (by positivity:(0:ℝ)<d)).trans hcl
  have ht:Continuous t:=matedGreen_continuous hd a R
  have hOo:IsOpen O:=isOpen_lt ht continuous_const
  have hCl:closure O⊆{z|t z∈Icc 0 l}:=closure_minimal
    (fun z hz=>⟨matedGreen_nonneg hd a R z,(show t z<l from hz).le⟩)
    (isClosed_Icc.preimage ht)
  have hOb:Bornology.IsBounded O:=(isCompact_matedGreenSet hd a R isCompact_Icc :
    IsCompact {z:ℂ|t z∈Icc 0 l}).isBounded.subset (subset_closure.trans hCl)
  have hFr:∀z∈frontier O,t z=l:=by
    intro z hz
    have hLe: t z≤l:=(hCl hz.1).2
    have hGe:l≤t z:=not_lt.mp fun hlt=>hz.2 (hOo.interior_eq.symm ▸ hlt)
    exact le_antisymm hLe hGe
  have hFrOff:∀z∈frontier O,z∈Lᶜ:=by
    intro z hz
    change t z∉Icc 0 (c/(d:ℝ))∪Icc b c
    rw[hFr z hz]
    rintro (hLow|hHigh)
    · exact (not_le_of_gt hcl) hLow.2
    · exact (not_le_of_gt (hlh.trans hhb)) hHigh.1
  let H(p:E):ℂ≃ₜℂ:=if hn:u p≠0 then
    (D p).trans ((Homeomorph.addRight (-D p (R 0))).trans (Homeomorph.mulLeft₀ (u p) hn))
    else Homeomorph.refl ℂ
  have hHe(p:E)(hp:u p≠0)(z:ℂ):H p z=u p*(D p z-D p (R 0)):=by
    simp[H,hp,sub_eq_add_neg]
  have hNon:∀ᶠ p in 𝓝 p₀,u p≠0:=hu.eventually_ne hu0
  have hC:∀z∈frontier O,ContinuousAt (fun q:E × ℂ=>H q.1 q.2) (p₀,z):=by
    intro z hz
    have hCont:ContinuousAt (fun q:E × ℂ=>u q.1*(F q.1 q.2-D q.1 (R 0))) (p₀,z):=
      (hu.comp_of_eq continuous_fst.continuousAt rfl).mul
        ((hF (p₀,z) ⟨hp₀,hFrOff z hz⟩).continuousAt.sub
          (hA.comp_of_eq continuous_fst.continuousAt rfl))
    apply hCont.congr
    have ht : Tendsto Prod.fst (𝓝 (p₀,z)) (𝓝 p₀) := continuous_fst.continuousAt
    filter_upwards[ht.eventually hNon, ht.eventually_mem (hP.mem_nhds hp₀)] with q hq hqp
    rw[hHe _ hq,hD _ hqp]
  have hBase:∀z∈frontier O,H p₀ z∈W:=by
    intro z hz
    rw[hHe _ hu0,hD0]
    exact hRoom z (hFr z hz)
  have hCapture:=actual_capture_from_frontier_family hP hp₀ hOb hW (hWs.filledHull_subset hW) H hC hBase
  filter_upwards[hCapture,hNon] with p hp hpu
  rintro _ ⟨z,hz,rfl⟩
  have hIn:R z∈O:=by
    change t (R z)<l
    simp only[t,matedGreen,R.symm_apply_apply,greenPotential_zero_of_mem_filled hd hz]
    exact hl
  have h:=hp (mem_image_of_mem (H p) (subset_closure hIn))
  rwa[hHe _ hpu] at h
end GeneralMultibrot.ActualPrimitiveMatedProjectorCoreCapture
