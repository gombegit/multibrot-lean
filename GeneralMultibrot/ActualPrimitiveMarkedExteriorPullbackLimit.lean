/- Compactness at fixed actual exterior marks. A finite-stage uniformly
QC marked pullback is enough: its common hybrid values on the literal
filled set and its eventual conformality off that set pass to the
actual QC limit. No removability of a Julia boundary is assumed. -/
module
public import GeneralMultibrot.ActualPrimitiveMatingJointLimits
public import GeneralMultibrot.ActualPrimitiveHybridExteriorAffine

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveHybridExteriorAffine
open NoWanderingDomains

namespace GeneralMultibrot.ActualPrimitiveMarkedExteriorPullbackLimit
set_option maxHeartbeats 2500000

theorem actual_marked_pullback_limit_affine
    {L:Set ℂ}(hL:IsCompact L)
    {A:ℕ→ℂ≃ₜℂ}{K:ℝ}(hA:∀n,IsQCGeometric (A n) K)
    {p q a b:ℂ}(hpq:p≠q)(hab:a≠b)
    (hp:∀n,A n p=a)(hq:∀n,A n q=b)
    {H:ℂ≃ₜℂ}{γ:BeltramiCoeff}(hH:IsQCAnalytic H γ)
    (hHybrid:∀ᵐ z:ℂ,z∈L→DifferentiableAt ℂ H z)
    (hEq:∀n,EqOn (A n) H L)
    (hExterior:∀z∉L,∃U:Set ℂ,IsOpen U∧z∈U∧
      ∀ᶠ n in atTop,DifferentiableOn ℂ (A n) U):
    ∃φ:ℕ→ℕ,∃E:ℂ≃ₜℂ,∃β:BeltramiCoeff,
      StrictMono φ∧IsQCAnalytic E β∧
      (∀z,Joint (fun n=>A (φ n)) E z)∧EqOn E H L∧
      E p=a∧E q=b∧DifferentiableOn ℂ E Lᶜ∧
      ∃«λ»:ℂ,«λ»≠0∧∀z,E z=«λ»*z+E 0:=by
  obtain ⟨φ,G,hφ,hG,hlim⟩:=exists_subseq_tendstoLocallyUniformly_isQCGeometric
    hA hpq hab hp hq
  let E:=hG.2.1.isHomeomorph.homeomorph G
  have hEG:(E:ℂ→ℂ)=G:=funext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨β,_,hβ⟩:=isQCAnalytic_of_isQCGeometric hG.1 hG
  have hE:IsQCAnalytic E β:=hEG.symm ▸ hβ
  have hj:∀z,Joint (fun n=>A (φ n)) E z:=
    (actual_joint_iff_local E.continuous).1 (by rwa[hEG])
  have heq:EqOn E H L:=by
    intro z hz
    exact tendsto_nhds_unique_of_eventuallyEq (hj z).pt tendsto_const_nhds
      (Eventually.of_forall fun n=>hEq (φ n) hz)
  have hep:E p=a:=tendsto_nhds_unique_of_eventuallyEq (hj p).pt tendsto_const_nhds
    (Eventually.of_forall fun n=>hp (φ n))
  have heqmark:E q=b:=tendsto_nhds_unique_of_eventuallyEq (hj q).pt tendsto_const_nhds
    (Eventually.of_forall fun n=>hq (φ n))
  have hExt:DifferentiableOn ℂ E Lᶜ:=by
    intro z hz
    obtain ⟨U,hU,hzU,hHol⟩:=hExterior z hz
    have hl:=actual_joint_local_on E.continuous.continuousOn (fun w (_:w∈U)=>hj w)
    have hh:=hφ.tendsto_atTop.eventually hHol
    exact (((hl.differentiableOn hh hU) z hzU).differentiableAt
      (hU.mem_nhds hzU)).differentiableWithinAt
  exact ⟨φ,E,β,hφ,hE,hj,heq,hep,heqmark,hExt,
    actual_hybrid_external_glued_affine hL hE hH heq hHybrid hExt⟩

/-- If every finite stage is conformal outside a closed shrinking
neighborhood of the same filled set, the preceding local eventual
conformality is automatic; no uniform rate of shrinkage is needed. -/
theorem actual_local_exterior_from_shrinking
    {L:Set ℂ}{B:ℕ→Set ℂ}(hB:∀n,IsClosed (B n))
    (hMono:Antitone B)(hMeet:⋂n,B n=L)
    {A:ℕ→ℂ→ℂ}(hHol:∀n,DifferentiableOn ℂ (A n) (B n)ᶜ):
    ∀z∉L,∃U:Set ℂ,IsOpen U∧z∈U∧
      ∀ᶠ n in atTop,DifferentiableOn ℂ (A n) U:=by
  intro z hz
  have h:¬∀n,z∈B n:=by
    intro h
    exact hz (hMeet ▸ mem_iInter.2 h)
  push_neg at h
  obtain ⟨N,hN⟩:=h
  refine ⟨(B N)ᶜ,(hB N).isOpen_compl,hN,?_⟩
  filter_upwards[eventually_ge_atTop N] with n hn
  exact (hHol n).mono (compl_subset_compl.2 (hMono hn))

end GeneralMultibrot.ActualPrimitiveMarkedExteriorPullbackLimit
