/- A fixed target hybrid sequence has no raw/corrected limit
discrepancy, even if the target Julia set has positive area.
The inverse charts are holomorphic on the SAME open filled
interior. The exterior-preserving correction must agree there
by bounded-domain maximum modulus. No AE coefficient convergence
on a positive-area Julia set is assumed. -/
module
public import GeneralMultibrot.ActualPrimitiveMainCorridorHybridLimit
public import Mathlib.Analysis.Complex.AbsMax
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveMainCorridorHybridLimit
namespace GeneralMultibrot.ActualPrimitiveFixedTargetRawHybridEquality
set_option maxHeartbeats 3000000

theorem actual_fixed_target_raw_equals_corrected_hybrid
    {ι:Type*}{l:Filter ι}[NeBot l]
    {K:ι→Set ℂ}{Kphys Kmodel:Set ℂ}(hKmodel:IsCompact Kmodel)
    {J:ι→ℂ≃ₜℂ}{β:ι→BeltramiCoeff}
    (hJ:∀j,IsQCAnalytic (J j) (β j))
    (hMap:∀j,J j ''K j=Kmodel)
    (hAE:∀j,∀ᵐ z:ℂ,z∈K j→DifferentiableAt ℂ (J j) z)
    {Jraw H:ℂ≃ₜℂ}{βH:BeltramiCoeff}
    (hH:IsQCAnalytic H βH)(hHAE:∀ᵐ z:ℂ,z∈Kphys→DifferentiableAt ℂ H z)
    (hHMap:H ''Kphys=Kmodel)(hRawMap:Jraw ''Kphys=Kmodel)
    (hOutside:EqOn H Jraw Kphysᶜ)
    (hInv:∀w:ℂ,Tendsto (fun q:ι × ℂ=>(J q.1).symm q.2) (l×ˢ𝓝 w) (𝓝 (Jraw.symm w))):
    H=Jraw:=by
  have hInvHol(j:ι):DifferentiableOn ℂ (J j).symm (interior Kmodel):=
    actual_inverse_hybrid_analytic_inside (hJ j) (hMap j) (hAE j)
  have hHHol:DifferentiableOn ℂ H.symm (interior Kmodel):=
    actual_inverse_hybrid_analytic_inside hH hHMap hHAE
  have hRawLU:TendstoLocallyUniformlyOn (fun j=>⇑(J j).symm) Jraw.symm l (interior Kmodel):=by
    rw[tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro w hw
    have h1:Tendsto (fun q:ι × ℂ=>Jraw.symm q.2) (l×ˢ𝓝[interior Kmodel] w) (𝓝 (Jraw.symm w)):=
      ((Jraw.symm.continuous.continuousAt.tendsto).comp tendsto_snd).mono_left
        (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
    have h2:=(hInv w).mono_left (Filter.prod_mono le_rfl (nhdsWithin_le_nhds (s:=interior Kmodel)))
    exact (h1.prodMk h2).mono_right (nhds_prod_eq.symm.le.trans (nhds_le_uniformity _))
  have hRawHol:DifferentiableOn ℂ Jraw.symm (interior Kmodel):=
    hRawLU.differentiableOn (Eventually.of_forall hInvHol) isOpen_interior
  have hExtInv:EqOn H.symm Jraw.symm Kmodelᶜ:=by
    intro w hw
    have hw':Jraw.symm w∉Kphys:=by
      intro hz
      exact hw (hRawMap ▸ ⟨Jraw.symm w,hz,Jraw.apply_symm_apply w⟩)
    apply H.injective
    rw[H.apply_symm_apply,hOutside hw',Jraw.apply_symm_apply]
  have hExtClosure:EqOn H.symm Jraw.symm (closure Kmodelᶜ):=
    closure_minimal hExtInv (isClosed_eq H.symm.continuous Jraw.symm.continuous)
  let D:ℂ→ℂ:=fun w=>H.symm w-Jraw.symm w
  have hDb:DiffContOnCl ℂ D (interior Kmodel):=
    ⟨hHHol.sub hRawHol,(H.symm.continuous.sub Jraw.symm.continuous).continuousOn⟩
  have hFront:∀w∈frontier (interior Kmodel),‖D w‖≤0:=by
    intro w hw
    have hExt:w∈closure Kmodelᶜ:=by
      rw[closure_compl]
      rw[frontier,interior_interior] at hw
      exact hw.2
    unfold D
    rw[hExtClosure hExt,sub_self,norm_zero]
  have hEqInv(w:ℂ):H.symm w=Jraw.symm w:=by
    by_cases hw:w∈interior Kmodel
    · have he:=Complex.norm_le_of_forall_mem_frontier_norm_le
        (hKmodel.isBounded.subset interior_subset) hDb hFront (subset_closure hw)
      exact sub_eq_zero.1 (norm_le_zero_iff.1 he)
    · exact hExtClosure (by rw[closure_compl];exact hw)
  apply Homeomorph.ext
  intro z
  have he:Jraw.symm (H z)=z:=by rw[←hEqInv,H.symm_apply_apply]
  calc
    H z=Jraw (Jraw.symm (H z)):=(Jraw.apply_symm_apply _).symm
    _=Jraw z:=congrArg Jraw he
/-- The second core-image equation actually follows from exterior
equality and the exact corrected core image (both maps are global
homeomorphisms), so the exterior-limit composer need not expose it
as a separate hypothesis. -/
theorem actual_fixed_target_raw_equals_corrected_of_exterior
    {ι:Type*}{l:Filter ι}[NeBot l]
    {K:ι→Set ℂ}{Kphys Kmodel:Set ℂ}(hKmodel:IsCompact Kmodel)
    {J:ι→ℂ≃ₜℂ}{β:ι→BeltramiCoeff}
    (hJ:∀j,IsQCAnalytic (J j) (β j))
    (hMap:∀j,J j ''K j=Kmodel)
    (hAE:∀j,∀ᵐ z:ℂ,z∈K j→DifferentiableAt ℂ (J j) z)
    {Jraw H:ℂ≃ₜℂ}{βH:BeltramiCoeff}
    (hH:IsQCAnalytic H βH)(hHAE:∀ᵐ z:ℂ,z∈Kphys→DifferentiableAt ℂ H z)
    (hHMap:H ''Kphys=Kmodel)
    (hOutside:EqOn H Jraw Kphysᶜ)
    (hInv:∀w:ℂ,Tendsto (fun q:ι × ℂ=>(J q.1).symm q.2) (l×ˢ𝓝 w) (𝓝 (Jraw.symm w))):
    H=Jraw:=by
  have hIm:Jraw ''Kphysᶜ=H ''Kphysᶜ:=image_congr (fun z hz=>(hOutside hz).symm)
  have hCompl:(Jraw ''Kphys)ᶜ=Kmodelᶜ:=by
    rw[←Jraw.image_compl,hIm,H.image_compl,hHMap]
  exact actual_fixed_target_raw_equals_corrected_hybrid hKmodel hJ hMap hAE
    hH hHAE hHMap (compl_injective hCompl) hOutside hInv
end GeneralMultibrot.ActualPrimitiveFixedTargetRawHybridEquality
