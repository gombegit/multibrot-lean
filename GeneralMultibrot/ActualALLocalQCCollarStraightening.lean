/- Local straightening of a genuine analytic QC germ on an open
collar, using its actual bounded Beltrami coefficient restricted
to that collar. The corrected exterior map is genuinely holomorphic
on the whole image of the collar, by local QC quotient/Weyl.
No prior circle extension of the original QC collar is required. -/
module
public import GeneralMultibrot.ActualFilledCollarStraightening
public import GeneralMultibrot.ActualAKLSLocalQCGlobal

@[expose] public section
open Set Filter Topology Complex Function MeasureTheory
open GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.RigidityMRMT (exists_beltramiCoeff)
open GeneralMultibrot.ActualFilledCollarStraightening GeneralMultibrot.ActualAKLSLocalQCGlobal
noncomputable section
namespace GeneralMultibrot.ActualALLocalQCCollarStraightening
set_option maxHeartbeats 1800000

theorem actual_local_QC_collar_straightens {U:Set ℂ}(hU:IsOpen U){G:ℂ→ℂ}
    {κ:ℝ}(hκ:κ<1)(hκ0:0≤κ)
    (hRatio:∀ᵐ z:ℂ,z∈U→‖beltrami G z‖≤κ)
    (hLocal:∀z∈U,∃g:ℂ→ℂ,∃b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic g b∧g=ᶠ[𝓝 z]G):
    ∃E:ℂ≃ₜℂ,∃b:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic E b∧
      DifferentiableOn ℂ (G∘E.symm) (E '' U):=by
  let μ:=U.indicator (beltrami G)
  have hμ:Measurable μ:=(measurable_beltrami G).indicator hU.measurableSet
  have hBound:∀ᵐ z:ℂ,‖μ z‖≤κ:=by
    filter_upwards [hRatio] with z hz
    by_cases hu:z∈U
    · simpa[μ,hu] using hz hu
    · simpa[μ,hu] using hκ0
  obtain ⟨b,hb⟩:=exists_beltramiCoeff hμ hκ hBound
  obtain ⟨e,he⟩:=NoWanderingDomains.mrmt_exists b
  let E:=he.1.1.homeomorph e
  have hEeq:⇑E=e:=by funext z;exact IsHomeomorph.homeomorph_apply _ _ _
  have hE:NoWanderingDomains.IsQCAnalytic E b:=hEeq.symm ▸ he
  refine ⟨E,b,hE,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨g,bg,hg,hEq⟩:=hLocal z hz
  obtain ⟨O,hOG,hOo,hzO⟩:=_root_.mem_nhds_iff.mp hEq
  let W:=O∩U
  have hWo:IsOpen W:=hOo.inter hU
  have hzW:z∈W:=⟨hzO,hz⟩
  have hSame:∀ᵐ w:ℂ,w∈W→bg.μ w=b.μ w:=by
    filter_upwards [local_qc_ae_ratio hg bg.one_le_K le_rfl,hg.2.2] with w hw hBμ hwW
    have hLoc:g=ᶠ[𝓝 w]G:=Filter.eventually_of_mem (hOo.mem_nhds hwW.1) hOG
    have hDer:fderiv ℝ g w=fderiv ℝ G w:=hLoc.fderiv_eq
    have hDz:dz g w=dz G w:=by unfold dz;rw[hDer]
    have hDb:dzbar g w=dzbar G w:=by unfold dzbar;rw[hDer]
    have hSame':beltrami G w=bg.μ w:=by
      change dzbar g w=bg.μ w*dz g w at hBμ
      change dzbar G w/dz G w=bg.μ w
      rw[←hDb,←hDz,hBμ,mul_div_cancel_right₀ _ hw.2.1]
    rw[hb]
    simpa[μ,hwW.2] using hSame'.symm
  have hHol:=actual_local_QC_quotient_holomorphic hg hE hWo hSame
  have hEW:E z∈E '' W:=mem_image_of_mem _ hzW
  have hEWo:IsOpen (E '' W):=E.isOpenMap _ hWo
  have hEq':g∘E.symm=ᶠ[𝓝 (E z)]G∘E.symm:=by
    filter_upwards [hEWo.mem_nhds hEW] with w hw
    obtain ⟨y,hy,rfl⟩:=hw
    simp only[Function.comp_apply,E.symm_apply_apply]
    exact hOG hy.1
  exact ((hHol.differentiableAt (hEWo.mem_nhds hEW)).congr_of_eventuallyEq hEq'.symm).differentiableWithinAt

end GeneralMultibrot.ActualALLocalQCCollarStraightening
