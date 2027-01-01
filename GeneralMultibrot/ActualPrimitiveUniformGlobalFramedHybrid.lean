/- Uniform whole-plane hybrid globalization for an arbitrary bounded
framed unicritical germ, including recovered near-class limits. -/
module
public import GeneralMultibrot.ActualPrimitiveUniformGlobalHybridChart
public import GeneralMultibrot.ActualPrimitiveUniformFramedHybridReturn
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.ActualAKLSQCLocalDistortion GeneralMultibrot.ActualUniformGRTubingQC
open GeneralMultibrot.ActualPrimitiveUniformGlobalHybridChart
open GeneralMultibrot.ActualPrimitiveUniformFramedHybridReturn
open GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualUniformGRPrincipal GeneralMultibrot.RigidityLocalQC
namespace GeneralMultibrot.ActualPrimitiveUniformGlobalFramedHybrid
set_option maxHeartbeats 3500000
/-- Uniform global actual QC hybrid charts of physical primitive
returns, with literal same filled set and true local conjugacy.
A smaller fixed model Green collar lies inside the actual source
on which the global chart realizes the original dynamics. -/
theorem actual_uniform_global_framed_hybrid {d:ℕ}(hd:2≤d)
    {ρ R ξ:ℝ}(hρ:0≤ρ)(hρ1:ρ<1)(hR:0<R)(hξ:0<ξ):
    ∃Δ≥1,∀{F:ℂ→ℂ}(L:Frame d F)(hZero:(0:ℂ)∈fill L)
      (hBound:∀z∈closure L.U,‖L.target.ψ z‖≤ρ)
      (hRat:‖deriv L.target.φ 0‖≤R*‖deriv L.source.φ 0‖),
      ∃a∈multibrotSet d,∃W:Set ℂ,IsOpen W∧fill L⊆W∧W⊆L.U∧
      ∃J:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
        NoWanderingDomains.IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
        J ''fill L=filledJuliaSet d a∧
        (∀z∈W,J (F z)=criticalIter d a (J z))∧
        (∀ᵐ z:ℂ,z∈fill L→DifferentiableAt ℂ J z)∧
        {w|greenPotential d a w<ξ/(d:ℝ)}⊆J ''W:=by
  let t:ℝ:=(ρ+1)/2
  have ht:t∈Ioo (0:ℝ) 1:=by dsimp [t];constructor <;> linarith
  have hρt:ρ≤t:=by dsimp [t];linarith
  obtain ⟨D,hD,hGen⟩:=actual_uniform_disk_globalization ht
  obtain ⟨B,hB,hAll⟩:=actual_uniform_framed_hybrid_return hd hρ hρ1 hR hξ
  refine ⟨B*D,by nlinarith [mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hD)],?_⟩
  intro F L hZero hBound hRat
  obtain ⟨a,ha,W,hWo,hKW,hWU,E,S,b,α,hE,hb,hα,hS,hMu,hFill,hJ0,hConj,hG⟩:=
    hAll L hZero hBound hRat
  let C:=L.target
  obtain ⟨P,bP,hP,hPK,hEq⟩:=hGen C
  have hMap:=frame_maps (show 0<d by omega) L
  have hFInv:∀z∈fill L,F z∈fill L:=by
    intro z hz k
    rw[←iterate_succ_apply]
    exact hz (k+1)
  have hInv(z:ℂ)(hz:z∈L.U):P.symm z=C.ψ z:=by
    apply P.injective
    rw [P.apply_symm_apply,hEq _ (mem_closedBall_zero_iff.2 ((hBound z (subset_closure hz)).trans hρt)),
      C.left _ (L.strict (subset_closure hz))]
  obtain ⟨bI,hINorm,hIQ⟩:=hP.inverse_isQCAnalytic'
  have hPE:hP.1.1.homeomorph (⇑P)=P:=Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  have hI:NoWanderingDomains.IsQCAnalytic P.symm bI:=by rwa [hPE] at hIQ
  obtain ⟨bAff,hAff,hAffK⟩:=actual_affine_K_one hα (-α*E (C.ψ 0))
  have hAff':NoWanderingDomains.IsQCAnalytic (fun z:ℂ=>α*(z-E (C.ψ 0))) bAff:=by
    convert hAff using 1;funext z;ring
  obtain ⟨bS,hSQC,hSK⟩:=actual_qc_comp_bound hAff' hE
  have hSQ:NoWanderingDomains.IsQCAnalytic S bS:=by convert hSQC using 1;funext z;exact hS z
  let J:=P.symm.trans S
  obtain ⟨β,hJ,hJK⟩:=actual_qc_comp_bound hSQ hI
  have hJK':β.K≤B*D:=by
    rw [hAffK,one_mul] at hSK
    exact hJK.trans (mul_le_mul (hSK.trans hb) ((coeffK_mono hINorm).trans hPK) (by linarith[bI.one_le_K]) (by linarith))
  have hForm(z:ℂ)(hz:z∈L.U):J z=S (C.ψ z):=by change S (P.symm z)=_;rw [hInv z hz]
  have hKsub:=fill_sub_source L
  have h0:J 0=0:=by rw [hForm 0 (hKsub hZero)];exact hJ0
  have hImg:J ''fill L=filledJuliaSet d a:=by rw [←hFill];apply image_congr;exact fun z hz=>hForm z (hKsub hz)
  let W':=W∩F⁻¹'W
  have hFd:DifferentiableOn ℂ F L.U:=by
    have he:EqOn (fun z=>C.φ (L.ω*(L.source.ψ z)^d)) F L.U:=by
      intro z hz
      obtain ⟨w,hw,rfl⟩:=L.source.φb.surjOn hz
      dsimp only
      rw[L.source.right w hw,L.power w hw]
    apply (C.φd.comp ((L.source.ψd.pow d).const_mul L.ω) (fun z hz=>?_)).congr he.symm
    rw[mem_ball_zero_iff,norm_mul,L.phase,one_mul,Pi.pow_apply,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 (L.source.ψb.mapsTo hz)) (by omega)
  have hWo':IsOpen W':=(hFd.continuousOn.mono hWU).isOpen_inter_preimage hWo hWo
  have hKW':fill L⊆W':=fun z hz=>⟨hKW hz,hKW (hFInv z hz)⟩
  have hConj':∀z∈W',J (F z)=criticalIter d a (J z):=by
    intro z hz;rw [hForm _ (hWU hz.2),hForm _ (hWU hz.1)];exact hConj z hz.1
  have hHybrid:∀ᵐ z:ℂ,z∈fill L→DifferentiableAt ℂ J z:=by
    have hEae:∀ᵐ u:ℂ,DifferentiableAt ℝ E u∧dzbar (⇑E) u=b.μ u*dz (⇑E) u:=
      hE.ae_differentiableAt.and hE.2.2
    filter_upwards [actual_qc_ae_pull hI hEae] with z hz hKz
    have hzU:=hKsub hKz
    have hzV:L.U⊆L.V:=subset_closure.trans L.strict
    have hPsi:DifferentiableAt ℂ P.symm z:=
      (C.ψd.differentiableAt (L.Vopen.mem_nhds (hzV hzU))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (L.Uopen.mem_nhds hzU) (fun w hw=>hInv w hw))
    have hMu0:b.μ (P.symm z)=0:=by rw [hInv z hzU];exact hMu z hKz
    have hED:DifferentiableAt ℂ E (P.symm z):=
      differentiableAt_complex_of_dzbar_zero hz.1 (by rw [hz.2,hMu0,zero_mul])
    have hSAt:DifferentiableAt ℂ S (P.symm z):=by
      have hh: DifferentiableAt ℂ (fun w=>α*(E w-E (C.ψ 0))) (P.symm z):=(hED.sub_const _).const_mul α
      exact hh.congr_of_eventuallyEq (Filter.Eventually.of_forall hS)
    exact hSAt.comp z hPsi
  have hModel: {w|greenPotential d a w<ξ/(d:ℝ)}⊆J ''W':=by
    intro w hw
    have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
    have hW:greenPotential d a w<ξ:=(show greenPotential d a w<ξ/(d:ℝ) from hw).trans_le (div_le_self hξ.le hdR.le)
    obtain ⟨z,hz,he⟩:=hG hW
    have hF:greenPotential d a (criticalIter d a w)<ξ:=by rw [greenPotential_step d hd];exact (by
      have :=(lt_div_iff₀ (show 0<(d:ℝ) by linarith)).1 (show greenPotential d a w<ξ/(d:ℝ) from hw)
      rwa [mul_comm] at this)
    obtain ⟨u,hu,heu⟩:=hG hF
    have hJF:(S∘C.ψ) (F z)=criticalIter d a w:=by rw [hConj z hz,he]
    have hFV:F z∈L.V:=hMap (hWU hz)
    have hUV:u∈L.V:=L.strict (subset_closure (hWU hu))
    have heq:F z=u:=C.ψb.injOn hFV hUV (S.injective (hJF.trans heu.symm))
    exact ⟨z,⟨hz,show F z∈W by rwa [heq]⟩,by rw [hForm _ (hWU hz)];exact he⟩
  exact ⟨a,ha,W',hWo',hKW',fun _ hz=>hWU hz.1,J,β,hJ,hJK',h0,hImg,hConj',hHybrid,hModel⟩

end GeneralMultibrot.ActualPrimitiveUniformGlobalFramedHybrid
