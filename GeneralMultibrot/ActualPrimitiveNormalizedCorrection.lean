/- Actual normalized near-class correction existence. The inverse
power chart is selected on a fixed saturated compact neighborhood of
the true hybrid core; a single rotationally invariant smooth cutoff
gives arbitrary global C¹ smallness. No original connectedness
assumption and no fictitious global inverse to the polynomial appear. -/
module
public import GeneralMultibrot.ActualPrimitivePowerInverseRecovery
public import GeneralMultibrot.ActualPrimitiveNearIdentityPowerRoot
public import GeneralMultibrot.ActualPrimitivePowerCutoff
public import GeneralMultibrot.SmoothLocalPatch
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Inverse.Function
@[expose] public section
noncomputable section
open Set Function Filter Topology Metric Complex Bornology
namespace GeneralMultibrot.ActualPrimitiveNormalizedCorrection
open GeneralMultibrot.ActualPrimitivePowerNeighborhood
open GeneralMultibrot.ActualPrimitivePowerInverseRecovery
open GeneralMultibrot.ActualPrimitivePowerCutoff
open GeneralMultibrot.ActualPrimitiveNearIdentityPowerRoot
set_option maxHeartbeats 4500000

theorem actual_normalized_power_correction {d:ℕ}(hd:0<d)
    {K N W:Set ℂ}(hK:IsCompact K) (hK0:0∈K) (hN:IsOpen N) (hKN:K⊆N)
    (hW:IsOpen W) (hNW:W=(fun z:ℂ=>z^d) '' N)
    (hComplete:(fun z:ℂ=>z^d) ⁻¹' ((fun z:ℂ=>z^d) '' K)=K)
    {V G:ℕ→ℂ→ℂ}{v g:ℂ→ℂ}
    (hV:∀j,DifferentiableOn ℂ (V j) W) (hVi:∀j,InjOn (V j) W)
    (hv:DifferentiableOn ℂ v W) (hvi:InjOn v W)
    (hV0:∀j,V j 0=1) (hv0:v 0=1)
    (hVL:TendstoLocallyUniformlyOn V v atTop W)
    (hG:∀j z,V j (z^d)=G j z)
    (hg:∀z∈N,v (z^d)=g z)
    {b:ℝ}(hb:0<b):
    ∃C:Set ℂ,IsCompact C∧C⊆N∩thickening b K∧
      ∀e:ℝ,0<e→e≤1/4→∀ᶠ j in atTop,
        ∃φ:ℂ≃ₜℂ,∃q:ℂ→ℂ,
          φ 0=0∧(∀z,φ z=z+q z)∧ContDiff ℝ 1 q∧
          (∀z,‖fderiv ℝ q z‖≤e)∧(∀z∉C,φ z=z)∧
          (∀ω z:ℂ,ω^d=1→φ (ω*z)=ω*φ z)∧
          (∀z∈K,G j (φ z)=g z):=by
  let P:ℂ→ℂ:=fun z=>z^d
  have hPd:Differentiable ℂ P:=by unfold P;fun_prop
  let M:=N∩thickening b K
  have hKM:K⊆M:=subset_inter hKN (self_subset_thickening hb _)
  obtain ⟨O,L,hO,hL,hKL,hLC,hLO,hOC,hOW,hPre⟩:=
    actual_power_core_neighborhood hd hK (hN.inter isOpen_thickening) hKM hComplete
  have hOW':closure O⊆W:=by rw[hNW];exact hOW.trans (image_mono inter_subset_left)
  have h0W:0∈W:=by rw[hNW];exact ⟨0,hKN hK0,zero_pow hd.ne'⟩
  have h0L:0∈L:=hKL ⟨0,hK0,zero_pow hd.ne'⟩
  have h0O:0∈O:=hLO (subset_closure h0L)
  obtain ⟨r,hr,hrW⟩:=hOC.exists_cthickening_subset_open hW hOW'
  let A:=thickening r (closure O)
  have hA:IsOpen A:=isOpen_thickening
  have hOA:closure O⊆A:=self_subset_thickening hr _
  have hAC:IsCompact (closure A):=
    (hOC.cthickening (r:=r)).of_isClosed_subset isClosed_closure
      (closure_thickening_subset_cthickening _ _)
  have hAW:closure A⊆W:=(closure_thickening_subset_cthickening _ _).trans hrW
  let u:=fun j=>invFunOn (V j) W ∘ v
  have hImage:=actual_inverse_factor_compact_image hW hAC hAW hV hVi hv hvi hVL
  have hUd:∀ᶠ j in atTop,DifferentiableOn ℂ (u j) A:=by
    filter_upwards[hImage] with j hj
    exact (DifferentiableOn.invFunOn (hV j) hW (hVi j)).comp
      (hv.mono (subset_closure.trans hAW))
      (fun z hz=>hj (mem_image_of_mem _ (subset_closure hz)))
  have hu0:∀j,u j 0=0:=by
    intro j
    change invFunOn (V j) W (v 0)=0
    rw[hv0,←hV0 j]
    exact (hVi j).leftInvOn_invFunOn h0W
  have hu:= (actual_inverse_factor_locally_uniform hW hV hVi hv hvi hVL).mono (subset_closure.trans hAW)
  obtain ⟨ρ,hρ0,hρR,hρD,hρU,hρPow⟩:=actual_near_identity_power_root hd hA hO
    (hOA (subset_closure h0O)) hOC hOA hUd (Eventually.of_forall hu0) hu
  let C:=P⁻¹'closure L
  obtain ⟨hC,χ,B,hB,hχ,hχI,hχK,hχ0,hχR,hCut⟩:=
    actual_power_cutoff hd hK hL hO hKL hLC hLO
  have hCM:C⊆M:=(preimage_mono (hLO.trans subset_closure)).trans hPre
  have hU:IsOpen (P⁻¹'O):=hO.preimage hPd.continuous
  have hCU:C⊆P⁻¹'O:=preimage_mono hLO
  have hρL:TendstoLocallyUniformlyOn ρ id atTop (P⁻¹'O):=
    (hρU.mono (preimage_mono subset_closure)).tendstoLocallyUniformlyOn
  have hρDlim:=hρL.deriv hρD hU
  have hρDC:TendstoUniformlyOn (fun j=>deriv (ρ j)) (deriv id) atTop C:=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hC).1 (hρDlim.mono hCU)
  have hρC:TendstoUniformlyOn ρ id atTop C:=hρU.mono (preimage_mono (hLO.trans subset_closure))
  refine ⟨C,hC,hCM,?_⟩
  intro e he he4
  let ε:=e/B
  have hB0:0<B:=zero_lt_one.trans_le hB
  have hε:0<ε:=div_pos he hB0
  have hεEq:B*ε=e:=by dsimp[ε];field_simp
  filter_upwards[hImage,hρD,hρPow,Metric.tendstoUniformlyOn_iff.1 hρC ε hε,
    Metric.tendstoUniformlyOn_iff.1 hρDC ε hε] with j hjImg hjd hjPow hVal hDeriv
  let m:ℂ→ℂ:=fun z=>ρ j z-z
  have hm:DifferentiableOn ℂ m (P⁻¹'O):=hjd.sub differentiableOn_id
  obtain ⟨hq,hqK,hq0,hqbound⟩:=hCut m hm
  let q:ℂ→ℂ:=fun z=>χ z • m z
  have hqsmall:∀z,‖fderiv ℝ q z‖≤e:=by
    intro z
    rw[←hεEq]
    apply hqbound hε.le _ z
    intro w hw
    refine ⟨by simpa[m,dist_eq_norm,norm_sub_rev] using (hVal w hw).le,?_⟩
    have hmd:HasDerivAt m (deriv (ρ j) w-1) w:=by
      exact ((hjd.differentiableAt (hU.mem_nhds (hCU hw))).hasDerivAt.sub (hasDerivAt_id w))
    rw[hmd.hasFDerivAt.restrictScalars ℝ |>.fderiv,ContinuousLinearMap.norm_restrictScalars,
      ←hmd.hasFDerivAt.fderiv,←norm_deriv_eq_norm_fderiv,hmd.deriv]
    simpa[dist_eq_norm,norm_sub_rev] using (hDeriv w hw).le
  have hqh:ContDiff ℝ 1 q:=hq
  have hHome:=GeneralMultibrot.SmoothLocalPatch.smallPerturbation_isHomeomorph hqh
    (fun z=>(hqsmall z).trans he4)
  let φ:ℂ≃ₜℂ:=hHome.homeomorph (fun z=>z+q z)
  have hφ:∀z,φ z=z+q z:=fun z=>IsHomeomorph.homeomorph_apply _ _ _
  have hφK:∀z∈K,φ z=ρ j z:=by
    intro z hz
    rw[hφ];change z+χ z • m z=ρ j z
    rw[hqK z hz];dsimp[m];ring
  refine ⟨φ,q,by rw[hφK _ hK0,hρ0],hφ,hqh,hqsmall,?_,?_,?_⟩
  · intro z hz
    rw[hφ];change z+χ z • m z=z
    rw[hq0 z hz,add_zero]
  · intro ω z hω
    rw[hφ,hφ]
    change ω*z+χ (ω*z) • (ρ j (ω*z)-ω*z)=ω*(z+χ z • (ρ j z-z))
    rw[hχR ω z hω,hρR j ω z hω]
    rw[Complex.real_smul,Complex.real_smul];ring
  · intro z hz
    have hpL:P z∈L:=hKL (mem_image_of_mem P hz)
    have hpO:P z∈O:=hLO (subset_closure hpL)
    have hpA:P z∈A:=hOA (subset_closure hpO)
    have hPz:(ρ j z)^d=u j (z^d):=hjPow _ (subset_closure hpO)
    have hInv:V j (u j (P z))=v (P z):=
      invFunOn_eq (hjImg (mem_image_of_mem _ (subset_closure hpA)))
    rw[hφK z hz,←hG,hPz,hInv,hg _ (hKN hz)]

end GeneralMultibrot.ActualPrimitiveNormalizedCorrection
