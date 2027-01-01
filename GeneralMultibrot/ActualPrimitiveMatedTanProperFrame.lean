/- Build the actual framed polynomial-like return at ANY connected
mated model from its literal holomorphic normalized Tan return on a
positive Green collar. This is the noncenter base frame input; it
does not assume a proper frame as a separate premise. -/
module
public import GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
public import GeneralMultibrot.ActualPrimitiveRecenteredBanachProperFrame
public import GeneralMultibrot.ActualPrimitiveCompactPreimageOnto
public import GeneralMultibrot.ProperDiskPower
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Asymptotics
open NoWanderingDomains GeneralMultibrot GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveRecenteredBanachProperFrame GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPrimitiveCompactPreimageOnto GeneralMultibrot.ProperDiskPower
open GeneralMultibrot.RigidityGlobalTransfer
namespace GeneralMultibrot.ActualPrimitiveMatedTanProperFrame
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem actual_mated_tan_proper_frame {d:ℕ}(hd:2≤d)
    {y:ℂ}(hy:y∈multibrotSet d)(H:ℂ≃ₜℂ)(hH0:H 0=0)
    {X:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)(q:Tan d X)
    {r:ℝ}(hr:0<r)
    (hCap:{z:ℂ|matedGreen d y H z≤(d:ℝ)*r}⊆X)
    (hConj:EqOn (fn q) (conjugateIter d y H) X):
    ∃L:Frame d (fn q),
      L.U={z:ℂ|matedGreen d y H z<r}∧
      L.V={z:ℂ|matedGreen d y H z<(d:ℝ)*r}∧
      closure L.U⊆X∧fill L=H ''filledJuliaSet d y∧(0:ℂ)∈fill L:=by
  let T:=matedGreen d y H
  let U:={z:ℂ|T z<r}
  let V:={z:ℂ|T z<(d:ℝ)*r}
  have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hDr:0<(d:ℝ)*r:=mul_pos (by linarith) hr
  have hrd:r<(d:ℝ)*r:=by nlinarith
  obtain ⟨hU,hUs,hUb,hUc,hUcl,hUzero⟩:=actual_mated_open_cap hd hy H hr
  obtain ⟨hV,hVs,hVb,hVc,hVcl,hVzero⟩:=actual_mated_open_cap hd hy H hDr
  have hU0:(0:ℂ)∈U:=hH0 ▸ hUzero
  have hUclX:closure U⊆X:=hUcl.trans (by intro z hz;exact hCap (hz.trans hrd.le))
  have hUX:U⊆X:=subset_closure.trans hUclX
  have hVX:V⊆X:=by intro z hz;exact hCap (show T z ≤ (d:ℝ)*r from le_of_lt hz)
  have hStrict:closure U⊆V:=by intro z hz;exact (hUcl hz).trans_lt hrd
  have hStep(z:ℂ)(hz:z∈X):T (fn q z)=(d:ℝ)*T z:=by
    rw[hConj hz]
    dsimp[T,matedGreen,conjugateIter]
    rw[H.symm_apply_apply,greenPotential_step d hd]
  have hMaps:MapsTo (fn q) U V:=by
    intro z hz
    change T (fn q z)<(d:ℝ)*r
    rw[hStep z (hUX hz)]
    exact mul_lt_mul_of_pos_left hz (by linarith)
  have hq0V:fn q 0∈V:=hMaps hU0
  obtain ⟨D₁⟩:=actual_disk_coordinates hU hUs hUb hU0
  obtain ⟨D₂⟩:=actual_disk_coordinates hV hVs hVb hq0V
  let g:ℂ→ℂ:=fun z=>D₂.ψ (fn q (D₁.φ z))
  have hgd:DifferentiableOn ℂ g (ball 0 1):=
    D₂.ψd.comp ((fn_diff q).1.comp D₁.φd (fun z hz=>hUX (D₁.φb.mapsTo hz)))
      (fun z hz=>hMaps (D₁.φb.mapsTo hz))
  have hgm:MapsTo g (ball 0 1) (ball 0 1):=
    fun z hz=>D₂.ψb.mapsTo (hMaps (D₁.φb.mapsTo hz))
  have hg0:g 0=0:=by simp[g,D₁.φ0,D₂.ψ0]
  have hUnique:∀z∈ball (0:ℂ) 1,g z=0→z=0:=by
    intro z hz he
    have hqEq:fn q (D₁.φ z)=fn q 0:=D₂.ψb.injOn (hMaps (D₁.φb.mapsTo hz)) hq0V
      (he.trans D₂.ψ0.symm)
    rw[hConj (hUX (D₁.φb.mapsTo hz)),hConj hX0] at hqEq
    have hfEq:=H.injective hqEq
    change criticalIter d y (H.symm (D₁.φ z))=criticalIter d y (H.symm 0) at hfEq
    have hHinv0:H.symm 0=0:=H.injective (by rw[H.apply_symm_apply,hH0])
    have hfPow:(H.symm (D₁.φ z))^d=0:=by
      apply add_right_cancel (b:=y)
      rw[hHinv0] at hfEq
      simpa[criticalIter,zero_pow (by omega:d≠0)] using hfEq
    have hz0:D₁.φ z=0:=H.symm.injective ((eq_zero_of_pow_eq_zero hfPow).trans hHinv0.symm)
    rw[←D₁.right z hz,hz0,D₁.ψ0]
  have hProper:∀t∈Ioo (0:ℝ) 1,IsCompact (ball (0:ℂ) 1∩g ⁻¹'closedBall 0 t):=by
    intro t ht
    let C:=D₂.φ ''closedBall (0:ℂ) t
    have hC:IsCompact C:=(isCompact_closedBall _ _).image_of_continuousOn
      (D₂.φd.continuousOn.mono (closedBall_subset_ball ht.2))
    have hCV:C⊆V:=by rintro _ ⟨z,hz,rfl⟩;exact D₂.φb.mapsTo (closedBall_subset_ball ht.2 hz)
    let P:=(criticalIter d y)⁻¹'(H.symm ''C)
    have hP:IsCompact P:=(GeneralMultibrot.PrimitiveActualOneStepSheets.actual_criticalIter_proper hd y).isCompact_preimage (hC.image H.symm.continuous)
    have hPU:H ''P⊆U:=by
      rintro _ ⟨w,hw,rfl⟩
      obtain ⟨v,hv,he⟩:=hw
      have hGv:T v<(d:ℝ)*r:=hCV hv
      change greenPotential d y (H.symm (H w))<r
      rw[H.symm_apply_apply]
      change H.symm v=criticalIter d y w at he
      dsimp[T,matedGreen] at hGv
      rw[he,greenPotential_step d hd] at hGv
      exact lt_of_mul_lt_mul_left hGv (by linarith)
    have hPE:H ''P=U∩(fn q)⁻¹'C:=by
      ext z
      constructor
      · intro hz
        have hzU:=hPU hz
        obtain ⟨w,hw,rfl⟩:=hz
        refine ⟨hzU,?_⟩
        obtain ⟨v,hv,he⟩:=hw
        change fn q (H w)∈C
        rw[hConj (hUX hzU)]
        change H (criticalIter d y (H.symm (H w)))∈C
        rw[H.symm_apply_apply,←he,H.apply_symm_apply]
        exact hv
      · intro hz
        refine ⟨H.symm z,?_,H.apply_symm_apply z⟩
        refine ⟨fn q z,hz.2,?_⟩
        change H.symm (fn q z)=criticalIter d y (H.symm z)
        rw[hConj (hUX hz.1)]
        exact H.symm_apply_apply _
    have hQ:IsCompact (U∩(fn q)⁻¹'C):=hPE ▸ hP.image H.continuous
    have he:D₁.ψ '' (U∩(fn q)⁻¹'C)=ball (0:ℂ) 1∩g ⁻¹'closedBall 0 t:=by
      ext z;constructor
      · rintro ⟨w,hw,rfl⟩
        refine ⟨D₁.ψb.mapsTo hw.1,?_⟩
        obtain ⟨u,hu,he⟩:=hw.2
        change D₂.ψ (fn q (D₁.φ (D₁.ψ w)))∈closedBall 0 t
        rw[D₁.left w hw.1,←he,D₂.right u (closedBall_subset_ball ht.2 hu)]
        exact hu
      · rintro ⟨hz,hzg⟩
        refine ⟨D₁.φ z,⟨D₁.φb.mapsTo hz,?_⟩,D₁.right z hz⟩
        refine ⟨g z,hzg,?_⟩
        exact D₂.left _ (hMaps (D₁.φb.mapsTo hz))
    rw[←he]
    exact hQ.image_of_continuousOn (D₁.ψd.continuousOn.mono inter_subset_left)
  obtain ⟨k,hk,ω,hω,hPow⟩:=proper_disk_single_zero_power hgd hgm hg0 hUnique hProper
  have hPhi:AnalyticAt ℂ D₁.φ 0:=D₁.φd.analyticAt (ball_mem_nhds _ one_pos)
  have hPhiD:deriv D₁.φ 0≠0:=ProperExterior.deriv_ne_zero_of_injOn
    isOpen_ball D₁.φd D₁.φb.injOn (mem_ball_self one_pos)
  have hPsi:AnalyticAt ℂ D₂.ψ (fn q 0):=D₂.ψd.analyticAt (hV.mem_nhds hq0V)
  have hPsiD:deriv D₂.ψ (fn q 0)≠0:=ProperExterior.deriv_ne_zero_of_injOn hV D₂.ψd D₂.ψb.injOn hq0V
  have hOne:=hPsi.analyticOrderAt_eq_one_of_zero_deriv_ne_zero D₂.ψ0 hPsiD
  have hQg:AnalyticAt ℂ (fn q) 0:=(fn_diff q).1.analyticAt (hX.mem_nhds hX0)
  have hOrd:analyticOrderAt g 0=(d:ℕ∞):=by
    change analyticOrderAt ((D₂.ψ∘fn q)∘D₁.φ) 0=_
    rw[analyticOrderAt_comp_of_deriv_ne_zero hPhi hPhiD,D₁.φ0,
      hPsi.analyticOrderAt_comp hQg,hOne,actual_tan_centered_order (by omega) hX hX0 q,one_mul]
  have hω0:ω≠0:=norm_ne_zero_iff.1 (by rw[hω];norm_num)
  have hEq:g=ᶠ[𝓝 (0:ℂ)]fun z=>ω*z^k:=Filter.eventually_of_mem (ball_mem_nhds _ one_pos) (fun z hz=>hPow hz)
  have hOrdK:analyticOrderAt g 0=(k:ℕ∞):=by
    rw[analyticOrderAt_congr hEq]
    have he:(fun z:ℂ=>ω*z^k)=(fun _=>ω)*(id:ℂ→ℂ)^k:=rfl
    rw[he,analyticOrderAt_mul analyticAt_const (analyticAt_id.pow k),
      analyticOrderAt_const,if_neg hω0,analyticOrderAt_pow analyticAt_id,analyticOrderAt_id]
    simp
  have hkd:k=d:=by exact_mod_cast hOrdK.symm.trans hOrd
  have hPower:∀z∈ball (0:ℂ) 1,fn q (D₁.φ z)=D₂.φ (ω*z^d):=by
    intro z hz
    have he : g z = ω * z^k := hPow hz
    rw [hkd] at he
    rw [←he]
    exact (D₂.left _ (hMaps (D₁.φb.mapsTo hz))).symm
  let L:Frame d (fn q):=⟨U,V,hU,hV,hUc,hStrict,D₁,D₂,ω,hω,hPower⟩
  have hFill:fill L=H ''filledJuliaSet d y:=by
    ext z
    constructor
    · intro hz
      let w:=H.symm z
      have hIter:∀j,(criticalIter d y)^[j] w=H.symm ((fn q)^[j] z):=by
        intro j
        induction j with
        |zero=>rfl
        |succ j ih=>
          rw[iterate_succ_apply',iterate_succ_apply',ih,hConj (hUX (hz j))]
          exact (H.symm_apply_apply _).symm
      have hK:w∈filledJuliaSet d y:=by
        change Bornology.IsBounded (range fun j:ℕ=>(criticalIter d y)^[j] w)
        apply ((hUc.image H.symm.continuous).isBounded).subset
        rintro _ ⟨j,rfl⟩
        change (criticalIter d y)^[j] w ∈ H.symm '' closure U
        rw[hIter]
        exact mem_image_of_mem _ (subset_closure (hz j))
      exact ⟨w,hK,H.apply_symm_apply z⟩
    · rintro ⟨w,hw,rfl⟩
      have hG(j:ℕ):(criticalIter d y)^[j] w∈filledJuliaSet d y:=by
        induction j with
        |zero=>exact hw
        |succ j ih=>
          rw[iterate_succ_apply']
          change (criticalIter d y)^[j] w∈(criticalIter d y)⁻¹'filledJuliaSet d y
          rwa[preimage_filledJuliaSet hd]
      have hMem(j:ℕ):H ((criticalIter d y)^[j] w)∈U:=by
        change greenPotential d y (H.symm (H ((criticalIter d y)^[j] w)))<r
        rw[H.symm_apply_apply,greenPotential_zero_of_mem_filled hd (hG j)]
        exact hr
      have hI(j:ℕ):(fn q)^[j] (H w)=H ((criticalIter d y)^[j] w):=by
        induction j with
        |zero=>rfl
        |succ j ih=>rw[iterate_succ_apply',iterate_succ_apply',ih,hConj (hUX (hMem j))]
                    simp[conjugateIter]
      intro j
      exact hI j ▸ hMem j
  have hZero:(0:ℂ)∈filledJuliaSet d y:=(mem_multibrotSet_iff_zero_mem_filled d y).1 hy
  exact ⟨L,rfl,rfl,hUclX,hFill,hFill.symm ▸ (hH0 ▸ mem_image_of_mem H hZero)⟩
end GeneralMultibrot.ActualPrimitiveMatedTanProperFrame
