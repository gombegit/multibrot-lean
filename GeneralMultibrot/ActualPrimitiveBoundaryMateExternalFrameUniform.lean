/- Actual distinct-label mated returns converge in the SAME normalized
Tan Banach slice at a boundary hybrid class. They retain genuine
hybrid charts and their full filled sets in that prescribed slice.
No hyperbolicity-density premise; any distinct connected labels
approaching the actual boundary parameter suffice. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryMatingAnchoredExternal
public import GeneralMultibrot.ActualPrimitiveMovingScaleConvergence
public import Mathlib.Topology.MetricSpace.Thickening
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Asymptotics
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveBoundaryMatingAnchoredExternal GeneralMultibrot.ActualPrimitiveMatedJetNormalization
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMovingScaleConvergence hiding Joint
open GeneralMultibrot.ActualPrimitiveExteriorMating (cross)
open GeneralMultibrot.ActualUniformGRPrincipal
open GeneralMultibrot.RigidityLocalQC (qc_comp)
namespace GeneralMultibrot.ActualPrimitiveBoundaryMateExternalFrameUniform
set_option maxHeartbeats 5000000

private theorem actual_iteratedDeriv_local_uniform {F:ℕ→ℂ→ℂ}{G:ℂ→ℂ}{W:Set ℂ}
    (hW:IsOpen W)(hF:∀ᶠ j in atTop,DifferentiableOn ℂ (F j) W)
    (hConv:TendstoLocallyUniformlyOn F G atTop W)(n:ℕ):
    TendstoLocallyUniformlyOn (fun j=>iteratedDeriv n (F j)) (iteratedDeriv n G) atTop W:=by
  have hAn(k:ℕ):∀ᶠ j in atTop,AnalyticOnNhd ℂ (iteratedDeriv k (F j)) W:=by
    induction k with
    |zero=>simpa using hF.mono (fun j hj=>hj.analyticOnNhd hW)
    |succ k ih=>filter_upwards[ih] with j hj
                simpa only[iteratedDeriv_succ] using hj.deriv
  induction n with
  |zero=>simpa using hConv
  |succ n ih=>
    simpa only [iteratedDeriv_succ, Function.comp_def] using!
      ih.deriv ((hAn n).mono fun j hj=>hj.differentiableOn) hW

private theorem actual_nrm_jet {d:ℕ}(hd:0<d){g:ℂ→ℂ}(hg:AnalyticAt ℂ g 0)
    (hN:Nrm d g):iteratedDeriv d g 0=(d.factorial:ℂ):=by
  let R:ℂ→ℂ:=fun z=>g z-g 0-z^d
  have hR:AnalyticAt ℂ R 0:=(hg.sub analyticAt_const).sub (analyticAt_id.pow d)
  have hOrd:((d+1:ℕ):ℕ∞)≤analyticOrderAt R 0:=by
    have he:=hR.analyticOrderAt_le_of_isBigO hN
    rw[show (fun z:ℂ=>z^(d+1))=(id:ℂ→ℂ)^(d+1) from rfl,
      analyticOrderAt_pow analyticAt_id,analyticOrderAt_id] at he
    simpa using he
  have hRder:iteratedDeriv d R 0=0:=(natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hR).1 hOrd d (by omega)
  change iteratedDeriv d ((fun z=>g z-g 0)-(fun z:ℂ=>z^d)) 0=0 at hRder
  have hg' : AnalyticAt ℂ (fun z => g z - g 0) 0 := hg.sub analyticAt_const
  have hp : AnalyticAt ℂ (fun z : ℂ => z^d) 0 := analyticAt_id.pow d
  rw [iteratedDeriv_sub hg'.contDiffAt hp.contDiffAt,
    actual_iteratedDeriv_sub_critical_value g hd,iteratedDeriv_fun_pow_zero,ite_eq_left rfl] at hRder
  exact sub_eq_zero.1 hRder

/-- Genuine normalized distinct-label models on one fixed closed
Banach domain. The only source inputs beyond actual boundary mating
are a smaller compactly enclosed domain and the supplied sequence of
distinct connected model labels. -/
theorem actual_boundary_mate_external_frame_sequence_uniform
    {d:ℕ}(hd:2≤d){a:ℂ}(ha:a∈frontier (multibrotSet d))
    {K O U V:Set ℂ}(hK:IsCompact K)(hO:IsOpen O)
    (hV:IsOpen V)(hKV:K⊆V)(hVU:V⊆U)
    (hU:IsOpen U)(hUb:Bornology.IsBounded U)(hKU:K⊆U)(h0:(0:ℂ)∈U)
    {H:ℂ≃ₜℂ}{β:BeltramiCoeff}(hH:IsQCAnalytic H β)(hH0:H 0=0)
    (hImg:H ''K=filledJuliaSet d a)(hHhyb:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ H z)
    {g:ℂ→ℂ}(hg:DifferentiableOn ℂ g O)(hConj:∀z∈O,H (g z)=criticalIter d a (H z))
    {ξ:ℝ}(hξ:0<ξ)(hCollar:{w|greenPotential d a w<ξ}⊆H ''O)
    (hUroom:closure U⊆O∩H⁻¹'{z|greenPotential d a z<ξ})
    (p:Tan d U)(hp:EqOn (fn p) g (closure U))
    {c:ℕ→ℂ}(hc:∀j,c j∈multibrotSet d)(hcNe:∀j,c j≠a)(hcLim:Tendsto c atTop (𝓝 a)):
    ∃φ:ℕ→ℕ,StrictMono φ∧∃q:ℕ→Tan d U,∃A:ℕ→ℂ≃ₜℂ,∃G:ℂ≃ₜℂ,
      (∀z,Joint (fun j=>⇑(A j)) G z)∧(∀z,Joint (fun j=>⇑((A j).symm)) G.symm z)∧
      G 0=0∧G '' filledJuliaSet d a=K∧
      (∀z∉filledJuliaSet d a,G z=H.symm z)∧
      EqOn (conjugateIter d a G) g (O∩H⁻¹'{z|greenPotential d a z<ξ})∧
      Tendsto q atTop (𝓝 p)∧
      (∀z∉filledJuliaSet d a,Tendsto (fun j=>A j z) atTop (𝓝 (H.symm z)))∧
      (∀j,DifferentiableOn ℂ (A j∘cross d hd a (c (φ j))∘H) Kᶜ)∧
      (∀j,DifferentiableOn ℂ (conjugateIter d (c (φ j)) (A j))
        (A j '' {z|greenPotential d (c (φ j)) z<ξ}))∧
      (∀j,Nrm d (conjugateIter d (c (φ j)) (A j)))∧
      (∀j,IsQCGeometric (A j) β.K)∧
      ∀j,∃γ:BeltramiCoeff,IsQCAnalytic (A j) γ∧A j 0=0∧
        (A j) ''filledJuliaSet d (c (φ j))⊆V∧
        (∀ᵐ z:ℂ,z∈filledJuliaSet d (c (φ j))→DifferentiableAt ℂ (A j) z)∧
        EqOn (fn (q j)) (conjugateIter d (c (φ j)) (A j)) (closure U):=by
  obtain ⟨φ,D,E,u,v,O₀,hφ,hu,hO₀,hKO₀,hOsub,hOFixed,hImage,hJ,hJI,hDgeo,hDhol,
    hAff,hEq,hLim,hv,hDdata,hRoom,hDext⟩:=actual_boundary_mating_subsequence_anchored_external hd ha hK hH hH0 hImg hHhyb
      hO (hKU.trans (subset_closure.trans (hUroom.trans inter_subset_left))) hg hConj hξ hCollar hc hcLim
  subst v
  have hUO:closure U⊆O₀:=by rwa[hOFixed]
  have hUC:IsCompact (closure U):=hUb.isCompact_closure
  let Q(j:ℕ)(z:ℂ):ℂ:=conjugateIter d (c (φ j)) (D j) (u*z)/u
  let R(j:ℕ):ℂ≃ₜℂ:=(D j).trans (Homeomorph.mulLeft₀ u⁻¹ (inv_ne_zero hu))
  have hRQ:∀j,Q j=conjugateIter d (c (φ j)) (R j):=by
    intro j
    funext z
    change D j (criticalIter d (c (φ j)) ((D j).symm (u*z)))/u=
      u⁻¹*D j (criticalIter d (c (φ j)) ((D j).symm ((u⁻¹)⁻¹*z)))
    rw[inv_inv,div_eq_mul_inv,mul_comm]
  have hQConv:TendstoLocallyUniformlyOn Q g atTop O₀:=by
    have hh:UniformContinuous (fun z:ℂ=>z/u):=uniformContinuous_div_const' u
    have h:=hh.comp_tendstoLocallyUniformlyOn hLim
    apply (h.congr_right (fun z hz=>by
      change (u*g z+0)/u=g z
      rw[add_zero,mul_comm, mul_div_cancel_right₀ _ hu])).congr
    intro j z hz
    change conjugateIter d (c (φ j)) (D j) (u*z+0)/u=Q j z
    rw[add_zero]
  obtain ⟨δ,hδ,hδsub⟩:=hUC.exists_cthickening_subset_open hO₀ hUO
  let W:=thickening δ (closure U)
  have hW:IsOpen W:=isOpen_thickening
  have hUW:closure U⊆W:=self_subset_thickening hδ _
  have hWC:IsCompact (closure W):=(hUC.cthickening (r:=δ)).of_isClosed_subset isClosed_closure
    (closure_thickening_subset_cthickening _ _)
  have hWO:closure W⊆O₀:=(closure_thickening_subset_cthickening _ _).trans hδsub
  have hQhol:∀ᶠ j in atTop,DifferentiableOn ℂ (Q j) W:=by
    filter_upwards[hRoom _ hWC hWO] with j hj
    exact (((hDhol j).comp ((differentiableOn_const (u:ℂ)).mul differentiableOn_id)
      (fun z hz=>hj ⟨z,subset_closure hz,by simp⟩)).div_const u)
  have hW0:(0:ℂ)∈W:=hUW (subset_closure h0)
  have hNrm:Nrm d g:=by
    have hh:=fn_nrm (by omega:d>0) hU h0 p
    apply hh.congr'
    · filter_upwards[hU.mem_nhds h0] with z hz
      rw[hp (subset_closure hz),hp (subset_closure h0)]
    · exact EventuallyEq.rfl
  have hGJet:iteratedDeriv d g 0=(d.factorial:ℂ):=
    actual_nrm_jet (by omega) (hg.analyticAt (hO.mem_nhds (hOsub (hUO (subset_closure h0))))) hNrm
  let b(j:ℕ):ℂ:=iteratedDeriv d (Q j) 0/(d.factorial:ℂ)
  have hb:Tendsto b atTop (𝓝 (1:ℂ)):=by
    have hD:=actual_iteratedDeriv_local_uniform hW hQhol (hQConv.mono (subset_closure.trans hWO)) d
    have he:=(hD.tendsto_at hW0).div_const (d.factorial:ℂ)
    have hdF:(d.factorial:ℂ)≠0:=by exact_mod_cast d.factorial_ne_zero
    rwa[hGJet,div_self hdF] at he
  have hR0(j:ℕ):R j 0=0:=by
    obtain ⟨γ,hγ,hD0,_⟩:=hDdata j
    change u⁻¹*D j 0=0
    rw[hD0,mul_zero]
  have hDer:∀ᶠ j in atTop,(∀i:ℕ,0 < i → i<d→iteratedDeriv i (Q j) 0=0)∧b j≠0:=by
    filter_upwards[hQhol] with j hj
    have hAn:AnalyticAt ℂ (conjugateIter d (c (φ j)) (R j)) 0:=hRQ j ▸ hj.analyticAt (hW.mem_nhds hW0)
    obtain ⟨hD,hNZ⟩:=actual_mated_critical_derivatives hd (R j) (hR0 j) hAn
    rw[←hRQ j] at hD hNZ
    exact ⟨hD,div_ne_zero hNZ (by exact_mod_cast d.factorial_ne_zero)⟩
  let b'(j:ℕ):ℂ:=if b j=0 then 1 else b j
  have hbp:Tendsto b' atTop (𝓝 (1:ℂ)):=hb.congr'
    (hDer.mono fun j hj=>by dsimp[b'];rw[if_neg hj.2])
  have hbpNZ:∀j,b' j≠0:=fun j=>by dsimp[b'];split_ifs with h;exact one_ne_zero;exact h
  obtain ⟨s,hs,hsNZ,hsPow⟩:=actual_continuous_normalizing_scale hd hbp hbpNZ
    (one_ne_zero: (1:ℂ)≠0) (by simp)
  let P(j:ℕ)(z:ℂ):ℂ:=s j*Q j ((s j)⁻¹*z)
  let A(j:ℕ):ℂ≃ₜℂ:=(R j).trans (Homeomorph.mulLeft₀ (s j) (hsNZ j))
  have hPform(j:ℕ):P j=conjugateIter d (c (φ j)) (A j):=by
    funext z
    dsimp[P,A]
    rw[hRQ j]
    rfl
  have hPC:TendstoLocallyUniformlyOn P g atTop O₀:=by
    have hInvLim:Tendsto (fun j=>(s j)⁻¹) atTop (𝓝 (1:ℂ)):=by simpa using hs.inv₀ one_ne_zero
    have hMaps:MapsTo (fun z:ℂ=>(1:ℂ)*z) O₀ O₀:=by simp[MapsTo]
    have hh:=actual_moving_scale_convergence hO₀ (hg.continuousOn.mono hOsub) hQConv
      hInvLim one_ne_zero hMaps
    apply (hh.congr_right (fun z hz=>by simp)).congr
    intro j z hz
    change Q j ((s j)⁻¹*z)/(s j)⁻¹=s j*Q j ((s j)⁻¹*z)
    rw[div_inv_eq_mul,mul_comm]
  have hPU:∀ᶠ j in atTop,MapsTo (fun z:ℂ=>(s j)⁻¹*z) (closure U) W:=
    actual_moving_scale_compact_source (by simpa using hs.inv₀ one_ne_zero) hW hUC
      (fun z hz=>by simpa using hUW hz)
  have hPN:∀ᶠ j in atTop,Nrm d (P j)∧DiffContOnCl ℂ (P j) U:=by
    filter_upwards[hQhol,hDer,hPU] with j hjQ hjD hjU
    have hA:AnalyticAt ℂ (Q j) 0:=hjQ.analyticAt (hW.mem_nhds hW0)
    have he:(s j)^(d-1)=b j:=by
      have h:=hsPow j
      rwa[show b' j=b j from if_neg hjD.2] at h
    have hN:Nrm d (P j):=actual_scaling_normalizes_critical_jet hd hA hjD.1 (hsNZ j) he
    have hDiff:DifferentiableOn ℂ (P j) (closure U):=
      ((hjQ.comp ((differentiableOn_const ((s j)⁻¹:ℂ)).mul differentiableOn_id) hjU).const_mul _)
    exact ⟨hN,⟨hDiff.mono subset_closure,hDiff.continuousOn⟩⟩
  -- actual physical compact filled sets in the chosen fixed Banach domain:
  have hAK:∀ᶠ j in atTop,A j ''filledJuliaSet d (c (φ j))⊆V:=by
    by_contra hn
    have hFreq:∃ᶠ j in atTop,¬A j ''filledJuliaSet d (c (φ j))⊆V:=by
      simpa only[Filter.Frequently,not_not] using hn
    obtain ⟨ψ,hψ,hBad⟩:=extraction_of_frequently_atTop hFreq
    have hWit(j:ℕ):∃z∈filledJuliaSet d (c (φ (ψ j))),A (ψ j) z∉V:=by
      by_contra! h
      apply hBad j
      rintro _ ⟨z,hz,rfl⟩
      exact h z hz
    choose z hz hzU using hWit
    have hzB(j:ℕ):z j∈closedBall (0:ℂ) 3:=
      by
        have h := mem_closedBall_zero_iff.1 (multibrotSet_subset_closedBall hd (hc (φ (ψ j))))
        exact closedBall_subset_closedBall (show 1 + ‖c (φ (ψ j))‖ ≤ 3 by linarith)
          (filledJuliaSet_subset_closedBall hd _ (hz j))
    obtain ⟨z₀,hz₀,χ,hχ,hZ⟩:=(isCompact_closedBall (0:ℂ) 3).tendsto_subseq hzB
    have hIdx:Tendsto (ψ∘χ) atTop atTop:=hψ.tendsto_atTop.comp hχ.tendsto_atTop
    have hP:greenPotential d a z₀=0:=by
      have hV:=((continuous_greenPotential d hd).tendsto (a,z₀)).comp
        ((hcLim.comp (hφ.tendsto_atTop.comp hIdx)).prodMk_nhds hZ)
      exact tendsto_nhds_unique hV (tendsto_const_nhds.congr (fun j=>
        (greenPotential_zero_of_mem_filled hd (hz (χ j))).symm))
    have hzK:z₀∈filledJuliaSet d a:=(mem_filledJuliaSet_iff_green hd).2 hP
    have hIm:(fun z:ℂ=>u*z) ''K=E ''filledJuliaSet d a:=by simpa only[add_zero] using hImage
    have hEK:E z₀∈(fun z:ℂ=>u*z) ''K:=hIm.symm ▸ mem_image_of_mem E hzK
    obtain ⟨k,hk,hke⟩:=hEK
    have hAeq(j:ℕ)(z:ℂ):A j z=s j*(u⁻¹*D j z):=rfl
    have hDLim:Tendsto (fun j=>D (ψ (χ j)) (z (χ j))) atTop (𝓝 (E z₀)):=
      (hJ z₀).at hIdx hZ
    have hALim:Tendsto (fun j=>A (ψ (χ j)) (z (χ j))) atTop (𝓝 k):=by
      have h:= (hs.comp hIdx).mul (hDLim.const_mul u⁻¹)
      have hkEq:1*(u⁻¹*E z₀)=k:=by
        change u * k = E z₀ at hke
        rw [←hke,one_mul,inv_mul_cancel_left₀ hu]
      rw[hkEq] at h
      exact h.congr (fun j=>(hAeq _ _).symm)
    have hBad':∀ᶠ j in atTop,False:=(hALim.eventually (hV.mem_nhds (hKV hk))).mono
      (fun j hj=>hzU (χ j) hj)
    exact hBad'.exists.elim fun _ h => h
  obtain ⟨N,hN⟩:=eventually_atTop.1 (hPN.and hAK)
  let η:ℕ→ℕ:=fun j=>j+N
  have hη:StrictMono η:=fun i j hij=>by dsimp[η];omega
  have hGood(j:ℕ):=hN (η j) (by dsimp[η];omega)
  have hTanEx(j:ℕ):∃q':Tan d U,EqOn (fn q') (P (η j)) (closure U):=by
    have hDiff:DiffContOnCl ℂ (fun z=>P (η j) z-z^d) U:=(hGood j).1.2.sub
      (differentiable_pow d).differentiableOn.diffContOnCl
    have hRem:(fun z=> (P (η j) z-z^d)-(P (η j) 0-0^d)) =O[𝓝 0] (fun z:ℂ=>z^(d+1)):=by
      apply (hGood j).1.1.congr_left
      intro z
      rw[zero_pow (by omega:d≠0)]
      ring
    obtain ⟨q',hq'⟩:=exists_tan hUb hDiff hRem
    exact ⟨q',fun z hz=>by rw[fn_of _ hz,hq' ⟨z,hz⟩,sub_add_cancel]⟩
  choose q hq using hTanEx
  have hPCU:TendstoUniformlyOn P g atTop (closure U):=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hUC).1 (hPC.mono hUO)
  have hqLim:Tendsto q atTop (𝓝 p):=by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards[hη.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.1 hPCU (ε/2) (by positivity))] with j hj
    rw[dist_eq_norm]
    refine (tan_dist_le (C := ε / 2) (by positivity) (fun z hz=>?_)).trans_lt (by linarith)
    rw[hq j hz,hp hz]
    exact (by simpa only[dist_eq_norm,norm_sub_rev] using (hj z hz).le)
  have hExteriorMark:∀z∉filledJuliaSet d a,Tendsto (fun j=>A (η j) z) atTop (𝓝 (H.symm z)):=by
    intro z hz
    have hx:H.symm z∉K:=by
      intro hk;apply hz;rw[←hImg,←H.apply_symm_apply z];exact mem_image_of_mem H hk
    have hE:E z=u*H.symm z:=by simpa using hAff (H.symm z) hx
    have hDZ:=((hJ z).pt.comp hη.tendsto_atTop)
    have hScale:= (hs.comp hη.tendsto_atTop).mul (hDZ.const_mul u⁻¹)
    have he:1*(u⁻¹*E z)=H.symm z:=by rw[hE,one_mul,inv_mul_cancel_left₀ hu]
    rw[he] at hScale
    exact hScale.congr fun j=>rfl
  have hExterior:∀j,DifferentiableOn ℂ ((A (η j))∘cross d hd a (c (φ (η j)))∘H) Kᶜ:=by
    intro j
    have hh: DifferentiableOn ℂ (fun z=>s (η j)*(u⁻¹*(D (η j)∘cross d hd a (c (φ (η j)))∘H) z)) Kᶜ:=
      (differentiableOn_const _).mul ((differentiableOn_const _).mul (hDext (η j)))
    exact hh.congr fun z hz=>rfl
  have hCapHol:∀j,DifferentiableOn ℂ (conjugateIter d (c (φ (η j))) (A (η j)))
      (A (η j) '' {z|greenPotential d (c (φ (η j))) z<ξ}):=by
    intro j
    let k:=η j
    have hMap:MapsTo (fun z:ℂ=>u*((s k)⁻¹*z))
        (A k '' {z|greenPotential d (c (φ k)) z<ξ})
        (D k '' {z|greenPotential d (c (φ k)) z<ξ}):=by
      rintro _ ⟨z,hz,rfl⟩
      refine ⟨z,hz,?_⟩
      change D k z=u*((s k)⁻¹*(s k*(u⁻¹*D k z)))
      rw[inv_mul_cancel_left₀ (hsNZ k),mul_inv_cancel_left₀ hu]
    have hh: Differentiable ℂ (fun z:ℂ=>u*((s k)⁻¹*z)):=by fun_prop
    have hk:=(((hDhol k).comp hh.differentiableOn hMap).div_const u).const_mul (s k)
    rw[←hPform k]
    exact hk
  let G:ℂ≃ₜℂ:=E.trans (Homeomorph.mulLeft₀ u⁻¹ (inv_ne_zero hu))
  have hG0:G 0=0:=by
    have hE0:E 0=0:=tendsto_nhds_unique ((hJ 0).pt)
      (tendsto_const_nhds.congr (fun j=>by obtain ⟨_,_,h,_⟩:=hDdata j;exact h.symm))
    change u⁻¹*E 0=0
    rw[hE0,mul_zero]
  have hGImg:G '' filledJuliaSet d a=K:=by
    have hIm:(fun z:ℂ=>u*z) ''K=E ''filledJuliaSet d a:=by simpa only[add_zero] using hImage
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨k,hk,he⟩:=hIm.symm ▸ mem_image_of_mem E hw
      change u⁻¹*E w∈K
      rw[←he,inv_mul_cancel_left₀ hu];exact hk
    · intro hz
      obtain ⟨w,hw,he⟩:=hIm ▸ mem_image_of_mem (fun z:ℂ=>u*z) hz
      refine ⟨w,hw,?_⟩
      change u⁻¹*E w=z
      rw[he,inv_mul_cancel_left₀ hu]
  have hGExt:∀z∉filledJuliaSet d a,G z=H.symm z:=by
    intro z hz
    have hx:H.symm z∉K:=by
      intro hk;apply hz;rw[←hImg,←H.apply_symm_apply z];exact mem_image_of_mem H hk
    have hE:E z=u*H.symm z:=by simpa using hAff (H.symm z) hx
    change u⁻¹*E z=H.symm z
    rw[hE,inv_mul_cancel_left₀ hu]
  have hGReturn:EqOn (conjugateIter d a G) g (O∩H⁻¹'{z|greenPotential d a z<ξ}) :=by
    intro z hz
    have he:=hEq (show z∈O₀ by rwa[hOFixed])
    change conjugateIter d a E (u*z+0)=u*g z+0 at he
    rw[add_zero,add_zero] at he
    change u⁻¹*E (criticalIter d a (E.symm ((u⁻¹)⁻¹*z)))=g z
    rw[inv_inv]
    change u⁻¹*(conjugateIter d a E (u*z))=g z
    rw[he,inv_mul_cancel_left₀ hu]
  have hAJ:∀z,Joint (fun j=>⇑(A (η j))) G z:=by
    intro z
    have h1: Tendsto (fun v:ℕ × ℂ=>s (η v.1)) (atTop×ˢ𝓝 z) (𝓝 (1:ℂ)):=
      hs.comp (hη.tendsto_atTop.comp tendsto_fst)
    have h2:=((hJ z).at (hη.tendsto_atTop.comp tendsto_fst) tendsto_snd).const_mul u⁻¹
    simpa [A,R,G,Joint] using h1.mul h2
  have hAI:∀z,Joint (fun j=>⇑((A (η j)).symm)) G.symm z:=by
    intro z
    have h1: Tendsto (fun v:ℕ × ℂ=>(s (η v.1))⁻¹) (atTop×ˢ𝓝 z) (𝓝 (1:ℂ)):=by
      simpa using (hs.comp (hη.tendsto_atTop.comp tendsto_fst)).inv₀ one_ne_zero
    have h2: Tendsto (fun v:ℕ × ℂ=>u*((s (η v.1))⁻¹*v.2)) (atTop×ˢ𝓝 z) (𝓝 (u*z)):=by
      simpa using (h1.mul (show Tendsto Prod.snd (atTop×ˢ𝓝 z) (𝓝 z) from tendsto_snd)).const_mul u
    have hh: Tendsto (fun v:ℕ × ℂ=>(D (η v.1)).symm (u*((s (η v.1))⁻¹*v.2)))
        (atTop×ˢ𝓝 z) (𝓝 (E.symm (u*z))):=(hJI (u*z)).at (hη.tendsto_atTop.comp tendsto_fst) h2
    simpa [Joint,A,R,G] using hh
  have hAGeo:∀j,IsQCGeometric (A (η j)) β.K:=by
    intro j
    have hge:=isQCGeometric_affine_comp (d:=0) (hDgeo (η j))
      (mul_ne_zero (hsNZ (η j)) (inv_ne_zero hu))
    convert hge using 1
    funext z
    change s (η j)*(u⁻¹*D (η j) z)=(s (η j)*u⁻¹)*D (η j) z+0
    ring
  refine ⟨φ∘η,hφ.comp hη,q,A∘η,G,hAJ,hAI,hG0,hGImg,hGExt,hGReturn,hqLim,hExteriorMark,hExterior,hCapHol,
    (fun j=>by rw [Function.comp_apply, Function.comp_apply, ←hPform];exact (hGood j).1.1),hAGeo,?_⟩
  intro j
  obtain ⟨γ,hDqc,hD0,hDhyb⟩:=hDdata (η j)
  have hAform(z:ℂ):A (η j) z=(s (η j)*u⁻¹)*D (η j) z:=by
    dsimp[A,R];ring
  obtain ⟨γA,hAffQc,_⟩:=actual_affine_K_one (mul_ne_zero (hsNZ (η j)) (inv_ne_zero hu)) 0
  have hAffQc':IsQCAnalytic (fun z:ℂ=>(s (η j)*u⁻¹)*z) γA:=by simpa using hAffQc
  obtain ⟨γ',hAQ⟩:=qc_comp hAffQc' hDqc
  have hAQ':IsQCAnalytic (A (η j)) γ':=by
    convert hAQ using 1
    funext z
    exact hAform z
  refine ⟨γ',hAQ',?_,(hGood j).2,?_,?_⟩
  · rw[Function.comp_apply,hAform,hD0,mul_zero]
  · filter_upwards[hDhyb] with z hz hzK
    exact ((hz hzK).const_mul (s (η j)*u⁻¹)).congr_of_eventuallyEq (Eventually.of_forall hAform)
  · intro z hz
    exact (hq j hz).trans (congrFun (hPform (η j)) z)

end GeneralMultibrot.ActualPrimitiveBoundaryMateExternalFrameUniform
