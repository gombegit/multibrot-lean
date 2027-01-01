/- Build the genuine quotient comparison of one physical phase.
The local return conjugacy comes from its actual hybrid/model
comparison; homogenization retains the local germ. Connected
punctured phase logs choose one exact lift, and the actual
target-access winding forces the true dynamical deck. -/
module
public import GeneralMultibrot.ActualAKLSContactGapAssignment
public import GeneralMultibrot.ActualAKLSPhaseLogAlignment
public import GeneralMultibrot.ActualAKLSHomotheticQCExtension
public import GeneralMultibrot.ActualAKLSForwardMultiplierQuotient

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualAKLSPhysicalAccessContour
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.ActualAKLSHomotheticLogLift
open GeneralMultibrot.ActualAKLSContactGapAssignment GeneralMultibrot.ActualAKLSPhaseLogAlignment
open GeneralMultibrot.ActualAKLSNestedLogNormalization GeneralMultibrot.ActualAKLSHomotheticQCExtension
open GeneralMultibrot.ActualAKLSForwardMultiplierQuotient GeneralMultibrot.ActualAKLSContactQuotientGeometry
namespace GeneralMultibrot.ActualAKLSPhysicalPhaseQuotient
set_option maxHeartbeats 5000000

theorem actual_physical_phase_quotient {d:ℕ}{hd:2≤d}{a b x y:ℂ}{n:ℕ}(hn:0<n)
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    (Ca:ContactCoordinate d hd a x n)(Cb:ContactCoordinate d hd b y n)
    {βa βb:NoWanderingDomains.BeltramiCoeff}
    (hCa:NoWanderingDomains.IsQCAnalytic Ca.ψ βa)(hCb:NoWanderingDomains.IsQCAnalytic Cb.ψ βb)
    (Ua:RayContour Ca)(Ub:RayContour Cb)
    {K K':Set ℂ}(hK:K⊆filledJuliaSet d a)(hK':K'⊆filledJuliaSet d b)
    (hx:x∈K)(hy:y∈K')(hKc:IsPreconnected (K\{x}))(hKn:(K\{x}).Nonempty)
    (hK'c:IsPreconnected K')(hK'n:(K'\{y}).Nonempty)
    {H:ℂ→ℂ}{βH:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H βH)(hHy:H x=y)(hHK:H '' K=K')
    (hConj:∀ᶠ z in 𝓝 x,(criticalIter d b)^[n] (H z)=H ((criticalIter d a)^[n] z))
    {La Lb:ℂ→ℂ}(hLa:ContinuousOn La (K\{x}))(hLb:ContinuousOn Lb (K'\{y}))
    (hLaE:∀z∈K\{x},exp (La z)=Ca.ψ z)(hLbE:∀z∈K'\{y},exp (Lb z)=Cb.ψ z):
    ∃G:ℂ→ℂ,∃βG:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic G βG∧G 0=0∧
      (∀w,G (exp Ca.v*w)=exp Cb.v*G w)∧
      ∃E:ℂ→ℂ,Continuous E∧
        (∀z,exp (E z)=G (exp z))∧(∀z,E (z+angularDeck)=E z+angularDeck)∧
        (∀z,E (z+Ca.v)=E z+Cb.v)∧
        ∃ρ>0,(∀w∈ball (0:ℂ) ρ,G w=Cb.ψ (H (Ca.ψ.symm w)))∧
          (∀z∈K\{x},‖Ca.ψ z‖<ρ→E (La z)=Lb (H z))∧
          ∃Q:ℂ→ℂ,∃βQ:NoWanderingDomains.BeltramiCoeff,
            NoWanderingDomains.IsQCAnalytic Q βQ∧Q 0=0∧
            ∀z,exp (quotientLift Ca.v Cb.v E z)=Q (exp z):=by
  obtain ⟨bI,hI⟩:=hCa.inverse_isQCAnalytic
  have hI':NoWanderingDomains.IsQCAnalytic Ca.ψ.symm bI:=by
    have hEq:Ca.ψ.symm= (hCa.1.1.homeomorph Ca.ψ).symm:=by
      ext w;apply Ca.ψ.injective;rw [Ca.ψ.apply_symm_apply];exact ((hCa.1.1.homeomorph Ca.ψ).apply_symm_apply _).symm
    exact hEq.symm ▸ hI
  obtain ⟨bHI,hHI⟩:=qc_comp hH hI'
  obtain ⟨bG₀,hG₀⟩:=qc_comp hCb hHI
  let G₀:=Cb.ψ∘H∘Ca.ψ.symm
  have hχ0:Ca.ψ.symm 0=x:=by rw [←Ca.ψ0,Ca.ψ.symm_apply_apply]
  have hG₀0:G₀ 0=0:=by change Cb.ψ (H (Ca.ψ.symm 0))=0;rw [hχ0,hHy,Cb.ψ0]
  let u:=exp Ca.v
  let v:=exp Cb.v
  have hu:1<‖u‖:=by dsimp [u];rw [norm_exp,Real.one_lt_exp_iff];exact Ca.vpos
  have hv:1<‖v‖:=by dsimp [v];rw [norm_exp,Real.one_lt_exp_iff];exact Cb.vpos
  have hu0:u≠0:=exp_ne_zero _
  have hv0:v≠0:=exp_ne_zero _
  have hAev:∀ᶠ w in 𝓝 (0:ℂ),u*w∈ball (0:ℂ) Ca.r:=
    (show Continuous (fun w:ℂ=>u*w) by fun_prop).continuousAt.preimage_mem_nhds
      (by rw [mul_zero];exact ball_mem_nhds 0 Ca.rpos)
  have hBev:∀ᶠ w in 𝓝 (0:ℂ),v*G₀ w∈ball (0:ℂ) Cb.r:=
    (continuous_const.mul hG₀.1.1.continuous).continuousAt.preimage_mem_nhds
      (by change ball (0:ℂ) Cb.r∈𝓝 (v*G₀ 0);rw [hG₀0,mul_zero];exact ball_mem_nhds 0 Cb.rpos)
  have hHev:∀ᶠ w in 𝓝 (0:ℂ),(criticalIter d b)^[n] (H (Ca.ψ.symm w))=
        H ((criticalIter d a)^[n] (Ca.ψ.symm w)):=
    ((show Tendsto Ca.ψ.symm (𝓝 (0:ℂ)) (𝓝 x) from by have ht: Tendsto Ca.ψ.symm (𝓝 (0:ℂ)) (𝓝 (Ca.ψ.symm 0)):=Ca.ψ.symm.continuous.continuousAt.tendsto;simpa only [hχ0] using ht)).eventually hConj
  have hEqEv:∀ᶠ w in 𝓝 (0:ℂ),G₀ (u*w)=v*G₀ w:=by
    filter_upwards [hAev,hBev,hHev] with w hwA hwB hwH
    have hA:=Ca.lin _ hwA
    have hB:=Cb.lin _ hwB
    change (criticalIter d a)^[n] (Ca.ψ.symm (u⁻¹*(u*w)))=Ca.ψ.symm (u*w) at hA
    change (criticalIter d b)^[n] (Cb.ψ.symm (v⁻¹*(v*G₀ w)))=Cb.ψ.symm (v*G₀ w) at hB
    rw [←mul_assoc,inv_mul_cancel₀ hu0,one_mul] at hA
    rw [←mul_assoc,inv_mul_cancel₀ hv0,one_mul] at hB
    have hg:Cb.ψ.symm (G₀ w)=H (Ca.ψ.symm w):=Cb.ψ.symm_apply_apply _
    rw [hg] at hB
    change Cb.ψ (H (Ca.ψ.symm (u*w)))=v*G₀ w
    rw [←hA,←hwH,hB,Cb.ψ.apply_symm_apply]
  obtain ⟨R,hR,hBall⟩:=Metric.mem_nhds_iff.1 hEqEv
  obtain ⟨G,βG,hG,_,hG0,hGlocal,hGhom⟩:=actual_homothetic_QC_extension hG₀ hG₀0 hu hv hR hBall
  let S:=K\{x}
  have hHS:MapsTo H S (K'\{y}):=by
    intro z hz
    exact ⟨hHK ▸ mem_image_of_mem H hz.1,fun he=>hz.2 (hH.1.1.injective (he.trans hHy.symm))⟩
  have hLogAB:∀z∈S,exp ((Lb∘H) z)=G₀ (exp (La z)):=by
    intro z hz
    change exp (Lb (H z))=Cb.ψ (H (Ca.ψ.symm (exp (La z))))
    rw [hLbE _ (hHS hz),hLaE _ hz,Ca.ψ.symm_apply_apply]
  have hGloc:G=ᶠ[𝓝 (0:ℂ)]G₀:=Filter.eventually_of_mem (ball_mem_nhds 0 hR) hGlocal
  obtain ⟨E,hEc,hEE,r,hr,hEMatch⟩:=actual_phase_log_lift_germ hG₀ hG₀0 hG hG0 hGloc hKc hKn hLa
    (hLb.comp hH.1.1.continuous.continuousOn hHS) hLogAB
  let B:=Cb.ψ '' K'
  have hBc:IsPreconnected B:=hK'c.image _ Cb.ψ.continuous.continuousOn
  have hB0:(0:ℂ)∈B:=⟨y,hy,Cb.ψ0⟩
  obtain ⟨p,hp⟩:=hK'n
  have hpB:Cb.ψ p∈B:=mem_image_of_mem _ hp.1
  have hp0:Cb.ψ p≠0:=fun he=>hp.2 (Cb.ψ.injective (he.trans Cb.ψ0.symm))
  have hUev:∀ᶠ t:ℝ in atBot,Ca.ψ (realRayTime d hd a (phaseAngle Ua.angle) n t)∈ball (0:ℂ) R:=
    (Ca.ψ.continuous.continuousAt.tendsto.comp (Ua.real_lands hn)).eventually
      (by rw [Ca.ψ0];exact ball_mem_nhds 0 hR)
  obtain ⟨T,hT⟩:=eventually_atBot.1 hUev
  let T₀:=min T (min Ua.T Ub.T)
  have hAvoidA(t:ℝ)(ht:t≤T₀):exp (E (Ua.L t))∉B:=by
    have htT:t≤T:=ht.trans (min_le_left _ _)
    have htA:t≤Ua.T:=ht.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hZ:=hT _ htT
    rw [hEE,Ua.LE _ htA,hGlocal hZ]
    change Cb.ψ (H (Ca.ψ.symm (Ca.ψ (realRayTime d hd a (phaseAngle Ua.angle) n t))))∉B
    rw [Ca.ψ.symm_apply_apply]
    rintro ⟨w,hw,he⟩
    obtain ⟨z,hz,hze⟩:w∈H '' K:=hHK.symm ▸ hw
    have hEq:H (realRayTime d hd a (phaseAngle Ua.angle) n t)=H z:=
      (Cb.ψ.injective he).symm.trans hze.symm
    have hRay:realRayTime d hd a (phaseAngle Ua.angle) n t∈K:=by rw [hH.1.1.injective hEq];exact hz
    exact ray_not_mem_filledJulia hd (globalChart d hd) ha (norm_phaseAngle _) (Real.exp_pos _) (hK hRay)
  have hAvoidB(t:ℝ)(ht:t≤T₀):exp (Ub.L t)∉B:=by
    have htB:t≤Ub.T:=ht.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [Ub.LE _ htB]
    rintro ⟨z,hz,he⟩
    have hRay:realRayTime d hd b (phaseAngle Ub.angle) n t∈K':=Cb.ψ.injective he ▸ hz
    exact ray_not_mem_filledJulia hd (globalChart d hd) hb (norm_phaseAngle _) (Real.exp_pos _) (hK' hRay)
  have hDyn:=actual_phase_comparison_deck hEc hEE hGhom Ua.Lc Ub.Lc Ua.LS Ub.LS Cb.vpos
    hBc hB0 hpB hp0 hAvoidA hAvoidB
  obtain ⟨hEh,hAng⟩:=actual_any_exp_log_lift_homeomorph hG hG0 hEc hEE
  obtain ⟨βE,hEQ,_⟩:=actual_exp_QC_lift hG hEh hEE
  obtain ⟨Q,βQ,hQ,hQ0,hQexp,_⟩:=actual_forward_multiplier_quotient hEQ Ca.vpos Cb.vpos hAng hDyn
  let ρ:=min R r
  have hρ:0<ρ:=lt_min hR hr
  refine ⟨G,βG,hG,hG0,hGhom,E,hEc,hEE,hAng,hDyn,ρ,hρ,?_,?_,Q,βQ,hQ,hQ0,hQexp⟩
  · intro w hw
    exact hGlocal (ball_subset_ball (min_le_left _ _) hw)
  · intro z hz ht
    exact hEMatch _ hz (by rw [hLaE _ hz];exact ht.trans_le (min_le_right _ _))

end GeneralMultibrot.ActualAKLSPhysicalPhaseQuotient
