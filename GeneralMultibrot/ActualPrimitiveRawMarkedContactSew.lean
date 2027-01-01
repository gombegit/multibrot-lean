/- Generic actual central contact sewing for two physical primitive
raw-survivor returns of the same normalized label. The second
physical mark is a true other critical preimage of the characteristic
value phase. No prior indistinguishability or shared relative chart
is supplied. -/
module
public import GeneralMultibrot.ActualPrimitiveRawCharacteristicContactSew
public import GeneralMultibrot.ActualPrimitiveSameModelCycleGerms
public import GeneralMultibrot.ActualAKLSActualBandFamily
public import GeneralMultibrot.ActualAKLSPairedContactFansRepelling
public import GeneralMultibrot.ActualConnectedPieceGap
public import GeneralMultibrot.ActualBetaNoncut
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualConnectedPieceGap
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualAKLSPairedContactFans GeneralMultibrot.ActualAKLSPairedContactFansRepelling
open GeneralMultibrot.ActualAKLSActualBandFamily GeneralMultibrot.ActualAKLSPhysicalAccessContour
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.ActualBetaNoncut
open GeneralMultibrot.ActualNarrowPuzzleRegion GeneralMultibrot.ActualPrimitiveDHNormalizedModelUnique
open GeneralMultibrot.ActualPrimitiveCentralCharacteristicLifts GeneralMultibrot.RayPullbackLanding
open GeneralMultibrot.ActualPrimitiveRawCharacteristicContactSew
open GeneralMultibrot.ActualCharacteristicGapWidth (phaseAngle_ne_of_strict_turn)
open GeneralMultibrot.ActualLandingPhasePeriod (image_ray_lands)
open GeneralMultibrot.ActualShortestPortraitSector (normalize_angle_interval)
namespace GeneralMultibrot.ActualPrimitiveRawMarkedContactSew
set_option maxHeartbeats 5600000

theorem actual_raw_marked_characteristic_one_phase_sew {d p:ℕ}(hd:2≤d)(hp:0<p)
    {c b y v:ℂ}(hc:c∈multibrotSet d)(hb:b∈multibrotSet d)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hAY:A∈landingAngles d hd c y)(hBY:B∈landingAngles d hd c y)
    (hAV:A∈landingAngles d hd b v)(hBV:B∈landingAngles d hd b v)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A)(hBP:(phaseAngle B)^(d^p)=phaseAngle B)
    (hY:ExactPeriodicPoint d c y p)(hV:ExactPeriodicPoint d b v p)
    (hyμ:1<‖cycleMultiplier d c y p‖)(hvμ:1<‖cycleMultiplier d b v p‖)
    (hSame:∀j:ℕ,landingAngles d hd c (orbitPoint d c y j)=landingAngles d hd b (orbitPoint d b v j))
    (R:MarkedReturnData d p c)(S:MarkedReturnData d p b)
    (hFill:littleFill R.L={z:ℂ|∀j:ℕ,((criticalIter d c)^[p*j+1]) z∈closure (narrowPuzzle hd c p A B)})
    (hFill':littleFill S.L={z:ℂ|∀j:ℕ,((criticalIter d b)^[p*j+1]) z∈closure (narrowPuzzle hd b p A B)})
    (hy:y∈criticalIter d c ''littleFill R.L)(hv:v∈criticalIter d b ''littleFill S.L)
    (M:GlobalMarkedModel (y:=y) hd R A)(N:GlobalMarkedModel (y:=v) hd S A)
    {H₀:ℂ→ℂ}{β₀:BeltramiCoeff}(hQC:IsQCAnalytic H₀ β₀)
    (hXY:H₀ ((criticalIter d c)^[p-1] y)=(criticalIter d b)^[p-1] v)
    (hImg:H₀ ''littleFill R.L=littleFill S.L)
    (hConj:∀ᶠ z in 𝓝 ((criticalIter d c)^[p-1] y),
      (criticalIter d b)^[p] (H₀ z)=H₀ ((criticalIter d c)^[p] z)):
    let x:=(criticalIter d c)^[p-1] y
    let x':=(criticalIter d b)^[p-1] v
    let θ:=(d:ℝ)^(p-1)*A
    ∃H:ℂ→ℂ,∃β:BeltramiCoeff,IsQCAnalytic H β∧H x=x'∧
      (∃T:ℝ,∀t≤T,H (realRayTime d hd c (phaseAngle θ) p t)=realRayTime d hd b (phaseAngle θ) p t)∧
      (∃T:ℝ,∀t≤T,H=ᶠ[𝓝 (realRayTime d hd c (phaseAngle θ) p t)] (fun z=>globalChi d hd b (globalPhi d hd c z)))∧
      ∃δ>0,∀z∈(littleFill R.L\{x})∩ball x δ,H=ᶠ[𝓝 z]H₀:=by
  dsimp only
  let x:=(criticalIter d c)^[p-1] y
  let x':=(criticalIter d b)^[p-1] v
  let θ:ℝ:=(d:ℝ)^(p-1)*A
  let θ':ℝ:=(d:ℝ)^(p-1)*B
  have hx:ExactPeriodicPoint d c x p:=by
    refine ⟨hp,?_⟩
    change minimalPeriod (criticalIter d c) ((criticalIter d c)^[p-1] y)=p
    rw[minimalPeriod_apply_iterate (mk_mem_periodicPts hp hY.periodic.2),hY.2]
  have hx':ExactPeriodicPoint d b x' p:=by
    refine ⟨hp,?_⟩
    change minimalPeriod (criticalIter d b) ((criticalIter d b)^[p-1] v)=p
    rw[minimalPeriod_apply_iterate (mk_mem_periodicPts hp hV.periodic.2),hV.2]
  have hxK: x∈littleFill R.L:=(actual_central_representative_nonzero hd hp R hy hyμ).1
  have hxK':x'∈littleFill S.L:=(actual_central_representative_nonzero hd hp S hv hvμ).1
  have hClass:landingAngles d hd c x=landingAngles d hd b x':=hSame (p-1)
  have hθEq:phaseAngle θ=(phaseAngle A)^(d^(p-1)):=by dsimp[θ];rw[←Nat.cast_pow,phaseAngle_pow]
  have hθEq':phaseAngle θ'=(phaseAngle B)^(d^(p-1)):=by dsimp[θ'];rw[←Nat.cast_pow,phaseAngle_pow]
  have hθ:θ∈landingAngles d hd c x:=by
    change Tendsto (rayPt _ _ (phaseAngle θ)) _ _
    rw[hθEq]
    exact image_ray_lands hd (globalChart d hd) hc (norm_phaseAngle A) (p-1) hAY
  have hθ':θ'∈landingAngles d hd c x:=by
    change Tendsto (rayPt _ _ (phaseAngle θ')) _ _
    rw[hθEq']
    exact image_ray_lands hd (globalChart d hd) hc (norm_phaseAngle B) (p-1) hBY
  have hPer:(phaseAngle θ)^(d^p)=phaseAngle θ:=by rw[hθEq,←pow_mul,Nat.mul_comm (d^(p-1)) (d^p),pow_mul,hAP]
  have hθd:(phaseAngle θ)^d=phaseAngle A:=by rw[hθEq,←pow_mul,←pow_succ,show p-1+1=p by omega,hAP]
  have hθd':(phaseAngle θ')^d=phaseAngle B:=by rw[hθEq',←pow_mul,←pow_succ,show p-1+1=p by omega,hBP]
  have hθNe:phaseAngle θ'≠phaseAngle θ:=fun h=>
    phaseAngle_ne_of_strict_turn hAB hB1 (by rwa[←hθd,←hθd',h])
  have hTwo:∃θ'∈landingAngles d hd c x,phaseAngle θ'≠phaseAngle θ:=⟨θ',hθ',hθNe⟩
  have hxμ:1<‖cycleMultiplier d c x p‖:=by
    change 1 < ‖cycleMultiplier d c (orbitPoint d c y (p-1)) p‖;rw[cycleMultiplier_periodic_shift hY.periodic];exact hyμ
  have hxμ':1<‖cycleMultiplier d b x' p‖:=by
    change 1 < ‖cycleMultiplier d b (orbitPoint d b v (p-1)) p‖;rw[cycleMultiplier_periodic_shift hV.periodic];exact hvμ
  obtain ⟨F⟩:=actual_paired_full_contact_fans_global_filled hd hp hc hb hx hxμ hx' hxμ'
    hx.periodic.2 hx'.periodic.2 (hasDerivAt_orbitPoint d c x p) hxμ
    (hasDerivAt_orbitPoint d b x' p) hxμ' hClass hθ hPer hTwo
  let K:=littleFill R.L
  let K':=littleFill S.L
  have hMG:M.G ''K=filledJuliaSet d M.a:=by rw[←M.filled_image];exact image_congr (M.agreement.mono M.fillU)
  have hNG:N.G ''K'=filledJuliaSet d N.a:=by rw[←N.filled_image];exact image_congr (N.agreement.mono N.fillU)
  have hMland:(0:ℝ)∈landingAngles d hd M.a (M.G x):=by
    rw[M.agreement (M.fillU hxK)]
    simpa only[landingAngles,mem_setOf,show phaseAngle 0=(1:ℂ) by simp[phaseAngle]] using M.mark_landing
  have hNland:(0:ℝ)∈landingAngles d hd N.a (N.G x'):=by
    rw[N.agreement (N.fillU hxK')]
    simpa only[landingAngles,mem_setOf,show phaseAngle 0=(1:ℂ) by simp[phaseAngle]] using N.mark_landing
  have hConn:IsPreconnected (K\{x}):=by
    apply M.G.isEmbedding.isInducing.isPreconnected_image.mp
    rw[image_diff M.G.injective,image_singleton,hMG]
    exact (actual_angle_zero_noncut hd M.aM hMland).isPreconnected
  have hConn':IsPreconnected (K'\{x'}):=by
    apply N.G.isEmbedding.isInducing.isPreconnected_image.mp
    rw[image_diff N.G.injective,image_singleton,hNG]
    exact (actual_angle_zero_noncut hd N.aM hNland).isPreconnected
  have hFull':IsPreconnected K':=(actual_littleFill_connected hd hp S.L S.component S.bounded S.full S.skip S.zero).isPreconnected
  have hKa:K⊆filledJuliaSet d c:=fun z hz=>littleCycle_subset_filled hp R.L (mem_littleCycle.2 ⟨0,hp,z,hz,rfl⟩)
  have hKb:K'⊆filledJuliaSet d b:=fun z hz=>littleCycle_subset_filled hp S.L (mem_littleCycle.2 ⟨0,hp,z,hz,rfl⟩)
  let ζ:=exp (2*(Real.pi:ℂ)*I/(d:ℂ))
  have hζP:IsPrimitiveRoot ζ d:=Complex.isPrimitiveRoot_exp d (by omega)
  have hζNe:ζ≠1:=by
    intro he
    have hh:=hζP.dvd_of_pow_eq_one 1 (by rw[he,one_pow])
    have : d ≤ 1 := Nat.le_of_dvd one_pos hh
    omega
  let u:=phaseAngle θ*ζ
  have huP:u^d=phaseAngle A:=by dsimp[u];rw[mul_pow,hθd,hζP.pow_eq_one,mul_one]
  have huNe:u≠(phaseAngle A)^(d^(p-1)):=by
    rw[←hθEq]
    intro he
    have hh:phaseAngle θ*ζ=phaseAngle θ*1:=by rw[mul_one];exact he
    exact hζNe (mul_left_cancel₀ (norm_ne_zero_iff.1 (by rw[norm_phaseAngle];exact one_ne_zero)) hh)
  have hu:‖u‖=1:=by
    have hh:=congrArg norm huP
    rw[norm_pow,norm_phaseAngle] at hh
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega:d≠0)).1 hh
  obtain ⟨z,hz,hLz⟩:=actual_central_characteristic_secondary_mark hd hp hc hAB hB1 hAY hBY hAP hY.periodic hyμ R hFill huP huNe
  obtain ⟨w,hw,hLw⟩:=actual_central_characteristic_secondary_mark hd hp hb hAB hB1 hAV hBV hAP hV.periodic hvμ S hFill' huP huNe
  obtain ⟨α,β,hGap,hB1',hSect⟩:=actual_connected_piece_inside_adjacent_gap hd hp hc hx
    hxμ hθ hθ' hθNe.symm hPer hConn ⟨z,hz⟩ (sdiff_subset.trans hKa) (fun hx=>hx.2 rfl)
  let I:MarkedPhaseInput d hd c b x x' p:=
    {K:=K,K':=K',H:=H₀,βH:=β₀,hK:=littleFill_isCompact R.L,hKa:=hKa,hKb:=hKb,
     hx:=hxK,hy:=hxK',hConn:=hConn,hConn':=hConn',hFull':=hFull',hInv:=fun _ hz=>littleFill_return_invariant R.L hz,
     hQC:=hQC,hHy:=hXY,hHK:=hImg,hConj:=hConj,A:=α,B:=β,hGap:=hGap,hB1:=hB1',hSector:=hSect,
     z:=z,w:=w,hZ:=hz,hW:=hw,u:=u,hu:=hu,hMarkA:=hLz,hMarkB:=hLw}
  obtain ⟨J,γ,hJ,hXY',hR,hC,hMatch⟩:=actual_marked_phase_band_family hp hc hb F (fun _:Fin 1=>I)
    (fun i j _=>Fin.ext (by have hi:=i.isLt;have hj:=j.isLt;omega))
  obtain ⟨k,hk₀,hk₁⟩:=normalize_angle_interval θ θ
  have hL:θ+(k:ℝ)∈landingAngles d hd c x:=landingAngles_add_int hθ k
  obtain ⟨j,hj,hjEq⟩:=F.hACover _ ⟨hL,hk₀,hk₁⟩
  have hEq:phaseAngle (F.Da.R j).angle=phaseAngle θ:=by rw[hjEq,phaseAngle_add_int]
  have hEq':phaseAngle (F.Db.R j).angle=phaseAngle θ:=(congrArg phaseAngle (F.hLabels j hj.le)).symm.trans hEq
  exact ⟨J,γ,hJ,hXY',by simpa only[hEq,hEq'] using hR j hj.le,by simpa only[hEq] using hC j hj.le,hMatch 0⟩

end GeneralMultibrot.ActualPrimitiveRawMarkedContactSew
