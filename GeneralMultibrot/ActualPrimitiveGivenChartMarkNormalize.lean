/- Actual external marking of the primitive DH little return:
lift the original characteristic ray into the central phase, use the
actual local hybrid conjugacy, construct an exterior homotopy to the
fixed model ray, and normalize that fixed ray to phase 1 by a literal
(d−1)-st root of unity. The physical source and original ray are unchanged. -/
module
public import GeneralMultibrot.ActualPrimitiveInvariantMarkedLogHomotopy
public import GeneralMultibrot.ActualPrimitiveDHNormalizedModelUnique
public import GeneralMultibrot.ActualHybridMarkedAccess
public import GeneralMultibrot.ActualAKLSGlobalHybridChart
public import GeneralMultibrot.ActualAKLSModelRotation
public import GeneralMultibrot.ActualPrimitiveUnmarkedRotationObstruction
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.ActualLittleReturnStraightening GeneralMultibrot.ActualInvariantExteriorAccess
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualBetaNoncut GeneralMultibrot.ActualCharacteristicExactFill
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualBackwardSectorChain
open GeneralMultibrot.ActualPrimitiveInvariantMarkedHomotopy GeneralMultibrot.ActualAKLSModelRotation
open GeneralMultibrot.ActualPrimitiveUnmarkedRotationObstruction
open GeneralMultibrot.ActualAKLSGlobalHybridChart GeneralMultibrot.ActualAKLSNormalizedStraightening
open GeneralMultibrot.RigidityLocalQC NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveInvariantMarkedLogHomotopy GeneralMultibrot.ActualPrimitiveDHNormalizedModelUnique
open GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.DynamicalBoettcherGlobal (dynamicalDomain)
namespace GeneralMultibrot.ActualPrimitiveGivenChartMarkNormalize
set_option maxHeartbeats 4000000

/-- Normalize ANY supplied actual global hybrid model, not only the
chart chosen in the existence theorem. The entire supplied positive
ray interval is retained for the finite phase stability theorem. -/
theorem actual_given_chart_mark_normalization {d p:ℕ}(hd:2≤d)(hp:0<p)
    {c y a:ℂ}(hc:c∈multibrotSet d)(ha:a∈multibrotSet d)
    (D₀:MarkedReturnData d p c)(hy:y∈criticalIter d c ''littleFill D₀.L)
    {A:ℝ}(hA:A∈landingAngles d hd c y)(hAP:(phaseAngle A)^(d^p)=phaseAngle A)
    {J:ℂ≃ₜℂ}{β:BeltramiCoeff}(hG:IsQCAnalytic J β)(hJ0:J 0=0)
    {V0:Set ℂ}(hVo:IsOpen V0)(hKV:littleFill D₀.L⊆V0)(hVU:V0⊆D₀.L.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))
    (hImage:J ''littleFill D₀.L=filledJuliaSet d a)
    (hAE:∀ᵐ z∂volume,z∈littleFill D₀.L→DifferentiableAt ℂ J z)
    {r:ℝ}(hr:0<r)
    (hRay:∀t∈Ioo 0 r,rayPt (fun p=>globalChi d hd p.1 p.2) c
      ((phaseAngle A)^(d^(p-1))) t∈V0):
    let F:=fun t:ℝ=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c ((phaseAngle A)^(d^(p-1))) t))
    ∃(v:ℂ)(W:ℝ→ℂ),‖v‖=1∧v^d=v∧
      ContinuousOn W (Ioo 0 r)∧Tendsto W (𝓝[>]0) (𝓝 0)∧
      (∀t∈Ioo 0 r,F t=Complex.exp (W t)*v)∧
      ContinuousOn F (Ioo 0 r)∧
      (∀t∈Ioo 0 r,1<‖F t‖)∧
      (∀t∈Ioo 0 (r/(d:ℝ)^p),F ((d:ℝ)^p*t)=(F t)^d)∧
      ∃M:GlobalMarkedModel (y:=y) hd D₀ A,M.a=v⁻¹*a:=by
  dsimp only
  let n:=p
  let L:=D₀.L
  let f:=criticalIter d c
  let b:=f^[n-1] y
  have hb:b∈littleFill L:=by
    obtain ⟨w,hw,he⟩:=hy
    change f^[n-1] y∈littleFill L
    rw[←he,←Function.iterate_succ_apply,show (n-1).succ=n by omega]
    exact littleFill_return_invariant L hw
  have hKs:littleFill L⊆filledJuliaSet d c:=fun w hw=>
    littleCycle_subset_filled hp L (mem_littleCycle.2 ⟨0,hp,w,hw,rfl⟩)
  let u:=(phaseAngle A)^(d^(n-1))
  have hu:‖u‖=1:=by simp[u,norm_pow,norm_phaseAngle]
  have huFix:u^(d^n)=u:=by
    dsimp[u];rw[←pow_mul,Nat.mul_comm (d^(n-1)) (d^n),pow_mul,hAP]
  let R:=rayPt (fun p=>globalChi d hd p.1 p.2) c u
  have hR:Tendsto R (𝓝[>]0) (𝓝 b):=image_ray_lands hd (globalChart d hd) hc (norm_phaseAngle A) (n-1) hA
  have hRC:ContinuousOn R (Ioi 0):=continuousOn_ray hd (globalChart d hd) hc hu
  let D:ℝ:=(d:ℝ)^n
  have hD:1<D:=one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hp.ne'
  have hDp:0<D:=zero_lt_one.trans hD
  let γ:=J∘R
  have hγ:ContinuousOn γ (Ioo 0 r):=J.continuous.comp_continuousOn (hRC.mono Ioo_subset_Ioi_self)
  have hOut:∀t∈Ioo 0 r,γ t∉filledJuliaSet d a:=by
    intro t ht hK
    obtain ⟨z,hz,he⟩:=hImage.symm ▸ hK
    have hEz:z=R t:=J.injective he
    exact ray_not_mem_filledJulia hd (globalChart d hd) hc hu ht.1 (show R t ∈ filledJuliaSet d c from hEz ▸ hKs hz)
  have hMap:∀t∈Ioo 0 (r/D),criticalIter d a (γ t)=γ (D*t):=by
    intro t ht
    have hdt:D*t<r:=by rw[mul_comm];exact (lt_div_iff₀ hDp).mp ht.2
    have htt:t<r:=lt_trans (by nlinarith[mul_pos ht.1 (sub_pos.mpr hD)]) hdt
    have hRt:R t∈V0:=hRay t ⟨ht.1,htt⟩
    have he:f^[n] (R t)=R (D*t):=by
      have hh:=map_iterate_ray hd (globalChart d hd) hc hu ht.1 n
      rw[huFix] at hh;exact hh
    change criticalIter d a (J (R t))=J (R (D*t))
    rw[←he,hConj _ hRt]
  have hLim:Tendsto γ (𝓝[>]0) (𝓝 (J b)):=J.continuous.continuousAt.tendsto.comp hR
  obtain ⟨v,W,s,ρ,H,hv,hvP,hs,hsr,hWc,hW,hWL,hρ,hLand,hHc,hHE,hHO,hHU⟩:=
    actual_invariant_access_marked_log_homotopy hd ha hr hD hγ hOut hMap hLim
  have hv0:v≠0:=norm_ne_zero_iff.mp (by rw[hv];norm_num)
  have hvP':v^(d-1)=1:=by
    apply mul_right_cancel₀ hv0
    rw[one_mul,←pow_succ,show (d-1)+1=d by omega]
    exact hvP
  let ω:=v⁻¹
  have hωP:ω^(d-1)=1:=by dsimp[ω];rw[inv_pow,hvP',inv_one]
  have hωN:‖ω‖=1:=Complex.norm_eq_one_of_pow_eq_one hωP (by omega)
  have hω0:ω≠0:=norm_ne_zero_iff.mp (by rw[hωN];norm_num)
  have hωv:ω*v=1:=inv_mul_cancel₀ hv0
  let a':=ω*a
  let J':ℂ→ℂ:=fun z=>ω*J z
  let H':ℝ→ℝ→ℂ:=fun t s=>ω*H t s
  have ha':a'∈multibrotSet d:=(mem_multibrotSet_rotation_iff hd hωP a).2 ha
  have hJ'0:J' 0=0:=by simp[J',hJ0]
  have hJ'i:InjOn J' L.V:=fun x hx y hy he=>J.injective (mul_left_cancel₀ hω0 he)
  have hJ'c:ContinuousOn J' L.V:=J.continuous.continuousOn.const_mul _
  have hConj':∀z∈V0,J' ((criticalIter d c)^[n] z)=criticalIter d a' (J' z):=by
    intro z hz
    dsimp[J',a']
    rw[hConj z hz,actual_rotated_models_conjugate hd hωP]
  have hImage':J' ''littleFill L=filledJuliaSet d a':=by
    ext z;constructor
    · rintro ⟨w,hw,rfl⟩
      exact (actual_filled_rotation_iff hd hωP a (J w)).2 (by
        rw[←hImage];exact mem_image_of_mem J hw)
    · intro hz
      let z':=z/ω
      have he:ω*z'=z:=by dsimp[z'];rw[mul_comm,div_mul_cancel₀ _ hω0]
      have hz':z'∈filledJuliaSet d a:=(actual_filled_rotation_iff hd hωP a z').1 (he.symm ▸ hz)
      obtain ⟨w,hw,hw'⟩:=hImage.symm ▸ hz'
      exact ⟨w,hw,by change ω*J w=z;rw[hw',he]⟩
  have hAE':∀ᵐ z∂volume,z∈littleFill L→DifferentiableAt ℂ J' z:=by
    filter_upwards[hAE] with z hz hzk
    exact (hz hzk).const_mul _
  have hLand':Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a' 1) (𝓝[>]0) (𝓝 (J' b)):=by
    apply (hLand.const_mul ω).congr'
    filter_upwards[self_mem_nhdsWithin] with t ht
    rw[←actual_model_ray_rotation hd hωP ha hv ht,hωv]
  have hH'c:ContinuousOn (fun p:ℝ×ℝ=>H' p.1 p.2) (Ioo 0 s×ˢ Icc 0 1):=hHc.const_mul _
  have hE':∀t∈Ioo 0 s,0<ρ t∧H' t 0=J' (R t)∧
      H' t 1=rayPt (fun p=>globalChi d hd p.1 p.2) a' 1 (ρ t):=by
    intro t ht
    obtain ⟨hρt,h0,h1⟩:=hHE t ht
    refine ⟨hρt,by change ω*H t 0=ω*γ t;rw[h0],?_⟩
    dsimp[H']
    rw[h1,←actual_model_ray_rotation hd hωP ha hv hρt,hωv]
  have hHO':∀t∈Ioo 0 s,∀l∈Icc (0:ℝ) 1,H' t l∉filledJuliaSet d a':=by
    intro t ht l hl hK
    exact hHO t ht l hl ((actual_filled_rotation_iff hd hωP a (H t l)).1 hK)
  have hHU':TendstoUniformlyOn H' (fun _=>J' b) (𝓝[>]0) (Icc 0 1):=by
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    filter_upwards[Metric.tendstoUniformlyOn_iff.1 hHU ε hε] with t ht
    intro l hl
    change dist (ω*J b) (ω*H t l)<ε
    rw[dist_eq_norm,←mul_sub,norm_mul,hωN,one_mul,←dist_eq_norm]
    exact ht l hl

  obtain ⟨bω,hωc⟩:=qc_affine hω0 0
  obtain ⟨β',hComp⟩:=qc_comp hωc hG
  have hG':IsQCAnalytic J' β':=by simpa only [add_zero] using! hComp
  let E':ℂ≃ₜℂ:=hG'.1.1.homeomorph J'
  let M:GlobalMarkedModel (y:=y) hd D₀ A:={
    toActualNormalizedMarkedModel:=⟨a',J',V0,ha',hJ'0,hJ'c,hJ'i,hVo,hKV,hVU,hConj',hImage',hAE',
      s,ρ,H',hs,hρ,hLand',hH'c,hE',hHO',hHU'⟩
    G:=E',β:=β',Gqc:=hG',U:=univ,Uopen:=isOpen_univ,fillU:=subset_univ _,agreement:=fun z _=>rfl }
  have hDom(t:ℝ)(ht:t∈Ioo 0 r):(a,γ t)∈dynamicalDomain d:=by
    change greenPotential d a 0<greenPotential d a (γ t)
    rw[greenPotential_zero_of_mem hd ha]
    exact greenPotential_pos_of_not_mem_filled hd (hOut t ht)
  let F:=fun t=>globalPhi d hd a (γ t)
  have hFc:ContinuousOn F (Ioo 0 r):=(globalChart d hd).phi_cont.comp (continuousOn_const.prodMk hγ) hDom
  have hNorm:∀t∈Ioo 0 r,1<‖F t‖:=by
    intro t ht
    change 1<‖globalPhi d hd a (γ t)‖
    rw[(globalChart d hd).phi_norm _ (hDom t ht),Real.one_lt_exp_iff]
    exact greenPotential_pos_of_not_mem_filled hd (hOut t ht)
  have hStep:∀t∈Ioo 0 (r/D),F (D*t)=(F t)^d:=by
    intro t ht
    have ht':t∈Ioo 0 r:=⟨ht.1,ht.2.trans (div_lt_self hr hD)⟩
    have he:=(globalChart d hd).conjugacy _ (hDom t ht')
    change globalPhi d hd a (criticalIter d a (γ t))=(F t)^d at he
    rwa[hMap t ht] at he
  exact ⟨v,W,hv,hvP,hWc,hWL,hW,hFc,hNorm,hStep,M,rfl⟩

end GeneralMultibrot.ActualPrimitiveGivenChartMarkNormalize
