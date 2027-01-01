/- Actual external marking of the primitive DH little return:
lift the original characteristic ray into the central phase, use the
actual local hybrid conjugacy, construct an exterior homotopy to the
fixed model ray, and normalize that fixed ray to phase 1 by a literal
(d−1)-st root of unity. The physical source and original ray are unchanged. -/
module
public import GeneralMultibrot.ActualPrimitiveInvariantMarkedHomotopy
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
namespace GeneralMultibrot.ActualPrimitiveNormalizedGlobalExternalMark
set_option maxHeartbeats 3500000

theorem actual_marked_return_normalized_global_model_access {d n:ℕ}(hd:2≤d)(hn:0<n)
    {c q:ℂ}(hc:c∈multibrotSet d)(L:LittleReturn d c n)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n])⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V)(hVb:Bornology.IsBounded L.V)(hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀i:ℕ,0 < i → i<n→(criticalIter d c)^[i] z≠0)
    (h0:(0:ℂ)∈littleFill L)(hq:q∈criticalIter d c ''littleFill L)
    {A:ℝ}(hA:A∈landingAngles d hd c q)(hAP:(phaseAngle A)^(d^n)=phaseAngle A):
    let R:=rayPt (fun p=>globalChi d hd p.1 p.2) c ((phaseAngle A)^(d^(n-1)))
    let b:=(criticalIter d c)^[n-1] q
    ∃(a:ℂ)(J:ℂ→ℂ)(V0:Set ℂ),a∈multibrotSet d∧J 0=0∧
      ContinuousOn J L.V∧InjOn J L.V∧IsOpen V0∧littleFill L⊆V0∧V0⊆L.U∧
      (∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))∧
      J ''littleFill L=filledJuliaSet d a∧
      (∀ᵐ z∂volume,z∈littleFill L→DifferentiableAt ℂ J z)∧
      (∃G:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic G β∧
        ∃U:Set ℂ,IsOpen U∧littleFill L⊆U∧EqOn G J U)∧
      ∃(s:ℝ)(ρ:ℝ→ℝ)(H:ℝ→ℝ→ℂ),0<s∧
        Tendsto ρ (𝓝[>]0) (𝓝[>]0)∧
        Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a 1) (𝓝[>]0) (𝓝 (J b))∧
        ContinuousOn (fun p:ℝ×ℝ=>H p.1 p.2) (Ioo 0 s×ˢ Icc 0 1)∧
        (∀t∈Ioo 0 s,0<ρ t∧H t 0=J (R t)∧H t 1=rayPt (fun p=>globalChi d hd p.1 p.2) a 1 (ρ t))∧
        (∀t∈Ioo 0 s,∀v∈Icc (0:ℝ) 1,H t v∉filledJuliaSet d a)∧
        TendstoUniformlyOn H (fun _=>J b) (𝓝[>]0) (Icc 0 1):=by
  dsimp only
  obtain ⟨a,χ,ha,hχ0,J,V0,hJc,hJi,hVo,hKV,hVU,hConj,hχ,hAE,_,_,
    ψ,E,bE,α,uE,hψd,hψb,_,hE,hα,hForm,_,hEn⟩ :=
    actual_little_return_straightening_normalized hd hn L hU hVc hVb hVf hSkip h0
  let f:=criticalIter d c
  let b:=f^[n-1] q
  have hb: b∈littleFill L := by
    obtain ⟨w,hw,he⟩ := hq
    change f^[n-1] q ∈ littleFill L
    rw [←he,←Function.iterate_succ_apply,show (n-1).succ=n by omega]
    exact littleFill_return_invariant L hw
  have hKs:littleFill L⊆filledJuliaSet d c := by
    intro w hw
    exact littleCycle_subset_filled hn L (mem_littleCycle.2 ⟨0,hn,w,hw,rfl⟩)
  have hUV:L.U⊆L.V := subset_closure.trans L.closureIn
  have hbV:b∈L.V := hUV (hVU (hKV hb))
  let u := (phaseAngle A)^(d^(n-1))
  have hu:‖u‖=1 := by simp [u,norm_pow,norm_phaseAngle]
  have huFix:u^(d^n)=u := by
    dsimp [u]
    rw [←pow_mul,Nat.mul_comm (d^(n-1)) (d^n),pow_mul,hAP]
  let R:=rayPt (fun p=>globalChi d hd p.1 p.2) c u
  have hR:Tendsto R (𝓝[>] 0) (𝓝 b) := image_ray_lands hd (globalChart d hd) hc (norm_phaseAngle A) (n-1) hA
  have hRC:ContinuousOn R (Ioi 0) := continuousOn_ray hd (globalChart d hd) hc hu
  have hEv:∀ᶠ t in 𝓝[>] (0:ℝ),R t∈V0 := hR.eventually (hVo.mem_nhds (hKV hb))
  obtain ⟨δ,hδ,hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hEv
  let D:ℝ := (d:ℝ)^n
  have hD:1<D := by
    dsimp [D]
    exact one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hn.ne'
  have hDp:0<D := zero_lt_one.trans hD
  let γ := J ∘ R
  have hγ:ContinuousOn γ (Ioo 0 δ) := hJc.comp (hRC.mono Ioo_subset_Ioi_self)
    (fun t ht=>hUV (hVU (hδ' ht)))
  have hOut:∀t∈Ioo 0 δ,γ t∉filledJuliaSet d a := by
    intro t ht hK
    obtain ⟨z,hz⟩ := χ.surjective ⟨γ t,hK⟩
    have he : J z=J (R t) := (hχ z).symm.trans (congrArg Subtype.val hz)
    have hRT : R t∈V0:=hδ' ht
    have heq := hJi (hUV (littleFill_subset_U L z.2)) (hUV (hVU hRT)) he
    have hRin : R t∈filledJuliaSet d c := heq ▸ hKs z.2
    exact ray_not_mem_filledJulia hd (globalChart d hd) hc hu ht.1 hRin
  have hMap:∀t∈Ioo 0 (δ/D),criticalIter d a (γ t)=γ (D*t) := by
    intro t ht
    have hdt:D*t<δ := by rw [mul_comm]; exact (lt_div_iff₀ hDp).mp ht.2
    have htt:t<δ := lt_trans (by nlinarith [mul_pos ht.1 (sub_pos.mpr hD)]) hdt
    have hRt:R t∈V0:=hδ' ⟨ht.1,htt⟩
    have he : f^[n] (R t)=R (D*t) := by
      have hh:=map_iterate_ray hd (globalChart d hd) hc hu ht.1 n
      rw [huFix] at hh
      exact hh
    change criticalIter d a (J (R t))=J (R (D*t))
    rw [←he,hConj _ hRt]
  have hRV:Tendsto R (𝓝[>] 0) (𝓝[L.V] b) := tendsto_nhdsWithin_iff.2
    ⟨hR,hEv.mono fun _ ht=>hUV (hVU ht)⟩
  have hJlim:Tendsto J (𝓝[L.V] b) (𝓝 (J b)) := hJc b hbV
  have hLim:Tendsto γ (𝓝[>] 0) (𝓝 (J b)) := hJlim.comp hRV
  obtain ⟨v,s,ρ,H,hv,hvP,hs,hsδ,hρ,hLand,hHc,hHE,hHO,hHU⟩:=
    actual_invariant_access_marked_homotopy hd ha hδ hD hγ hOut hMap hLim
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
  have hJ0:J 0=0:=(hχ ⟨0,h0⟩).symm.trans hχ0
  have hJ'0:J' 0=0:=by simp[J',hJ0]
  have hJ'i:InjOn J' L.V:=fun x hx y hy he=>hJi hx hy (mul_left_cancel₀ hω0 he)
  have hJ'c:ContinuousOn J' L.V:=hJc.const_mul _
  have hConj':∀z∈V0,J' ((criticalIter d c)^[n] z)=criticalIter d a' (J' z):=by
    intro z hz
    dsimp[J',a']
    rw[hConj z hz,actual_rotated_models_conjugate hd hωP]
  have hImage':J' ''littleFill L=filledJuliaSet d a':=by
    ext z;constructor
    · rintro ⟨w,hw,rfl⟩
      exact (actual_filled_rotation_iff hd hωP a (J w)).2 (by
        rw[←hχ ⟨w,hw⟩];exact (χ ⟨w,hw⟩).2)
    · intro hz
      let z':=z/ω
      have he:ω*z'=z:=by dsimp[z'];rw[mul_comm,div_mul_cancel₀ _ hω0]
      have hz':z'∈filledJuliaSet d a:=(actual_filled_rotation_iff hd hωP a z').1 (he.symm ▸ hz)
      obtain ⟨w,hw⟩:=χ.surjective ⟨z',hz'⟩
      have hw':J w=z':=(hχ w).symm.trans (congrArg Subtype.val hw)
      exact ⟨w,w.2,by change ω*J w=z;rw[hw',he]⟩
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
  obtain ⟨G,bG,hG,hGs,U,hUo,hKU,hUV',hGU⟩:=
    actual_globalize_normalized_chart (littleFill_isCompact L) ⟨0,h0⟩
      ((littleFill_subset_U L).trans (subset_closure.trans L.closureIn))
      L.Vopen hVb hψd hψb hE hα hForm hEn
  obtain ⟨bω,hωc⟩:=qc_affine hω0 0
  obtain ⟨β,hComp⟩:=qc_comp hωc hG
  let G':ℂ→ℂ:=fun z=>ω*G z
  have hG':IsQCAnalytic G' β:=by simpa only [add_zero] using! hComp
  let E':ℂ≃ₜℂ:=hG'.1.1.homeomorph G'
  have hG'E:EqOn E' J' U:=by
    intro z hz
    change ω*G z=ω*J z
    rw[hGU hz]
  exact ⟨a',J',V0,ha',hJ'0,hJ'c,hJ'i,hVo,hKV,hVU,hConj',hImage',hAE',
    ⟨E',β,hG',U,hUo,hKU,hG'E⟩,
    s,ρ,H',hs,hρ,hLand',hH'c,hE',hHO',hHU'⟩

end GeneralMultibrot.ActualPrimitiveNormalizedGlobalExternalMark
