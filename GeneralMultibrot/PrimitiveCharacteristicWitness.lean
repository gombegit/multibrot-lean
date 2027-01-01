/- Actual primitive-center characteristic ray witness in every degree:
the selected dynamic divider continues through a physical multiplier
radial path, then its two characteristic parameter rays land together
at the actual boundary of that same hyperbolic component. -/
module
public import GeneralMultibrot.PrimitiveCenterDirectionWitness
public import GeneralMultibrot.RadialPathConstruction
public import GeneralMultibrot.MultiplierDiskBasinFamily
public import GeneralMultibrot.CenterRadialBranchEnumeration
public import GeneralMultibrot.ActualPrimitiveRadialAttachment
public import GeneralMultibrot.HyperbolicBoundaryJordan

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.ActualBasinBlaschke
open GeneralMultibrot.CriticalValueBlaschkeMotion GeneralMultibrot.MultiplierDiskBasinFamily
open GeneralMultibrot.CenterRadialBranchEnumeration GeneralMultibrot.RadialPathConstruction
open GeneralMultibrot.PrimitiveCenterDirectionWitness GeneralMultibrot.ActualPrimitiveRadialAttachment
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.AttractingBasinImmediate
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualPeriodicParameterLanding GeneralMultibrot.ActualRepellingColandingLocus
namespace GeneralMultibrot.PrimitiveCharacteristicWitness
set_option maxHeartbeats 2000000

/-- Every actual primitive center of period p>1 has a genuine boundary
parameter of multiplier-one p-return at which two distinct actual
periodic parameter rays land. The parameter lies on the closure of
the same physical hyperbolic component. -/
theorem actual_primitive_center_characteristic_witness {d p:ℕ} (hd:2≤d)
    (E:ExteriorData d) (hE:∀ c,E.chart c=parameterPhi d hd c)
    {c:ℂ} (hc:IsCenter d c p) (hp:2≤p)
    (hDisj:∀ i<p,∀ j<p,i≠j→Disjoint
      (closure (fatouComponent d c ((criticalIter d c)^[i] 0)))
      (closure (fatouComponent d c ((criticalIter d c)^[j] 0)))) :
    ∃ r∈closure (connectedComponentIn (hyperbolicLocus d) c),
      r∈parabolicReturnParameters d p ∧
      ∃ α β:ℝ,α<β ∧ β<α+1 ∧ phaseAngle α≠phaseAngle β ∧
        (phaseAngle α)^(d^p)=phaseAngle α ∧ (phaseAngle β)^(d^p)=phaseAngle β ∧
        Tendsto (ParameterRaysCore.rayPt E (phaseAngle α)) (𝓝[>] 0) (𝓝 r) ∧
        Tendsto (ParameterRaysCore.rayPt E (phaseAngle β)) (𝓝[>] 0) (𝓝 r) := by
  classical
  have hcM : ‖cycleMultiplier d c 0 p‖<1 := by rw [hc.multiplier_zero hd,norm_zero];norm_num
  have hcAtt : c∈attractingPeriodLocus d p := ⟨0,hc,hcM⟩
  have hcH : c∈hyperbolicLocus d := ⟨p,0,hc.periodic,hcM⟩
  obtain ⟨C⟩ := hyperbolicComponent_biholomorphic_multiplier_chart hd hcAtt
  have hCenterEq : C.center=c := by
    have hZ : attractingMultiplier d p c=0 := (attractingMultiplier_eq_of_exact_attracting hd hc hcM).trans (hc.multiplier_zero hd)
    exact (C.center_unique hd (mem_connectedComponentIn hcH) hZ).symm
  obtain ⟨F⟩ := exists_parameter_family hd hcAtt
  obtain ⟨P,hP,hPEq,hPInj,hPImg,hPFr,hPrel⟩ := C.continuous_injective_closedDisk_extension hd hcAtt
  let s₀ := parameter C (⟨0,mem_ball_self one_pos⟩:D)
  have hs₀ : (s₀:ℂ)=c := C.ψ_zero.trans hCenterEq
  have hc₀ : IsCenter d (s₀:ℂ) p := by rw [hs₀];exact hc
  have hDisj₀ : ∀ i<p,∀ j<p,i≠j→Disjoint
      (closure (fatouComponent d (s₀:ℂ) ((criticalIter d (s₀:ℂ))^[i] 0)))
      (closure (fatouComponent d (s₀:ℂ) ((criticalIter d (s₀:ℂ))^[j] 0))) := by
    rw [hs₀];exact hDisj
  obtain ⟨hqU0,hqV0,q,η₀,hqP,hqRep,hη₀,hηχ,hqLand,α,β,hAB,hB1,hA,hB,hne,hAP,hBP,hAM⟩ :=
    actual_primitive_center_direction_witness hd hc₀ hp hDisj₀
      (F.a_spec s₀).1 (F.a_spec s₀).2.1.periodic.2 (F.G s₀)
      (F.data s₀).2.2.1 (F.data s₀).2.2.2.1 (F.data s₀).2.2.2.2.2.1 (F.data s₀).2.2.2.2.2.2
  let a := pullScalar C F.a
  let u := pullScalar C F.u
  let v := pullScalar C F.v
  let χ := pullScalar C F.χ
  have huC : ContinuousOn u D := pullScalar_continuousOn C (F.u_continuous hd)
  have hχC : ContinuousAt χ 0 := (pullScalar_continuousOn C (F.χ_continuous hd)).continuousAt (ball_mem_nhds _ one_pos)
  have hu0 : u 0=0 := by simpa [u,s₀] using hqU0
  have hv0 : v 0=0 := by simpa [v,s₀] using hqV0
  have hχUnit (ζ:ℂ) (hζ:ζ∈D) : ‖χ ζ‖=1 := by
    simpa [χ,hζ] using (F.data (parameter C ⟨ζ,hζ⟩)).2.2.1
  have hvNorm (ζ:ℂ) (hζ:ζ∈D) : ‖v ζ‖=‖u ζ‖^d := by
    have h := congrArg norm (F.data (parameter C ⟨ζ,hζ⟩)).2.2.2.2.2.1
    simpa [u,v,hζ,norm_mul,norm_pow,(F.data (parameter C ⟨ζ,hζ⟩)).2.2.1] using h
  have hMult (ζ:ℂ) (hζ:ζ∈D) (hζ0:ζ≠0) :
      ((1-‖v ζ‖^2:ℝ):ℂ)*ζ^(d-1)=χ ζ*(d:ℂ)*(-u ζ)^(d-1)*((1-‖u ζ‖^2:ℝ):ℂ) := by
    push_cast
    simpa [u,v,χ,hζ] using multiplier_identity hd C F ⟨ζ,hζ⟩
  obtain ⟨k,hk,hkP,hkLim⟩ := center_ratio_has_limit hd (show (0:ℝ)<1 by norm_num) huC hχC hu0 hχUnit hvNorm hMult
  have hηχ' : χ 0*(-η₀)^d= -η₀ := by simpa [χ,s₀] using hηχ
  obtain ⟨ξ,hξ,hξP,hDirection⟩ := all_center_fixed_directions_from_ratio hd (hχUnit 0 (mem_ball_self one_pos))
    hk hkP hkLim η₀ hη₀ hηχ'
  let I := Ico (0:ℝ) 1
  let δ := fun t:ℝ=>(t:ℂ)*ξ
  have hδC : Continuous δ := by dsimp [δ];fun_prop
  have hδZero : δ 0=0 := by simp [δ]
  have hδOne : δ 1=ξ := by simp [δ]
  have hδD (t:ℝ) (ht:t∈I) : δ t∈D := by
    rw [mem_ball_zero_iff]
    change ‖(t:ℂ)*ξ‖<1
    rw [norm_mul,hξ,mul_one,norm_real,Real.norm_of_nonneg ht.1]
    exact ht.2
  have hδClosed (t:ℝ) (ht:t∈I) : δ t∈closedBall (0:ℂ) 1 := ball_subset_closedBall (hδD t ht)
  let τ : ℝ→D := fun t=>if ht:δ t∈D then ⟨δ t,ht⟩ else ⟨0,mem_ball_self one_pos⟩
  have hτ (t:ℝ) (ht:t∈I) : τ t=⟨δ t,hδD t ht⟩ := by unfold τ;rw [dif_pos (hδD t ht)]
  have hτC (t:ℝ) (ht:t∈I) : Tendsto τ (𝓝[I] t) (𝓝 (τ t)) := by
    rw [tendsto_subtype_rng]
    have h : Tendsto δ (𝓝[I] t) (𝓝 (δ t)) := (hδC.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    rw [hτ t ht]
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hτ t ht]
  let cpath := C.ψ∘δ
  let apath := a∘δ
  let upath := u∘δ
  let vpath := v∘δ
  let χpath := χ∘δ
  let ψpath := fun t:ℝ=>(F.G (parameter C (τ t))).ψ
  have hcPath : ContinuousOn cpath I := C.ψ_analytic.continuousOn.comp hδC.continuousOn hδD
  have huPath : ContinuousOn upath I := huC.comp hδC.continuousOn hδD
  have hψPath (t:ℝ) (ht:t∈I) : TendstoLocallyUniformlyOn ψpath (ψpath t) (𝓝[I] t) D := by
    have h := (chart_motion hd C F (τ t)).1
    rw [Metric.tendstoLocallyUniformlyOn_iff] at h ⊢
    intro ε hε z hz
    obtain ⟨V,hV,hB⟩ := h ε hε z hz
    exact ⟨V,hV,(hτC t ht).eventually hB⟩
  have hparam (t:ℝ) (ht:t∈I) : (parameter C (τ t):ℂ)=cpath t := by rw [hτ t ht];rfl
  have hScalar (f:H d c→ℂ) (t:ℝ) (ht:t∈I) :
      pullScalar C f (δ t)=f (parameter C (τ t)) := by rw [hτ t ht,pullScalar_of_mem C f (hδD t ht)]
  have hμPath (t:ℝ) (ht:t∈I) :
      cycleMultiplier d (cpath t) (apath t) p=((t^(d-1):ℝ):ℂ) := by
    rw [←hparam t ht,show apath t=F.a (parameter C (τ t)) from hScalar F.a t ht,
      actual_multiplier hd C F (τ t),hτ t ht]
    change ((t:ℂ)*ξ)^(d-1)=((t^(d-1):ℝ):ℂ)
    rw [mul_pow,hξP,mul_one]
    push_cast
    rfl
  have hData (t:ℝ) (ht:t∈I) :
      ∃ G:BasinDisc (fatouComponent d (cpath t) (cpath t)) (apath t),
        ψpath t=G.ψ ∧ cpath t∈interior (filledJuliaSet d (cpath t)) ∧
        apath t∈fatouComponent d (cpath t) (cpath t) ∧
        (criticalIter d (cpath t))^[p] (apath t)=apath t ∧
        (criticalIter d (cpath t))^[p] '' fatouComponent d (cpath t) (cpath t)=fatouComponent d (cpath t) (cpath t) ∧
        (∀ j:ℕ,0<j→j<p→(criticalIter d (cpath t))^[j] '' fatouComponent d (cpath t) (cpath t)≠fatouComponent d (cpath t) (cpath t)) ∧
        ‖upath t‖<1 ∧ ‖vpath t‖<1 ∧ ‖χpath t‖=1 ∧
        (criticalIter d (cpath t))^[p-1] (G.ψ (upath t))=0 ∧
        -vpath t=χpath t*(-upath t)^d ∧
        ∀ w∈ball (0:ℂ) 1,G.φ ((criticalIter d (cpath t))^[p] (G.ψ w))=
          m (-(vpath t)) (χpath t*(m (upath t) w)^d) := by
    let s := parameter C (τ t)
    have haEq : apath t=F.a s := hScalar F.a t ht
    have huEq : upath t=F.u s := hScalar F.u t ht
    have hvEq : vpath t=F.v s := hScalar F.v t ht
    have hχEq : χpath t=F.χ s := hScalar F.χ t ht
    have hcEq : cpath t=(s:ℂ) := (hparam t ht).symm
    rw [hcEq,haEq,huEq,hvEq,hχEq]
    obtain ⟨_,_,_,_,hcI,hPer,hMin⟩ := actual_attracting_criticalValue_period hd (F.a_spec s).2.1 (F.a_spec s).2.2
    obtain ⟨hu,hv,hχ,hvφ,huCrit,hV,hEq⟩ := F.data s
    exact ⟨F.G s,rfl,hcI,(F.a_spec s).1,(F.a_spec s).2.1.periodic.2,hPer,hMin,hu,hv,hχ,huCrit,hV,hEq⟩
  have h0 : (0:ℝ)∈I := ⟨le_rfl,zero_lt_one⟩
  have hsPath0 : parameter C (τ 0)=s₀ := by rw [hτ 0 h0];apply congrArg (parameter C);apply Subtype.ext;exact hδZero
  have hcPath0 : cpath 0=(s₀:ℂ) := by rw [←hparam 0 h0,hsPath0]
  have hup0 : upath 0=0 := by change u (δ 0)=0;rw [hδZero,hu0]
  have hvp0 : vpath 0=0 := by change v (δ 0)=0;rw [hδZero,hv0]
  have hχp0 : χpath 0*(-η₀)^d= -η₀ := by change χ (δ 0)*(-η₀)^d= -η₀;rw [hδZero];exact hηχ'
  have hψp0 : ψpath 0=(F.G s₀).ψ := by dsimp [ψpath];rw [hsPath0]
  have hqPathFix : (criticalIter d (cpath 0))^[p] q=q := by rw [hcPath0];exact hqP.periodic.2
  have hqPathRep : 1<‖cycleMultiplier d (cpath 0) q p‖ := by rw [hcPath0];exact hqRep
  have hqPathLand : Tendsto (fun x:ℝ=>ψpath 0 (η₀*(x:ℂ))) (𝓝[>] (-1)) (𝓝 q) := by rw [hψp0];exact hqLand
  obtain ⟨z,hz0,hzC,hzP,hzLim⟩ := construct_center_mark_radial_path hd (by omega:0<p)
    hcPath huPath hψPath hup0 hvp0 hμPath hData hη₀ hχp0 hDirection hqPathFix hqPathRep hqPathLand
  let r := P ξ
  have hξClosed : ξ∈closedBall (0:ℂ) 1 := mem_closedBall_zero_iff.mpr hξ.le
  have hrClosure : r∈closure (connectedComponentIn (hyperbolicLocus d) c) := by
    rw [←hPImg];exact ⟨ξ,hξClosed,rfl⟩
  have hEnd : Tendsto cpath (𝓝[<] (1:ℝ)) (𝓝 r) := by
    have hδlim : Tendsto δ (𝓝[<] (1:ℝ)) (𝓝 ξ) := by
      simpa only [hδOne] using (hδC.continuousAt (x:=(1:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hNear : ∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),t∈I := by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht ht'
      exact ⟨ht'.le,ht⟩
    have hδlim' : Tendsto δ (𝓝[<] (1:ℝ)) (𝓝[closedBall 0 1] ξ) :=
      tendsto_nhdsWithin_iff.2 ⟨hδlim,hNear.mono hδClosed⟩
    have h := (show Tendsto P (𝓝[closedBall 0 1] ξ) (𝓝 r) from hP ξ hξClosed).comp hδlim'
    apply h.congr'
    filter_upwards [hNear] with t ht
    exact hPEq (hδD t ht)
  have hcNe (t:ℝ) (ht:t∈I) : cpath t≠r := by
    intro he
    have hδEq : P (δ t)=P ξ := (hPEq (hδD t ht)).trans he
    have h := hPInj (hδClosed t ht) hξClosed hδEq
    have hn : ξ≠0 := norm_pos_iff.mp (hξ.symm ▸ one_pos)
    have htc : (t:ℂ)=1 := mul_right_cancel₀ hn (by simpa [δ] using h)
    have ht1 : t=1 := by exact_mod_cast htc
    exact ht.2.ne ht1
  have hAttr (t:ℝ) (ht:t∈I) : HasAttractingCycle d (cpath t) := by
    let s := parameter C (τ t)
    have hS := F.a_spec s
    rw [←hparam t ht]
    exact ⟨p,F.a s,hS.2.1.periodic,hS.2.2⟩
  have hqPathExact : ExactPeriodicPoint d (cpath 0) (z 0) p := by rw [hcPath0,hz0];exact hqP
  have hqPathRep' : 1<‖cycleMultiplier d (cpath 0) (z 0) p‖ := by rw [hcPath0,hz0];exact hqRep
  have hαL : α∈landingAngles d hd (cpath 0) (z 0) := by rw [hcPath0,hz0];exact hA
  have hβL : β∈landingAngles d hd (cpath 0) (z 0) := by rw [hcPath0,hz0];exact hB
  obtain ⟨hrP,A,B,hA1,hB1,hABne,hAp,hBp,hAm,hAL,hBL⟩ :=
    neutral_divider_radial_limit_has_characteristic_pair hd E hE hcPath hzC hAttr
      (fun t ht=>(hzP t ht).1) hqPathExact hqPathRep' hαL hβL hne hAP
      (fun n hn h=>Nat.le_of_dvd hn (hAM n hn h)) hEnd hcNe hzLim
  exact ⟨r,hrClosure,hrP,A,B,hA1,hB1,hABne,hAp,hBp,hAL,hBL⟩

end GeneralMultibrot.PrimitiveCharacteristicWitness
