/-
Private general-degree Multibrot AL6.3. The nonperiodic attachment
tip ζ*a is noncut in the OLD periodic material. This follows
directly from the real d-root rotation symmetry of the full
critical inverse petal, not a new straightening of the strict
preperiodic tip. The common old cusp a is a true fixed-return
noncut in that critical little Julia; rotation transports it,
and all remaining periodic petals still share a.
-/
module
public import GeneralMultibrot.ActualALRelativeFanCensus
public import GeneralMultibrot.ActualArbitraryChildPhaseNoncut

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPeriodicFanIncidence GeneralMultibrot.ActualALRelativeFanCensus
open GeneralMultibrot.ActualRelativeMarkedChildGeometry GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualArbitraryChildPhaseNoncut GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualPositivePhaseAttachment GeneralMultibrot.ActualCharacteristicSectorCore
noncomputable section
namespace GeneralMultibrot.ActualALRotatedFanTipNoncut
set_option maxHeartbeats 1900000

theorem actual_rotated_tip_noncuts {d q:ℕ}(hd:2≤d){c a:ℂ}
    {Q P:Fin q→Set ℂ}{i₀:Fin q}
    (ha:∀i,a∈Q i)(ha0:a≠0)(hA:IsPreconnected (Q i₀\{a}))
    (hQ:∀i,IsPreconnected (Q i))(hCrit:Q i₀=(criticalIter d c) ⁻¹' P i₀)
    (hInj:∀i≠i₀,InjOn (criticalIter d c) (Q i))
    {ζ:ℂ}(hζ:ζ^d=1)(h1:ζ≠1):
    IsPreconnected (bush Q\{ζ*a}):=by
  have hζ0:ζ≠0:=by intro he;rw [he,zero_pow (by omega:d≠0)] at hζ;exact zero_ne_one hζ
  let H:ℂ≃ₜℂ:=Homeomorph.mulLeft₀ ζ hζ0
  have hRot:H '' Q i₀=Q i₀:=by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      change ζ*w∈Q i₀
      rw [hCrit,mem_preimage,rotation_maps hζ]
      rw [hCrit] at hw
      exact hw
    · intro hz
      have hζi:ζ⁻¹^d=1:=by rw [inv_pow,hζ,inv_one]
      have hw:ζ⁻¹*z∈Q i₀:=by
        rw [hCrit,mem_preimage,rotation_maps hζi]
        rw [hCrit] at hz
        exact hz
      exact ⟨ζ⁻¹*z,hw,by change ζ*(ζ⁻¹*z)=z;rw [←mul_assoc,mul_inv_cancel₀ hζ0,one_mul]⟩
  have hPunct:H '' (Q i₀\{a})=Q i₀\{ζ*a}:=by
    ext z;constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨hRot ▸ mem_image_of_mem H hw.1,?_⟩
      intro he
      exact hw.2 (mem_singleton_iff.2 (H.injective (mem_singleton_iff.1 he)))
    · intro hz
      obtain ⟨w,hw,rfl⟩:z∈H '' Q i₀:=hRot.symm ▸ hz.1
      exact ⟨w,⟨hw,fun he=>hz.2 (by rw [mem_singleton_iff.1 he];rfl)⟩,rfl⟩
  have hBase:IsPreconnected (Q i₀\{ζ*a}):=hPunct ▸ hA.image H H.continuous.continuousOn
  have hTipNe:ζ*a≠a:=fun he=>h1 (mul_right_cancel₀ ha0 (he.trans (one_mul a).symm))
  have hNo(i:Fin q)(hi:i≠i₀):ζ*a∉Q i:=by
    intro hz
    exact hTipNe (hInj i hi hz (ha i) (rotation_maps hζ))
  let S:=fun i:Fin q=>Q i\{ζ*a}
  have hConn(i:Fin q):IsPreconnected (S i):=by
    by_cases hi:i=i₀
    · subst i;exact hBase
    · have hS:S i=Q i:=by
        ext z;constructor
        · exact fun hz=>hz.1
        · intro hz;exact ⟨hz,fun he=>hNo i hi (mem_singleton_iff.1 he ▸ hz)⟩
      rw [hS];exact hQ i
  have hEvery:∀i,a∈S i:=fun i=>⟨ha i,fun he=>hTipNe (mem_singleton_iff.1 he).symm⟩
  have hEq:bush Q\{ζ*a}=⋃i,S i:=by
    ext z;constructor
    · rintro ⟨hz,hn⟩
      obtain ⟨i,hi⟩:=mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨i,hi,hn⟩
    · intro hz
      obtain ⟨i,hi,hn⟩:=mem_iUnion.1 hz
      exact ⟨mem_iUnion.2 ⟨i,hi⟩,hn⟩
  rw [hEq]
  exact isPreconnected_iUnion ⟨a,mem_iInter.2 hEvery⟩ hConn

theorem actual_relative_rotated_fan_tip_noncuts {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p)
    (Lold:LittleReturn d c p)(L:LittleReturn d c (p*q))
    (O:ReturnGeom Lold)(R:ReturnGeom L)(hSub:littleFill L⊆littleFill Lold)
    (hyK:y∈criticalIter d c '' littleFill L)
    {A:ℝ}(ha:A∈landingAngles d hd c y)
    (hPer:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hMin:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p*q≤k)
    {ζ:ℂ}(hζ:ζ^d=1)(h1:ζ≠1):
    let f:=criticalIter d c
    let Q:=fun i:Fin q=>f^[i.val*p] '' littleFill L
    let a:=f^[p-1] y
    IsPreconnected (bush Q\{ζ*a}):=by
  let f:=criticalIter d c
  let Q:=fun i:Fin q=>f^[i.val*p] '' littleFill L
  let P:=fun i:Fin q=>f^[i.val*p+1] '' littleFill L
  let a:=f^[p-1] y
  let i₀:Fin q:=⟨0,by omega⟩
  have hp:0<p:=hy.1
  have hpq:0<p*q:=Nat.mul_pos hp (by omega)
  obtain ⟨ha0,hFa,hA,hY,hGeo,hMap,hReg,hCrit,_,_,_,_⟩:=
    actual_relative_critical_flower_inverse_fans hd hq hc hy Lold L O R hSub hyK ha hPer hMin
  have hQ0:Q i₀=littleFill L:=by simp[Q,i₀]
  have hMa:‖cycleMultiplier d c y p‖>1:=hc.2.1 _ _ hy.periodic
  have hMa0:cycleMultiplier d c y p≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hMa).ne')
  let A₀:ℝ:=(d:ℝ)^(p-1)*A
  have hA₀:A₀∈landingAngles d hd c a:=actual_shifted_angle_lands hd hc.1 ha
  have hP₀:=(actual_orbit_angle_exact_period hd hc.1 hy hMa0 hpq ha hPer hMin (p-1) hA₀).1
  have haK:a∈littleFill L:=hQ0 ▸ hA i₀
  have hNon:=actual_arbitrary_little_phase_noncut (i:=0) hd hpq (by omega) hc.1 L
    R.Ueq R.Vconn R.Vbounded R.Vfull R.skip R.zero (by simpa using haK) hA₀ hP₀
  have hBase:IsPreconnected (Q i₀\{a}):=by rw [hQ0];simpa using hNon.2.2.2
  exact actual_rotated_tip_noncuts (Q:=Q) (P:=P) (i₀:=i₀) hd hA ha0 hBase (fun i=>(hGeo i).2.1) hCrit
    (fun i hi=>(hReg i hi).1) hζ h1

end GeneralMultibrot.ActualALRotatedFanTipNoncut
