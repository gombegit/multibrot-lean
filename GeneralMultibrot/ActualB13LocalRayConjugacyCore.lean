/- Actual finite forward conjugacy along ONE true exterior ray.
Once its high portion is normalized, the whole marked ray is
forced by the continuous finite root quotient. This uses no
global dynamical conjugacy and no assumed boundary continuity. -/
module
public import GeneralMultibrot.ActualB13PhysicalCapFromRayPt
public import GeneralMultibrot.PolynomialCovering
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.PowerCovering
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000

theorem actual_local_true_ray_iterate_mark {d n:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {A:ℝ}{H:ℂ→ℂ}(hH:Continuous H)
    (hConj:∀t>0,(criticalIter d b)^[n] (H (directPhysicalStrip hd a (t,A)))=
      directPhysicalStrip hd b ((d:ℝ)^n*t,(d:ℝ)^n*A))
    {T:ℝ}(hT:0<T)(hSeed:H (directPhysicalStrip hd a (T,A))=directPhysicalStrip hd b (T,A)):
    ∀t>0,H (directPhysicalStrip hd a (t,A))=directPhysicalStrip hd b (t,A):=by
  let u:=phaseAngle A
  let C:=globalChart d hd
  let N:=d^n
  let X:ℝ→ℂ:=fun t=>directPhysicalStrip hd a (t,A)
  let Y:ℝ→ℂ:=fun t=>directPhysicalStrip hd b (t,A)
  let Z:ℝ→ℂ:=H∘X
  have hN:0<N:=by dsimp[N];positivity
  have hNR:0<(d:ℝ)^n:=by positivity
  have hZG(t:ℝ)(ht:0<t):greenPotential d b (Z t)=t:=by
    have h:=congrArg (greenPotential d b) (hConj t ht)
    rw[greenPotential_iterate d hd,directPhysicalStrip_green hd hb (q:=((d:ℝ)^n*t,(d:ℝ)^n*A)) (mul_pos hNR ht)] at h
    exact mul_left_cancel₀ hNR.ne' h
  have hDom(t:ℝ)(ht:0<t):(b,Z t)∈dynamicalDomain d:=by
    change greenPotential d b 0<greenPotential d b (Z t)
    rw[greenPotential_zero_of_mem hd hb,hZG t ht]
    exact ht
  have hPow(t:ℝ)(ht:0<t):(globalPhi d hd b (Z t))^N=((Real.exp t:ℂ)*u)^N:=by
    have hG:greenPotential d b 0<greenPotential d b (Z t):=hDom t ht
    have hC:=globalPhi_iterate d hd hG n
    change (globalPhi d hd b (Z t))^N=_
    rw[←hC]
    change globalPhi d hd b ((criticalIter d b)^[n] (H (directPhysicalStrip hd a (t,A))))=_
    rw[hConj t ht]
    rw[directPhysicalStrip,ray_phi hd C hb (norm_phaseAngle _) (mul_pos hNR ht)]
    rw[show (d:ℝ)^n*A=(N:ℝ)*A by dsimp[N];norm_cast,phaseAngle_pow]
    rw[mul_pow,←ofReal_pow,←Real.exp_nat_mul]
    congr 2 <;> dsimp[N,u] <;> norm_cast
  let k:ℝ→ℂ:=fun t=>globalPhi d hd b (Z t)/((Real.exp t:ℂ)*u)
  have hDen(t:ℝ):((Real.exp t:ℂ)*u)≠0:=mul_ne_zero
    (by exact_mod_cast (Real.exp_pos t).ne') (norm_ne_zero_iff.1 ((norm_phaseAngle A).trans_ne one_ne_zero))
  have hkc:ContinuousOn k (Ioi (0:ℝ)):=by
    have hZc:ContinuousOn Z (Ioi (0:ℝ)):=hH.comp_continuousOn
      (continuousOn_directPhysicalStrip hd ha |>.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht=>ht))
    apply ContinuousOn.div
    · exact C.phi_cont.comp (continuousOn_const.prodMk hZc) (fun t ht=>hDom t ht)
    · fun_prop
    · exact fun t _=>hDen t
  have hkPow(t:ℝ)(ht:0<t):(k t)^N=1:=by
    dsimp[k]
    rw[div_pow,hPow t ht,div_self (pow_ne_zero _ (hDen t))]
  have hkT:k T=1:=by
    change globalPhi d hd b (H (directPhysicalStrip hd a (T,A)))/((Real.exp T:ℂ)*u)=1
    rw[hSeed,directPhysicalStrip,ray_phi hd C hb (norm_phaseAngle _) hT]
    exact div_self (hDen T)
  let V:={w:ℂ|w^N=1}
  have hV:V.Finite:=powerFiber_finite N hN 1 one_ne_zero
  have hM:MapsTo k (Ioi (0:ℝ)) V:=fun t ht=>hkPow t ht
  intro t ht
  have hkt:k t=1:=(isPreconnected_Ioi.constant_of_mapsTo hV.isDiscrete hkc hM ht hT).trans hkT
  have hPhi:globalPhi d hd b (Z t)=(Real.exp t:ℂ)*u:=
    ((div_eq_iff (hDen t)).1 hkt).trans (one_mul _)
  change Z t=Y t
  calc Z t=globalChi d hd b (globalPhi d hd b (Z t)):=(C.chi_phi _ (hDom t ht)).symm
       _=Y t:=by rw[hPhi];rfl

/-- An exact ray comparison on positive heights carries each
literal actual landing point, then the entire completed ray. -/
theorem actual_direct_completed_ray_map {d:ℕ}(hd:2≤d){a b x y:ℂ}{A:ℝ}
    {H:ℂ→ℂ}(hH:Continuous H)
    (hA:A∈landingAngles d hd a x)(hB:A∈landingAngles d hd b y)
    (hRay:∀t>0,H (directPhysicalStrip hd a (t,A))=directPhysicalStrip hd b (t,A)):
    ∀t≥0,H (directLandedPhysicalRay hd a x A t)=directLandedPhysicalRay hd b y A t:=by
  have hAX:Tendsto (fun t=>directPhysicalStrip hd a (t,A)) (𝓝[>]0) (𝓝 x):=hA
  have hBY:Tendsto (fun t=>directPhysicalStrip hd b (t,A)) (𝓝[>]0) (𝓝 y):=hB
  have he:H x=y:=tendsto_nhds_unique (hH.continuousAt.tendsto.comp hAX)
    (hBY.congr' (by filter_upwards[self_mem_nhdsWithin] with t ht;exact (hRay t ht).symm))
  intro t ht
  rcases ht.eq_or_lt with h|h
  · simp[←h,directLandedPhysicalRay,he]
  · simpa only[directLandedPhysicalRay,h.ne',if_false] using hRay t h

end GeneralMultibrot.ActualNormalizedFilledEnd
