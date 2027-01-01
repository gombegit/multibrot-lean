/- Joint analyticity on a complex Banach parameter and the actual
physical collar implies holomorphic dependence in the uniform norm
on a fixed compact collar, including spatial derivative.
No pointwise-only differentiability is substituted.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveCommonPhysicalCollar
public import GeneralMultibrot.ActualPrimitiveAnalyticBeltramiInterpolation
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Asymptotics
namespace GeneralMultibrot.ActualPrimitiveJointCompactHolomorphic
set_option autoImplicit false
set_option maxHeartbeats 5000000
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]

theorem actual_joint_holomorphic_compact_family
    {V:Set E}{W K:Set ℂ}(hV:IsOpen V)(hW:IsOpen W)(hK:IsCompact K)
    (hKW:K⊆W){F:E × ℂ→ℂ}(hF:AnalyticOnNhd ℂ F (V×ˢW)):
    letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
    ∃G:E→C(K,ℂ),DifferentiableOn ℂ G V∧∀p∈V,∀z:K,G p z=F (p,z):=by
  classical
  letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
  have hD:AnalyticOnNhd ℂ (fderiv ℂ F) (V×ˢW):=hF.fderiv
  have hFc(p:E)(hp:p∈V):Continuous (fun z:K=>F (p,z)):=by
    apply continuous_iff_continuousAt.2
    intro z
    exact (hF (p,z) ⟨hp,hKW z.2⟩).continuousAt.comp
      (f := fun u : K => (p, (u:ℂ))) (x := z)
      (continuousAt_const.prodMk continuous_subtypeVal.continuousAt)
  let G(p:E):C(K,ℂ):=if hp:p∈V then ⟨fun z=>F (p,z),hFc p hp⟩ else 0
  have hG(p:E)(hp:p∈V)(z:K):G p z=F (p,z):=by simp[G,hp]
  refine ⟨G,?_,hG⟩
  intro p hp
  have hDc:ContinuousOn (fun z:ℂ=>fderiv ℂ F (p,z)) K:=
    hD.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz=>⟨hp,hKW hz⟩)
  obtain ⟨M,hM⟩:=(hK.image_of_continuousOn hDc).isBounded.exists_norm_le
  let M':ℝ:=max M 0
  have hMb(z:K):‖fderiv ℂ F (p,z)‖≤M':=
    (hM _ ⟨(z:ℂ),z.2,rfl⟩).trans (le_max_left _ _)
  let A(t:E):C(K,ℂ):=
    ⟨fun z=>fderiv ℂ F (p,z) (t,0), by
      apply continuous_iff_continuousAt.2
      intro z
      exact ((ContinuousLinearMap.apply ℂ ℂ ((t,0):E × ℂ)).continuous.continuousAt).comp
        (f := fun u : K => fderiv ℂ F (p, (u:ℂ))) (x := z)
        ((hD (p,z) ⟨hp,hKW z.2⟩).continuousAt.comp
          (f := fun u : K => (p, (u:ℂ))) (x := z)
          (continuousAt_const.prodMk continuous_subtypeVal.continuousAt))⟩
  let L:E→ₗ[ℂ]C(K,ℂ):=
    {toFun:=A
     map_add':=by
       intro x y
       ext z
       change fderiv ℂ F (p,z) (x+y,0) = fderiv ℂ F (p,z) (x,0)+fderiv ℂ F (p,z) (y,0)
       rw[←map_add];congr 1;simp
     map_smul':=by
       intro c x
       ext z
       change fderiv ℂ F (p,z) (c•x,0) = c•fderiv ℂ F (p,z) (x,0)
       rw[←map_smul];congr 1;simp }
  have hL:∀t:E,‖L t‖≤M'*‖t‖:=by
    intro t
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro z
    change ‖fderiv ℂ F (p,z) (t,0)‖≤M'*‖t‖
    have hB:‖((t,0):E × ℂ)‖=‖t‖:=by simp[Prod.norm_def]
    exact ((fderiv ℂ F (p,z)).le_opNorm (t,0)).trans (by rw[hB];gcongr;exact hMb z)
  let L':E→L[ℂ]C(K,ℂ):=L.mkContinuous M' hL
  refine (show HasFDerivAt G L' p from ?_).differentiableAt.differentiableWithinAt
  rw[hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro e he
  have hUni:∀ᶠ q in 𝓝 p,∀z∈K,‖fderiv ℂ F (q,z)-fderiv ℂ F (p,z)‖<e:=by
    apply hK.eventually_forall_of_forall_eventually
    intro z hz
    have hC:ContinuousAt (fun t:E × ℂ=>fderiv ℂ F t-fderiv ℂ F (p,t.2)) (p,z):=
      (hD (p,z) ⟨hp,hKW hz⟩).continuousAt.sub
      ((hD (p,z) ⟨hp,hKW hz⟩).continuousAt.comp
        (f := fun u : E × ℂ => (p,u.2)) (x := (p,z))
        (continuousAt_const.prodMk continuous_snd.continuousAt))
    have hC':ContinuousAt (fun t:E × ℂ=>‖fderiv ℂ F t-fderiv ℂ F (p,t.2)‖) (p,z):=hC.norm
    exact hC'.tendsto.eventually_mem (Iio_mem_nhds (by simpa using he))
  obtain ⟨r,hr,hrB⟩:=Metric.mem_nhds_iff.1
    (inter_mem (hV.mem_nhds hp) hUni)
  filter_upwards[ball_mem_nhds p hr] with q hq
  have hqV:q∈V:=(hrB hq).1
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro z
  have hDq:∀w∈ball p r,DifferentiableAt ℂ
      (fun w:E=>F (w,z)-fderiv ℂ F (p,z) (w,0)) w:=by
    intro w hw
    exact ((hF (w,z) ⟨(hrB hw).1,hKW z.2⟩).differentiableAt.comp w
      (f := fun v : E => (v, (z:ℂ)))
      (differentiableAt_id.prodMk (differentiableAt_const (z:ℂ)))).sub
      ((fderiv ℂ F (p,z)).differentiableAt.comp w
        (f := fun v : E => (v, (0:ℂ)))
        (differentiableAt_id.prodMk (differentiableAt_const (0:ℂ))))
  have hDerB:∀w∈ball p r,‖fderiv ℂ
      (fun w:E=>F (w,z)-fderiv ℂ F (p,z) (w,0)) w‖≤e:=by
    intro w hw
    let J:E→L[ℂ]E × ℂ:=ContinuousLinearMap.inl ℂ E ℂ
    have hLine:HasFDerivAt (fun x:E=>(x,(z:ℂ))) J w:=by
      convert J.hasFDerivAt.add_const (0,(z:ℂ)) using 1
      ext x <;> simp[J]
    have h₁:=((hF (w,z) ⟨(hrB hw).1,hKW z.2⟩).differentiableAt.hasFDerivAt.comp w hLine)
    have h₂:=((fderiv ℂ F (p,z)).hasFDerivAt.comp w J.hasFDerivAt)
    have hsub : HasFDerivAt (fun v : E => F (v,z) - fderiv ℂ F (p,z) (v,0))
        ((fderiv ℂ F (w,z) - fderiv ℂ F (p,z)).comp J) w := by
      rw [ContinuousLinearMap.sub_comp]
      exact h₁.sub h₂
    rw[hsub.fderiv]
    have hJn:‖J‖≤1:=by apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num);intro x;simp[J,Prod.norm_def]
    have hcomp := ContinuousLinearMap.opNorm_comp_le (fderiv ℂ F (w,z)-fderiv ℂ F (p,z)) J
    exact hcomp.trans ((mul_le_mul_of_nonneg_left hJn (norm_nonneg _)).trans
      (by rw[mul_one];exact ((hrB hw).2 z z.2).le))
  have hMv:=Convex.norm_image_sub_le_of_norm_fderiv_le hDq hDerB
    (convex_ball p r) (mem_ball_self hr) hq
  change ‖G q z-G p z-L' (q-p) z‖≤e*‖q-p‖
  rw[hG q hqV z,hG p hp z]
  change ‖F (q,z)-F (p,z)-fderiv ℂ F (p,z) (q-p,0)‖≤_
  have heq:F (q,z)-F (p,z)-fderiv ℂ F (p,z) (q-p,0)=
    (F (q,z)-fderiv ℂ F (p,z) (q,0))-(F (p,z)-fderiv ℂ F (p,z) (p,0)):=by
      rw[show ((q-p,0):E × ℂ)=(q,0)-(p,0) by simp,map_sub];abel
  rw[heq]
  exact hMv

/-- The spatial derivative of a jointly analytic source matching is
itself a jointly analytic map and has the same uniform collar law. -/
theorem actual_joint_holomorphic_compact_spatial_derivative
    {V:Set E}{W K:Set ℂ}(hV:IsOpen V)(hW:IsOpen W)(hK:IsCompact K)
    (hKW:K⊆W){F:E × ℂ→ℂ}(hF:AnalyticOnNhd ℂ F (V×ˢW)):
    letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
    ∃G:E→C(K,ℂ),DifferentiableOn ℂ G V∧
      ∀p∈V,∀z:K,G p z=deriv (fun w=>F (p,w)) z:=by
  let B(q:E × ℂ):ℂ:=fderiv ℂ F q (0,1)
  have hB:AnalyticOnNhd ℂ B (V×ˢW):=fun q hq=>
    ((ContinuousLinearMap.apply ℂ ℂ ((0,1):E × ℂ)).analyticAt _).comp (hF.fderiv q hq)
  obtain ⟨G,hG,hEq⟩:=actual_joint_holomorphic_compact_family hV hW hK hKW hB
  refine ⟨G,hG,fun p hp z=>?_⟩
  rw[hEq p hp z]
  exact ((hF (p,z) ⟨hp,hKW z.2⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt
    (z:ℂ) ((hasDerivAt_const (z:ℂ) p).prodMk (hasDerivAt_id (z:ℂ)))).deriv.symm

end GeneralMultibrot.ActualPrimitiveJointCompactHolomorphic
