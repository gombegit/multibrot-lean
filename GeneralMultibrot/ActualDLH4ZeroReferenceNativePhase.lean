/-
Exact noncut zero-bin ray phase and the actual long-depth
physical terminal window. The native ordinary-ring reference
must be the same locally simple selected H4 reference path,
with its exact shared real return foot. It is not assumed
to be an original global dynamical ray.

Source-only pending kernel verification.
-/
module
public import GeneralMultibrot.ActualDLOriginalLongTerminal
public import GeneralMultibrot.ActualDLH4EighthReferenceNoncutMarkerPhase
public import GeneralMultibrot.ActualDLH4ReferencePhaseReflect
public import GeneralMultibrot.ActualDLOriginalLongMarkerWindow
public import GeneralMultibrot.ActualDLH4NativeLongWindow
public import GeneralMultibrot.ActualDLH4LandedMarkerRay
public import GeneralMultibrot.ActualDLReferenceRayArm
@[expose] public section
open GeneralMultibrot.ActualPhaseAFlowerGrowth (actualFlower)
noncomputable section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualDLReferenceRayArm GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLContextFatBundle
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.CanonicalActualIntrinsicEndIndices
open GeneralMultibrot.ActualOrbitPortraitUnlink (physicalStrip_eq_angle_ray)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 3400000

theorem actual_H4_eighth_noncut_native_ray_limit {d:ℕ}{hd:2≤d}{c:ℂ}
    (hc:c∈multibrotSet d)
    {K:Set ℂ}{φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ)(hK:IsCompact K)(hKG:K⊆filledJuliaSet d c)
    {p u:ℂ}(hp:p∈K)(hNC:IsPreconnected (K\{p}))
    {A:ℝ}(hA:A∈landingAngles d hd c p)
    (Γ:Path p u)(hΓ:∀t:I,0<t→Γ t∈Kᶜ)
    (hΓi:InjOn Γ (Icc (0:I) ⟨1/8,by norm_num,by norm_num⟩))
    {x:ℂ}(hx:‖x‖=1)(hΓL:Tendsto (θ∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 x)):
    Tendsto (θ∘completedRay hd c A p) (𝓝[>] (0:ℝ)) (𝓝 x):=by
  have hL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 p):=by
    simp only [physicalStrip_eq_angle_ray];exact hA
  let Λ:=heightRayPath hc one_pos hL
  have hG(t:I):greenPotential d c (Λ t)=(t:ℝ):=by
    change greenPotential d c (completedRay hd c A p (1*(t:ℝ)))=_
    rw [one_mul]
    exact completedRay_green hd hc hL (t:ℝ) t.2.1
  have hOut:∀t:I,0<t→Λ t∈Kᶜ:=by
    intro t ht h
    have he:=greenPotential_zero_of_mem_filled hd (hKG h)
    rw [hG] at he
    exact ht.ne' (Subtype.ext he)
  have hInj:InjOn Λ (Icc (0:I) ⟨1/8,by norm_num,by norm_num⟩):=by
    intro t _ v _ he
    exact Subtype.ext (by simpa only [hG] using congrArg (greenPotential d c) he)
  obtain ⟨y,hy,hΛL⟩:=actual_completed_gap_start_phase E hK Λ hp (fun t ht=>hOut t ht.1)
  have he:=actual_H4_eighth_reference_same_mark_phase E hK hp hNC Γ Λ hΓ hOut hΓi hInj hx hy hΓL hΛL
  rw [←he] at hΛL
  apply hΛL.congr'
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  rw [Function.comp_apply,Function.comp_apply,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
  change θ (completedRay hd c A p (1*t))=_
  rw [one_mul]


/-- The initial physical access need not stay in the native collar
globally. Its literal positive initial segment does, because the
true zero tip belongs to the actual inverse collar. Only the
auxiliary reference is reparametrized, never a measured curve. -/
theorem actual_H4_zero_reference_native_phase
    {d p q s:ℕ}{hd:2≤d}{c:ℂ}
    {O:MarkedReturnData d p c}{N:MarkedReturnData d (p*q) c}
    {F:OriginalFatStagePacket (hd:=hd) O N}{k:Fin p}
    {Ephys:Set ℂ}{hD:36<d^s}
    (W:OriginalLongWindow (s:=s) F k Ephys hD)(hc:c∈multibrotSet d)
    {Y K:Set ℂ}(A:FilledEnd Y K)(hEc:IsCompact Ephys)(hEG:Ephys⊆filledJuliaSet d c)
    (D:RingCoordinates A.D (A.H ''Ephys))(C:RingCoordinates A.D (A.H ''actualFlower N.L k))
    (G:NativeReturnData (d:=d) (t:=p*s) (e:=d^s) (c:=c) A D C)
    (RD:ReflectedOrdinaryEnd D.theta D.P D.h)
    (R₀:ReflectedOrdinaryEnd G.source.theta G.source.P G.source.h)
    {u:ℂ}(Γ:Path (W.P ⟨0,by omega⟩).x u)
    (hΓ:∀v:I,0<v→Γ v∈Ephysᶜ)
    (hΓi:InjOn Γ (Icc (0:I) ⟨1/8,by norm_num,by norm_num⟩))
    {η₀:ℝ}(hOrd:Tendsto (D.theta∘A.H∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (RD.axisPhase η₀))):
    ∃a₀:ℝ,G.Es.k a₀=η₀∧
      Tendsto (G.source.theta∘completedRay hd c (W.P ⟨0,by omega⟩).A (W.P ⟨0,by omega⟩).x)
      (𝓝[>] (0:ℝ)) (𝓝 (R₀.axisPhase a₀)):=by
  classical
  let z:ℂ:=(W.P ⟨0,by omega⟩).x
  have hz:z∈Ephys:=(W.marks ⟨0,by omega⟩).1
  have hU:G.I.U∈𝓝 z:=G.I.openU.mem_nhds (G.I.containsK hz)
  have hG:Γ.extend 0=z:=by simp [z]
  have hNear:Γ.extend⁻¹'G.I.U∈𝓝 (0:ℝ):=
    Γ.continuous_extend.continuousAt.preimage_mem_nhds (hG.symm ▸ hU)
  obtain ⟨δ,hδ,hBall⟩:=Metric.mem_nhds_iff.1 hNear
  let r:ℝ:=min (δ/2) (1/2)
  have hr:0<r:=lt_min (half_pos hδ) (by norm_num)
  have hrδ:r<δ:=(min_le_left _ _).trans_lt (half_lt_self hδ)
  have hr1:r≤1:=(min_le_right _ _).trans (by norm_num)
  let v:I:=⟨r,hr.le,hr1⟩
  let Λ:Path z (Γ v):=(Γ.subpath 0 v).cast Γ.source.symm rfl
  let shortParam : unitInterval → unitInterval := fun t=>Icc.convexComb (0:I) v t
  have hshortParam(t:I):((shortParam t):ℝ)=(t:ℝ)*r:=by simp [shortParam,v,Icc.coe_convexComb]
  have hΛ(t:I):Λ t=Γ (shortParam t):=rfl
  have hshortParampos(t:I)(ht:0<t):0<shortParam t:=by
    have ht':0<(t:ℝ):=ht
    change 0<((shortParam t):ℝ)
    rw [hshortParam]
    exact mul_pos ht' hr
  have hshortParamle(t:I):((shortParam t):ℝ)≤r:=by rw [hshortParam];exact mul_le_of_le_one_left hr.le t.2.2
  have hΛU:∀t:I,Λ t∈G.I.U:=by
    intro t
    rw [hΛ]
    have hB:((shortParam t):ℝ)∈Metric.ball (0:ℝ) δ:=by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (shortParam t).2.1]
      exact (hshortParamle t).trans_lt hrδ
    have h:=hBall hB
    change Γ.extend ((shortParam t):ℝ)∈G.I.U at h
    rwa [Path.extend_apply Γ (shortParam t).2] at h
  have hΛout:∀t:I,0<t→Λ t∈Ephysᶜ:=by
    intro t ht
    rw [hΛ]
    exact hΓ _ (hshortParampos t ht)
  have hΛi:InjOn Λ (Icc (0:I) ⟨1/8,by norm_num,by norm_num⟩):=by
    intro a ha b hb he
    have hm(t:I)(ht:t∈Icc (0:I) ⟨1/8,by norm_num,by norm_num⟩):
        shortParam t∈Icc (0:I) ⟨1/8,by norm_num,by norm_num⟩:=by
      refine ⟨(shortParam t).2.1,?_⟩
      change ((shortParam t):ℝ)≤1/8
      rw [hshortParam]
      exact (mul_le_of_le_one_right t.2.1 hr1).trans ht.2
    have hEq:shortParam a=shortParam b:=hΓi (hm a ha) (hm b hb) (by simpa only [hΛ] using he)
    apply Subtype.ext
    exact mul_right_cancel₀ hr.ne' (by simpa only [hshortParam] using congrArg Subtype.val hEq)
  have hScale:Tendsto (fun t:ℝ=>r*t) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=
    actual_positive_scale_lower_nhds hr
  have hL:Tendsto (D.theta∘A.H∘Λ.extend) (𝓝[>] (0:ℝ)) (𝓝 (RD.axisPhase η₀)):=by
    apply (hOrd.comp hScale).congr'
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have htR:r*t∈Icc (0:ℝ) 1:=⟨mul_nonneg hr.le ht.1.le,(mul_le_of_le_one_right hr.le ht.2.le).trans hr1⟩
    change D.theta (A.H (Γ.extend (r*t)))=D.theta (A.H (Λ.extend t))
    rw [Path.extend_apply Γ htR,Path.extend_apply Λ ⟨ht.1.le,ht.2.le⟩,hΛ]
    apply congrArg (fun v:I=>D.theta (A.H (Γ v)))
    apply Subtype.ext
    rw [hshortParam]
    ring
  obtain ⟨a₀,ha₀⟩:=G.Es.ks η₀
  have hΛL:=actual_H4_reference_phase_reflect_local G.I.openU hEc G.source D R₀ RD G.Es Λ hz
    (fun t ht=>⟨hΛU t,hΛout t ht.1⟩)
    (show Tendsto (D.theta∘A.H∘Λ.extend) (𝓝[>] (0:ℝ)) (𝓝 (RD.axisPhase (G.Es.k a₀))) from (by rw [ha₀];exact hL))
  exact ⟨a₀,ha₀,actual_H4_eighth_noncut_native_ray_limit hc G.source.exteriorPair hEc hEG hz
    W.zeroNoncut (W.P ⟨0,by omega⟩).Al Λ hΛout hΛi (R₀.axisPhase_norm a₀) hΛL⟩

end GeneralMultibrot.ActualALMeasuredSelection
