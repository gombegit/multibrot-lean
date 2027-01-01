/-
Exact noncut zero-bin ray phase and the actual long-depth
physical terminal window. The native ordinary-ring reference
must be the same locally simple selected H4 reference path,
with its exact shared real return foot. It is not assumed
to be an original global dynamical ray.

Source-only pending kernel verification.
-/
module
public import GeneralMultibrot.ActualDLOriginalLongMarkerWindow
public import GeneralMultibrot.ActualDLH4NativeLongWindow
public import GeneralMultibrot.ActualDLH4LandedMarkerRay
public import GeneralMultibrot.ActualDLReferenceRayArm
@[expose] public section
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
open GeneralMultibrot.ActualPhaseAFlowerGrowth (actualFlower)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 3400000

/-- At a genuine noncut point of the selected compact,
the ordinary ray limit is pinned by any locally simple actual
reference access there. No equality of physical global rays
from separately chosen mark transports is necessary. -/
theorem actual_DL_noncut_native_ray_limit {d:ℕ}{hd:2≤d}{c:ℂ}
    (hc:c∈multibrotSet d)
    {K:Set ℂ}{φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ)(hK:IsCompact K)(hKG:K⊆filledJuliaSet d c)
    {p u:ℂ}(hp:p∈K)(hNC:IsPreconnected (K\{p}))
    {A:ℝ}(hA:A∈landingAngles d hd c p)
    (Γ:Path p u)(hΓ:∀t:I,0<t→Γ t∈Kᶜ)
    (hΓi:InjOn Γ (Icc (0:I) ⟨1/4,by norm_num,by norm_num⟩))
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
  have hInj:InjOn Λ (Icc (0:I) ⟨1/4,by norm_num,by norm_num⟩):=by
    intro t _ v _ he
    exact Subtype.ext (by simpa only [hG] using congrArg (greenPotential d c) he)
  obtain ⟨y,hy,hΛL⟩:=actual_completed_gap_start_phase E hK Λ hp (fun t ht=>hOut t ht.1)
  have he:=actual_H4_simple_reference_same_mark_phase E hK hp hNC Γ Λ hΓ hOut hΓi hInj hx hy hΓL hΛL
  rw [←he] at hΛL
  apply hΛL.congr'
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  rw [Function.comp_apply,Function.comp_apply,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
  change θ (completedRay hd c A p (1*t))=_
  rw [one_mul]

/-- Transfer the exact native 18-turn bound for the same H4
terminal contact to the actual deepest fat window. The zero
reference is a genuine simple path at the physical zero-bin
tip, whose ordinary circular phase is identified by noncut.
The actual foot-band comparison and the shared real return
reference remain explicit inputs from H4, not substituted
with a presumed integer phase. -/
theorem actual_DL_original_long_terminal
    {d p q s:ℕ}{hd:2≤d}{c:ℂ}
    {O:MarkedReturnData d p c}{N:MarkedReturnData d (p*q) c}
    {F:OriginalFatStagePacket (hd:=hd) O N}{k:Fin p}
    {Ephys:Set ℂ}{hD:36<d^s}
    (W:OriginalLongWindow (s:=s) F k Ephys hD)(hc:c∈multibrotSet d)
    {Y K:Set ℂ}(A:FilledEnd Y K)
    (hEc:IsCompact Ephys)(hEG:Ephys⊆filledJuliaSet d c)
    (hBc:IsCompact (actualFlower N.L k))(hBG:actualFlower N.L k⊆filledJuliaSet d c)
    (D:RingCoordinates A.D (A.H ''Ephys))(C:RingCoordinates A.D (A.H ''actualFlower N.L k))
    (G:NativeReturnData (d:=d) (t:=p*s) (e:=d^s) (c:=c) A D C)
    (Rnew:ReflectedOrdinaryEnd D.theta D.P D.h)
    (R₀:ReflectedOrdinaryEnd G.source.theta G.source.P G.source.h)
    (R₁:ReflectedOrdinaryEnd G.target.theta G.target.P G.target.h)
    {a₀ η₀:ℝ}(hRef:G.Es.k a₀=η₀)
    {u:ℂ}(Γ:Path (W.P ⟨0,by omega⟩).x u)
    (hΓ:∀t:I,0<t→Γ t∈Ephysᶜ)
    (hΓi:InjOn Γ (Icc (0:I) ⟨1/4,by norm_num,by norm_num⟩))
    (hΓL:Tendsto (G.source.theta∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (R₀.axisPhase a₀)))
    {J:ℂ→ℂ}(Jm:MapsTo J (S D.h) (S C.h))(Je:∀z∈S D.h,C.P (J z)=D.P z)
    {g ξ:ℝ→ℂ}(gc:ContinuousOn g (Icc 0 1))
    (hg:∀t∈Ioo (0:ℝ) 1,ξ t∈S D.h∧g t=J (ξ t))
    {η:ℝ}(hη:Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝 (η:ℂ)))
    {v:ℂ}(hv:v∈Ephys)(hg0:g 0∈S C.h)(hV:C.P (g 0)=A.H v)
    (hNear:|G.ν η-G.ν η₀|≤(18:ℝ)):
    v∈closure ((F.fat k).W (2*q+2)).S.reg:=by
  have hN:‖R₀.axisPhase a₀‖=1:=R₀.axisPhase_norm a₀
  have hZero:Tendsto (G.source.theta∘completedRay hd c (W.P ⟨0,by omega⟩).A (W.P ⟨0,by omega⟩).x)
      (𝓝[>] (0:ℝ)) (𝓝 (R₀.axisPhase a₀)):=
    actual_DL_noncut_native_ray_limit hc G.source.exteriorPair hEc hEG (W.marks ⟨0,by omega⟩).1
      W.zeroNoncut (W.P ⟨0,by omega⟩).Al Γ hΓ hΓi hN hΓL
  have hW:=actual_H4_native_long_window_terminal hc hD A hEc hEG hBc hBG D C G Rnew R₀ R₁
    W.Base W.baseMember W.P W.W W.pinj W.marks W.pW W.Wmem W.material W.ordered W.oneTurn
    W.right W.left W.power hRef hZero Jm Je gc hg hη hv hg0 hV hNear
  exact W.deepest v hv hW

end GeneralMultibrot.ActualALMeasuredSelection
