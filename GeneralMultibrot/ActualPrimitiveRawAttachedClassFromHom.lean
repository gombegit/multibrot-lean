/- Genuine proper homotopy of the same raw thin-source path class
transfers to the attached marked center exterior. We use only a finite
truncated middle of that actual homotopy; no ill-defined simultaneous
limit at a non-LC compact core. Actual end tracks remain in the
same broad marked center disks, and the proper cap deformation gives
a true PHom of the whole attached paths. -/
module
public import GeneralMultibrot.ActualPrimitiveUniformPhysicalShell
public import GeneralMultibrot.ActualPrimitiveMiddleProperClass
public import GeneralMultibrot.ActualPrimitiveAttachedMiddleDetour
@[expose] public section
noncomputable section
open Set Function Topology Metric
open GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (middleAt)
open GeneralMultibrot.ActualPrimitiveMiddleProperClass
open GeneralMultibrot.ActualPrimitiveTrackCorrectedMiddle (pause pause_zero pause_one)
open GeneralMultibrot.PrimitivePhysicalSegmentDecomposition (lerpParam lerp_zero lerp_one)
namespace GeneralMultibrot.ActualPrimitiveRawAttachedClassFromHom
set_option maxHeartbeats 6000000
variable {X:Set ℂ}{ι:Type*}
variable (E:ι→ℂ≃ₜℂ)(B:ι→ℝ)(hB:∀i,1<B i)(hD:Pairwise (Disjoint on broad E B))(i j:ι)
variable (φ:X→ext E)(hφ:Continuous φ)
variable (H:I₀×J→X)(hH:Continuous H)
variable (q:ℝ)(hq:0<q)(hq':q<1/2)
def rawL:J:=⟨q,hq,hq'.trans (by norm_num)⟩
def rawR:J:=⟨1-q,by linarith,sub_lt_self _ hq⟩
theorem rawLR:(rawL q hq hq':ℝ)<rawR q hq hq':=by dsimp [rawL,rawR];linarith
def centerL:J:=middleAt (clos (rawL q hq hq'))
def centerR:J:=middleAt (clos (rawR q hq hq'))
theorem centerLR:(centerL q hq hq':ℝ)<centerR q hq hq':=by
  change (1+q)/3<(1+(1-q))/3;linarith
def paramRaw(t:J)(ht0:1/3<(t:ℝ))(ht1:(t:ℝ)<2/3):J:=⟨3*(t:ℝ)-1,by linarith,by linarith⟩
theorem middleAt_rawParam(t:J)(ht0:1/3<(t:ℝ))(ht1:(t:ℝ)<2/3):
    middleAt (clos (paramRaw t ht0 ht1))=t:=by
  apply Subtype.ext
  change (1+(3*(t:ℝ)-1))/3=(t:ℝ);ring
theorem middleJ_cont(l r:J)(hlr:(l:ℝ)<r):Continuous (middleJ l r hlr):=by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp (lerpParam (clos l) (clos r)).continuous
theorem middleJ_at_zero(l r:J)(hlr:(l:ℝ)<r):middleJ l r hlr 0=l:=by
  apply Subtype.ext
  change (lerpParam (clos l) (clos r) 0:ℝ)=(l:ℝ)
  rw [lerp_zero];rfl
theorem middleJ_at_one(l r:J)(hlr:(l:ℝ)<r):middleJ l r hlr 1=r:=by
  apply Subtype.ext
  change (lerpParam (clos l) (clos r) 1:ℝ)=(r:ℝ)
  rw [lerp_one];rfl

theorem middle_affine(u:I₀):
    middleAt (clos (middleJ (rawL q hq hq') (rawR q hq hq') (rawLR q hq hq') u))=
      middleJ (centerL q hq hq') (centerR q hq hq') (centerLR q hq hq') u:=by
  apply Subtype.ext
  change (1+((1-(u:ℝ))*q+(u:ℝ)*(1-q)))/3=
    (1-(u:ℝ))*((1+q)/3)+(u:ℝ)*((1+(1-q))/3)
  ring

variable (β₀ β₁:J→ext E)(hβ₀:Continuous β₀)(hβ₁:Continuous β₁)
variable (hRaw₀:∀t:J,β₀ (middleAt (clos t))=φ (H (0,t)))
variable (hRaw₁:∀t:J,β₁ (middleAt (clos t))=φ (H (1,t)))
variable (hU₀:∀s:I₀,∀t:J,(t:ℝ)≤q→(φ (H (s,t)):ℂ)∈broad E B i)
variable (hU₁:∀s:I₀,∀t:J,1-q≤(t:ℝ)→(φ (H (s,t)):ℂ)∈broad E B j)

theorem actual_extended_left {β:J→ext E}{s:I₀}
    (hRaw:∀t:J,β (middleAt (clos t))=φ (H (s,t)))
    (hTail:∀t:J,(t:ℝ)≤1/3→(β t:ℂ)∈broad E B i)
    (hUniform:∀t:J,(t:ℝ)≤q→(φ (H (s,t)):ℂ)∈broad E B i):
    ∀t:J,(t:ℝ)≤centerL q hq hq'→(β t:ℂ)∈broad E B i:=by
  intro t ht
  by_cases ht':(t:ℝ)≤1/3
  · exact hTail t ht'
  · have hT:(t:ℝ)<2/3:=by change (t:ℝ)≤(1+q)/3 at ht;linarith
    let u:=paramRaw t (lt_of_not_ge ht') hT
    have he:middleAt (clos u)=t:=middleAt_rawParam t _ _
    rw [←he,hRaw]
    apply hUniform
    change 3*(t:ℝ)-1≤q
    change (t:ℝ)≤(1+q)/3 at ht
    linarith
theorem actual_extended_right {β:J→ext E}{s:I₀}
    (hRaw:∀t:J,β (middleAt (clos t))=φ (H (s,t)))
    (hTail:∀t:J,2/3≤(t:ℝ)→(β t:ℂ)∈broad E B j)
    (hUniform:∀t:J,1-q≤(t:ℝ)→(φ (H (s,t)):ℂ)∈broad E B j):
    ∀t:J,(centerR q hq hq':ℝ)≤t→(β t:ℂ)∈broad E B j:=by
  intro t ht
  by_cases ht':(2/3:ℝ)≤t
  · exact hTail t ht'
  · have hT:1/3<(t:ℝ):=by change (1+(1-q))/3≤(t:ℝ) at ht;linarith
    let u:=paramRaw t hT (lt_of_not_ge ht')
    have he:middleAt (clos u)=t:=middleAt_rawParam t _ _
    rw [←he,hRaw]
    apply hUniform
    change 1-q≤3*(t:ℝ)-1
    change (1+(1-q))/3≤(t:ℝ) at ht
    linarith

variable (hL₀:∀t:J,(t:ℝ)≤1/3→(β₀ t:ℂ)∈broad E B i)
variable (hR₀:∀t:J,2/3≤(t:ℝ)→(β₀ t:ℂ)∈broad E B j)
variable (hL₁:∀t:J,(t:ℝ)≤1/3→(β₁ t:ℂ)∈broad E B i)
variable (hR₁:∀t:J,2/3≤(t:ℝ)→(β₁ t:ℂ)∈broad E B j)
variable (hLo₀:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qL E β₀ i t‖<1+ε)
variable (hHi₀:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qR E β₀ j t‖<1+ε)
variable (hLo₁:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qL E β₁ i t‖<1+ε)
variable (hHi₁:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qR E β₁ j t‖<1+ε)

include hq hq' hB hD hφ hH hβ₀ hβ₁ hRaw₀ hRaw₁ hU₀ hU₁ hL₀ hR₀ hL₁ hR₁ hLo₀ hHi₀ hLo₁ hHi₁ in
theorem actual_raw_attached_class_transfer:PHom β₀ β₁:=by
  let l:=centerL q hq hq'
  let r:=centerR q hq hq'
  let p:=middleJ (rawL q hq hq') (rawR q hq hq') (rawLR q hq hq')
  have hp:Continuous p:=middleJ_cont _ _ _
  let M:C(I₀×I₀,ℂ):=⟨fun z=>(φ (H (z.1,p (pause z.2))):ℂ),
    continuous_subtype_val.comp (hφ.comp (hH.comp (continuous_fst.prodMk (hp.comp (pause.continuous.comp continuous_snd)))))⟩
  have hm(s:I₀)(t:I₀):M (s,t)∈ext E:=(φ (H (s,p (pause t)))).property
  have hmL(s:I₀):M (s,0)∈broad E B i:=by
    change (φ (H (s,p (pause 0))):ℂ)∈_
    rw [pause_zero,show p 0=rawL q hq hq' from middleJ_at_zero _ _ _]
    exact hU₀ s _ le_rfl
  have hmR(s:I₀):M (s,1)∈broad E B j:=by
    change (φ (H (s,p (pause 1))):ℂ)∈_
    rw [pause_one,show p 1=rawR q hq hq' from middleJ_at_one _ _ _]
    exact hU₁ s _ le_rfl
  have hM0(t:I₀):M (0,t)=(β₀ (middleJ l r (centerLR q hq hq') (pause t)):ℂ):=by
    change (φ (H (0,p (pause t))):ℂ)=_
    rw [←hRaw₀,middle_affine q hq hq']
  have hM1(t:I₀):M (1,t)=(β₁ (middleJ l r (centerLR q hq hq') (pause t)):ℂ):=by
    change (φ (H (1,p (pause t))):ℂ)=_
    rw [←hRaw₁,middle_affine q hq hq']
  exact actual_corrected_middle_proper_class E B hB hD i j l r (centerLR q hq hq') β₀ β₁ hβ₀ hβ₁
    (actual_extended_left E B i φ H q hq hq' hRaw₀ hL₀ (hU₀ 0))
    (actual_extended_right E B j φ H q hq hq' hRaw₀ hR₀ (hU₁ 0))
    (actual_extended_left E B i φ H q hq hq' hRaw₁ hL₁ (hU₀ 1))
    (actual_extended_right E B j φ H q hq hq' hRaw₁ hR₁ (hU₁ 1))
    hLo₀ hHi₀ hLo₁ hHi₁ M (fun z=>hm z.1 z.2) hmL hmR hM0 hM1
end GeneralMultibrot.ActualPrimitiveRawAttachedClassFromHom
#print axioms GeneralMultibrot.ActualPrimitiveRawAttachedClassFromHom.actual_raw_attached_class_transfer
