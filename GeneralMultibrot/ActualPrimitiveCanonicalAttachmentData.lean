/- Construct the canonical entry of the actual raw/marked class
record from the genuine low-strip radial canonical attachment.
Only physical contour buffers, a compact outer containment, and
the genuine marked original end neighborhoods are inputs. The
required trim proper class is proved, not hypothesized. -/
module
public import GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
public import GeneralMultibrot.ActualPrimitiveCanonicalAttachmentEnds
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function unitInterval
open scoped Classical
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualPrimitiveRadialPushFamily
open GeneralMultibrot.ActualPrimitiveCanonicalRawAttachment
open GeneralMultibrot.ActualPrimitiveCanonicalAttachmentEnds
open GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
open GeneralMultibrot.ActualPrimitiveTrimClassReflection (fullIncl)
open GeneralMultibrot.ActualPrimitiveBoundedClassRecovery (Y)
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (middleAt)
open GeneralMultibrot.ActualPrimitiveAttachedMiddleDetour (middleAt_inverse)
open GeneralMultibrot.PrimitiveKahnSource GeneralMultibrot.RouteArcCount
namespace GeneralMultibrot.ActualPrimitiveCanonicalAttachmentData
set_option maxHeartbeats 6500000
variable {κ:Type}[Fintype κ]{U:Set ℂ}{N:κ→Filter ℂ}{P:κ→ℂ→ℂ}{h:κ→ℝ}
variable (H:Sys U N P h)(L:LowSystem H)
variable (a:κ→ℝ)(ha:∀e,0≤a e∧a e<L.k e/2)
variable {K:Set ℂ}{ι:Type*}
variable (O:ℂ≃ₜℂ)(R:ℝ)
variable (hUeq:trimmed H L (fun _=>0)=Y O (K:=K))
variable (T:↥(Y O (K:=K))≃ₜ↥(trimmed H L a))
variable (E:ι→ℂ≃ₜℂ)(B:ι→ℝ)(M:↥(Kᶜ)≃ₜext E)
variable (hX:trimmed H L a⊆Y O (K:=K))
variable (i j:ι)
def T₀:↥(trimmed H L (fun _=>0))≃ₜ↥(trimmed H L a):=(Homeomorph.setCongr hUeq).trans T
def markSource(x:trimmed H L (fun _=>0)):ext E:=M (fullIncl O (Homeomorph.setCongr hUeq x))
variable (hT:∀x,(T₀ H L a O hUeq T x:ℂ)=pushMap H L a 0 x)
variable (γ:C(I,ℂ))(hγ:∀t:I,γ t∈trimmed H L (fun _=>0))
variable (hProper:Proper (trimmed H L a)ᶜ γ)
variable (e₀ e₁:κ)(he₀:0<a e₀)(he₁:0<a e₁)
variable (z₀ z₁:ℂ)(hz₀:z₀∈S (L.k e₀))(hz₁:z₁∈S (L.k e₁))
variable (hi₀:z₀.im=a e₀)(hi₁:z₁.im=a e₁)
variable (h0:P e₀ z₀=γ 0)(h1:P e₁ z₁=γ 1)
variable (hU:IsOpen U)(hCompact:∀C:Set ℂ,IsCompact C→C⊆U→∀e,Cᶜ∈N e)
variable (hRawRange:∀t:I,‖O.symm (γ t)‖<R)
variable (hLoRange:∀u∈Ioc (0:ℝ) 1,‖O.symm (P e₀ (originalZ a e₀ z₀ u))‖<R)
variable (hHiRange:∀u∈Ioc (0:ℝ) 1,‖O.symm (P e₁ (originalZ a e₁ z₁ u))‖<R)
variable (hBufLo:∀x:trimmed H L (fun _=>0),∀u∈Ioc (0:ℝ) 1,
    (x:ℂ)=P e₀ (originalZ a e₀ z₀ u)→(markSource H L O hUeq E M x:ℂ)∈broad E B i)
variable (hBufHi:∀x:trimmed H L (fun _=>0),∀u∈Ioc (0:ℝ) 1,
    (x:ℂ)=P e₁ (originalZ a e₁ z₁ u)→(markSource H L O hUeq E M x:ℂ)∈broad E B j)
variable (hLowFilt:∀ε>0,∃V∈N e₀,∀x:trimmed H L (fun _=>0),(x:ℂ)∈V→
    ‖(E i).symm (markSource H L O hUeq E M x:ℂ)‖<1+ε)
variable (hHighFilt:∀ε>0,∃V∈N e₁,∀x:trimmed H L (fun _=>0),(x:ℂ)∈V→
    ‖(E j).symm (markSource H L O hUeq E M x:ℂ)‖<1+ε)
include ha hT hγ hProper he₀ he₁ hz₀ hz₁ hi₀ hi₁ h0 h1 hU hCompact
    hRawRange hLoRange hHiRange hBufLo hBufHi hLowFilt hHighFilt in
theorem actual_canonical_attachment_data:
    ∃C:Attachment O R E B M hX i j (trimGap H L a γ hProper),
      PHom (T∘C.path) (trimGap H L a γ hProper):=by
  obtain ⟨β,hβ,hMid,hClass,hLo,hHi⟩:=actual_canonical_raw_attachment H L a ha
    (T₀ H L a O hUeq T) hT γ hγ hProper e₀ e₁ he₀ he₁ z₀ z₁ hz₀ hz₁ hi₀ hi₁ h0 h1 hU hCompact
  let p:=Homeomorph.setCongr hUeq∘β
  have hp:Continuous p:=(Homeomorph.setCongr hUeq).continuous.comp hβ.continuous
  have hRange(t:J):‖O.symm (p t:ℂ)‖<R:=by
    change ‖O.symm (β t:ℂ)‖<R
    by_cases hL:(t:ℝ)≤1/3
    · rw [hLo t hL]
      exact hLoRange _ ⟨mul_pos (by norm_num) t.property.1,by linarith⟩
    by_cases hR:2/3≤(t:ℝ)
    · rw [hHi t hR]
      exact hHiRange _ ⟨mul_pos (by norm_num) (sub_pos.2 t.property.2),by linarith⟩
    let u:I:=⟨3*(t:ℝ)-1,by linarith,by linarith⟩
    have he:middleAt u=t:=Subtype.ext (by change (1+(3*(t:ℝ)-1))/3=t;ring)
    rw [←he,hMid]
    exact hRawRange u
  have hRaw(t:J):markPath O E M p (middleAt (clos t))=markRaw O E M hX (trimGap H L a γ hProper t):=by
    apply congrArg M
    apply Subtype.ext
    exact hMid (clos t)
  have hLeft(t:J)(ht:(t:ℝ)≤1/3):(markPath O E M p t:ℂ)∈broad E B i:=
    hBufLo (β t) _ ⟨mul_pos (by norm_num) t.property.1,by linarith⟩ (hLo t ht)
  have hRight(t:J)(ht:2/3≤(t:ℝ)):(markPath O E M p t:ℂ)∈broad E B j:=
    hBufHi (β t) _ ⟨mul_pos (by norm_num) (sub_pos.2 t.property.2),by linarith⟩ (hHi t ht)
  have hL:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qL E (markPath O E M p) i t‖<1+ε:=by
    intro ε hε
    obtain ⟨V,hV,hMap⟩:=hLowFilt ε hε
    obtain ⟨δ,hδ,hD⟩:=actual_canonical_low_end H L a ha β e₀ he₀ z₀ hLo V hV
    exact ⟨δ,hδ,fun t ht=>hMap (β t) (hD t ht)⟩
  have hR:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qR E (markPath O E M p) j t‖<1+ε:=by
    intro ε hε
    obtain ⟨V,hV,hMap⟩:=hHighFilt ε hε
    obtain ⟨δ,hδ,hD⟩:=actual_canonical_high_end H L a ha β e₁ he₁ z₁ hHi V hV
    refine ⟨δ,hδ,fun t ht=>hMap (β (revJ t)) (hD (revJ t) (by change 1-δ<1-(t:ℝ);linarith))⟩
  refine ⟨⟨p,hp,hRange,hRaw,hLeft,hRight,hL,hR⟩,?_⟩
  exact hClass
end GeneralMultibrot.ActualPrimitiveCanonicalAttachmentData
#print axioms GeneralMultibrot.ActualPrimitiveCanonicalAttachmentData.actual_canonical_attachment_data
