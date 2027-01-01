/- The canonical original attached path is the actual low-trim inverse
of the true compact radial concatenation. Its finite middle is the
literal original raw gap and its tails are the same positive
low strips approaching the actual original compact ends. Pushing
it to the thin domain gives the genuine raw proper class. -/
module
public import GeneralMultibrot.ActualPrimitiveThinTrimmedConc
public import GeneralMultibrot.ActualPrimitiveCompactGapProperGeneral
public import GeneralMultibrot.ActualPrimitiveDetouredTowerClass
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function unitInterval
open scoped Classical
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualPrimitiveRadialPushFamily
open GeneralMultibrot.PrimitiveKahnSource GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveThinTrimmedConc
open GeneralMultibrot.ActualPrimitiveCompactProperOpenGeneral
open GeneralMultibrot.ActualPrimitiveCompactGapProperGeneral
open GeneralMultibrot.ActualPrimitiveDetouredTowerClass (phom_map_homeo)
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (middleAt)
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery (J)
open GeneralMultibrot.ActualPrimitiveConcRegroup
namespace GeneralMultibrot.ActualPrimitiveCanonicalRawAttachment
set_option maxHeartbeats 6500000
variable {ι:Type}[Fintype ι]{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
variable (H:Sys Y N P h)(L:LowSystem H)
variable (a:ι→ℝ)(ha:∀e,0≤a e∧a e<L.k e/2)
variable (T:↥(trimmed H L (fun _=>0))≃ₜ↥(trimmed H L a))
variable (hT:∀x,(T x:ℂ)=pushMap H L a 0 x)
def originalZ(e:ι)(z:ℂ)(u:ℝ):ℂ:=(z.re:ℂ)+((u*a e):ℂ)*Complex.I
include ha in
theorem originalZ_low(e:ι)(z:ℂ)(he:0<a e){u:ℝ}(hu:0<u)(hu₁:u≤1):
    originalZ a e z u∈S (L.k e):=by
  refine ⟨by simpa [originalZ] using mul_pos hu he,?_⟩
  have h:=mul_le_of_le_one_left he.le hu₁
  simpa [originalZ] using h.trans_lt ((ha e).2.trans (half_lt_self (L.pos e)))
include ha hT in
theorem actual_push_original_stub(e:ι)(z:ℂ)(he:0<a e)(u:I)(hu:u≠0):
    (T ⟨P e (originalZ a e z u),low_layer_to_trimmed H L (fun _=>0) (fun _=>le_rfl)
      (originalZ_low H L a ha e z he (lt_of_le_of_ne u.property.1 (fun he=>hu (Subtype.ext he.symm))) u.property.2)⟩:ℂ)
      =stub H L a ha e z he u:=by
  have hu':0<(u:ℝ):=lt_of_le_of_ne u.property.1 (fun h=>hu (Subtype.ext h.symm))
  have hZ:=originalZ_low H L a ha e z he hu' u.property.2
  rw [hT]
  unfold pushMap
  rw [radialMap_eq H L (fun _=>le_rfl) (fun _=>le_rfl) (push_mapsZero H L a ha 0) hZ rfl]
  change P e (radialLift (pushF H L a 0 e) (originalZ a e z u))=P e (stubZ H L a e z u)
  congr 1
  apply Complex.ext
  · simp [radialLift,originalZ,stubZ]
  · rw [radialLift_im]
    simp only [originalZ,add_im,ofReal_im,mul_I_im,ofReal_re,zero_add,stubZ]
    unfold pushF
    simp only [show ((0:I):ℝ)=0 from rfl,sub_zero,one_mul]
    simp only [Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    have hU:(u:ℝ)*a e≤L.k e/2:=(mul_le_of_le_one_left he.le u.property.2).trans (ha e).2.le
    rw [radialPush_low (half_pos (L.pos e)) hU,sub_div,div_self (half_pos (L.pos e)).ne']
    unfold gap
    ring
include ha in
theorem actual_trim_forward_exact (T':↥(trimmed H L (fun _=>0))≃ₜ↥(trimmed H L a))
    (hT':∀x,(T' x:ℂ)=radialMap H L (fun _=>0) (fun e=>radialPush (a e) (L.k e/2)) x):
    ∀x,(T' x:ℂ)=pushMap H L a 0 x:=by
  intro x
  rw [hT']
  unfold pushMap
  have he:pushF H L a (0:I)=fun e=>radialPush (a e) (L.k e/2):=by
    funext e t;simp [pushF]
  rw [he]

def trimGap(γ:C(I,ℂ))(hg:Proper (trimmed H L a)ᶜ γ)(t:J):trimmed H L a:=
  ⟨γ (clos t),by simpa only [mem_compl_iff,not_not] using hg.2.2 _ (fun he=>t.property.1.ne' (congrArg Subtype.val he)) (fun he=>t.property.2.ne (congrArg Subtype.val he))⟩
theorem trimGap_proper(γ:C(I,ℂ))(hg:Proper (trimmed H L a)ᶜ γ):IsProperMap (trimGap H L a γ hg):=by
  let M:=Homeomorph.setCongr (compl_compl (trimmed H L a))
  exact M.isProperMap.comp (actual_compact_gap_proper γ hg)
theorem trimGap_class {γ w:C(I,ℂ)}(hg:Proper (trimmed H L a)ᶜ γ)(hw:Proper (trimmed H L a)ᶜ w)
    (h:Hom (trimmed H L a)ᶜ w γ):PHom (trimGap H L a w hw) (trimGap H L a γ hg):=
  phom_map_homeo (Homeomorph.setCongr (compl_compl (trimmed H L a))) (actual_compact_Hom_open hw hg h)
variable (γ:C(I,ℂ))(hγ:∀t:I,γ t∈trimmed H L (fun _=>0))
variable (hProper:Proper (trimmed H L a)ᶜ γ)
variable (e₀ e₁:ι)(he₀:0<a e₀)(he₁:0<a e₁)
variable (z₀ z₁:ℂ)(hz₀:z₀∈S (L.k e₀))(hz₁:z₁∈S (L.k e₁))
variable (hi₀:z₀.im=a e₀)(hi₁:z₁.im=a e₁)
variable (h0:P e₀ z₀=γ 0)(h1:P e₁ z₁=γ 1)
variable (hY:IsOpen Y)(hCompact:∀C:Set ℂ,IsCompact C→C⊆Y→∀i,Cᶜ∈N i)
include ha hT hY hCompact hz₀ hz₁ hi₀ hi₁ h0 h1 hProper hγ he₀ he₁ in
theorem actual_canonical_raw_attachment:
    ∃β:J→trimmed H L (fun _=>0),IsProperMap β∧
      (∀t:I,(β (middleAt t):ℂ)=γ t)∧PHom (T∘β) (trimGap H L a γ hProper)∧
      (∀t:J,(t:ℝ)≤1/3→(β t:ℂ)=P e₀ (originalZ a e₀ z₀ (3*(t:ℝ))))∧
      (∀t:J,2/3≤(t:ℝ)→(β t:ℂ)=P e₁ (originalZ a e₁ z₁ (3*(1-(t:ℝ))))):=by
  obtain ⟨w,hw,hHom,hL,hM,hR⟩:=actual_trimmed_radial_concat H L a ha γ hγ hProper
    e₀ e₁ he₀ he₁ z₀ z₁ hz₀ hz₁ hi₀ hi₁ h0 h1 hY hCompact
  let v:=trimGap H L a w hw
  let β:=T.symm∘v
  have hβ:IsProperMap β:=T.symm.isProperMap.comp (trimGap_proper H L a w hw)
  have hEq:T∘β=v:=by funext t;exact T.apply_symm_apply (v t)
  have hPH:PHom (T∘β) (trimGap H L a γ hProper):=hEq.symm ▸ trimGap_class H L a hProper hw hHom
  refine ⟨β,hβ,?_,hPH,?_,?_⟩
  · intro t
    have he:v (middleAt t)=T (γSub H L γ hγ t):=by
      apply Subtype.ext
      change w (clos (middleAt t))=(T (γSub H L γ hγ t):ℂ)
      rw [show clos (middleAt t)=midThird t from Subtype.ext rfl,hM,hT]
    change (T.symm (v (middleAt t)):ℂ)=γ t
    rw [he,T.symm_apply_apply];rfl
  · intro t ht
    let u:I:=⟨3*(t:ℝ),mul_nonneg (by norm_num) t.property.1.le,by linarith⟩
    have hu:u≠0:=fun he=>t.property.1.ne' (by have hh:=congrArg Subtype.val he;change 3*(t:ℝ)=0 at hh;linarith)
    have htime:clos t=firstThird u:=Subtype.ext (by change (t:ℝ)=3*(t:ℝ)/3;ring)
    have hZ:=originalZ_low H L a ha e₀ z₀ he₀ (lt_of_le_of_ne u.property.1 (fun he=>hu (Subtype.ext he.symm))) u.property.2
    let x:trimmed H L (fun _=>0):=⟨P e₀ (originalZ a e₀ z₀ u),low_layer_to_trimmed H L (fun _=>0) (fun _=>le_rfl) hZ⟩
    have he:v t=T x:=by
      apply Subtype.ext
      change w (clos t)=(T x:ℂ)
      rw [htime,hL]
      exact (actual_push_original_stub H L a ha T hT e₀ z₀ he₀ u hu).symm
    change (T.symm (v t):ℂ)=_
    rw [he,T.symm_apply_apply]
  · intro t ht
    let u:I:=⟨3*(t:ℝ)-2,by linarith,by linarith [t.property.2]⟩
    let s:I:=unitInterval.symm u
    have hs:s≠0:=fun he=>t.property.2.ne (by have hh:=congrArg Subtype.val he;change 1-(3*(t:ℝ)-2)=0 at hh;linarith)
    have htime:clos t=lastThird u:=Subtype.ext (by change (t:ℝ)=(2+(3*(t:ℝ)-2))/3;ring)
    have hZ:=originalZ_low H L a ha e₁ z₁ he₁ (lt_of_le_of_ne s.property.1 (fun he=>hs (Subtype.ext he.symm))) s.property.2
    let x:trimmed H L (fun _=>0):=⟨P e₁ (originalZ a e₁ z₁ s),low_layer_to_trimmed H L (fun _=>0) (fun _=>le_rfl) hZ⟩
    have he:v t=T x:=by
      apply Subtype.ext
      change w (clos t)=(T x:ℂ)
      rw [htime,hR]
      exact (actual_push_original_stub H L a ha T hT e₁ z₁ he₁ s hs).symm
    change (T.symm (v t):ℂ)=_
    rw [he,T.symm_apply_apply]
    change P e₁ (originalZ a e₁ z₁ (s:ℝ))=_
    rw [show (s:ℝ)=3*(1-(t:ℝ)) by change 1-(3*(t:ℝ)-2)=_;ring]
end GeneralMultibrot.ActualPrimitiveCanonicalRawAttachment
#print axioms GeneralMultibrot.ActualPrimitiveCanonicalRawAttachment.actual_canonical_raw_attachment
