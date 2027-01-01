/- The canonical radial-attachment representative in the positive
thin source is truly homotopic, with proper compact ends, to the
original raw gap. Both extra radial stubs shrink in real geometry
and time. In particular the final path does not pause on a thin
boundary. -/
module
public import GeneralMultibrot.ActualPrimitiveRadialPushFamily
public import GeneralMultibrot.ActualPrimitiveMappedPiece
public import GeneralMultibrot.ActualPrimitiveOuterStubGlue
public import GeneralMultibrot.ActualPrimitiveShrinkingStubs
public import GeneralMultibrot.ActualPrimitiveCompactProperOpenGeneral
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex unitInterval Function
open scoped Classical
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualPrimitiveRadialPushFamily
open GeneralMultibrot.PrimitiveKahnSource GeneralMultibrot.PrimitivePhysicalSegmentDecomposition
open GeneralMultibrot.ActualPrimitiveMappedPiece
open GeneralMultibrot.ActualPrimitiveConcRegroup
open GeneralMultibrot.ActualPrimitiveRawConcDeform
open GeneralMultibrot.ActualPrimitiveRawConcDeformInterior
open GeneralMultibrot.ActualPrimitiveShrinkingStubs
open GeneralMultibrot.ActualPrimitiveCompactProperOpenGeneral
namespace GeneralMultibrot.ActualPrimitiveThinTrimmedConc
set_option maxHeartbeats 8000000
variable {ι:Type}[Fintype ι]{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
variable (H:Sys Y N P h)(L:LowSystem H)
variable (a:ι→ℝ)(ha:∀e,0≤a e∧a e<L.k e/2)

def stubZ(e:ι)(z:ℂ)(t:I):ℂ:=(z.re:ℂ)+((a e+(t:ℝ)*gap H L a e):ℂ)*Complex.I
theorem stubZ_cont(e:ι)(z:ℂ):Continuous (stubZ H L a e z):=by unfold stubZ;fun_prop
include ha in
theorem stubZ_in(e:ι)(z:ℂ)(he:0<a e)(t:I):stubZ H L a e z t∈S (L.k e):=by
  have hg:=gap_pos H L a ha e he
  have hL:=gap_le H L a ha e
  have hLe:(t:ℝ)*gap H L a e≤gap H L a e:=mul_le_of_le_one_left hg.le t.property.2
  have hPos:0<a e+(t:ℝ)*gap H L a e:=add_pos_of_pos_of_nonneg he (mul_nonneg t.property.1 hg.le)
  have hSum:a e+(t:ℝ)*gap H L a e≤a e+gap H L a e:=by linarith
  exact ⟨by simpa [stubZ] using hPos,by simpa [stubZ] using
    (lt_of_le_of_lt hSum (hL.trans_lt (half_lt_self (L.pos e))))⟩
include ha in
def stub(e:ι)(z:ℂ)(he:0<a e):C(I,ℂ):=⟨P e∘stubZ H L a e z,
  (H.af e).diff.continuousOn.comp_continuous (stubZ_cont H L a e z)
    (fun t=>S_mono ((L.half e).trans (half_le_self (H.pos e).le)) (stubZ_in H L a ha e z he t))⟩
include ha in
theorem stub_zero(e:ι)(z:ℂ)(he:0<a e)(hz:z.im=a e):stub H L a ha e z he 0=P e z:=by
  change P e (stubZ H L a e z 0)=P e z
  congr 1
  apply Complex.ext <;> simp [stubZ,hz]
include ha in
theorem stub_interior(e:ι)(z:ℂ)(he:0<a e)(t:I)(ht:t≠0):
    stub H L a ha e z he t∈trimmed H L a:=by
  apply low_layer_to_trimmed H L a (fun j=>(ha j).1)
  have ht':0<(t:ℝ):=lt_of_le_of_ne t.property.1 (fun h=>ht (Subtype.ext h.symm))
  refine ⟨?_,(stubZ_in H L a ha e z he t).2⟩
  change a e<(stubZ H L a e z t).im
  simpa [stubZ] using (lt_add_of_pos_right (a e) (mul_pos ht' (gap_pos H L a ha e he)))

variable (γ:C(I,ℂ))(hγ:∀t:I,γ t∈trimmed H L (fun _=>0))
variable (hProper:Proper (trimmed H L a)ᶜ γ)
variable (e₀ e₁:ι)(he₀:0<a e₀)(he₁:0<a e₁)
variable (z₀ z₁:ℂ)(hz₀:z₀∈S (L.k e₀))(hz₁:z₁∈S (L.k e₁))
variable (hi₀:z₀.im=a e₀)(hi₁:z₁.im=a e₁)
variable (h0:P e₀ z₀=γ 0)(h1:P e₁ z₁=γ 1)
variable (hY:IsOpen Y)(hCompact:∀C:Set ℂ,IsCompact C→C⊆Y→∀i,Cᶜ∈N i)
def γSub(t:I):trimmed H L (fun _=>0):=⟨γ t,hγ t⟩
include hY hCompact ha in
def midFamily:C(I×I,ℂ):=⟨fun z=>pushMap H L a z.1 (γSub H L γ hγ z.2),
  (actual_push_cont H L a ha hY hCompact).comp
    (continuous_fst.prodMk ((γ.continuous.subtype_mk _).comp continuous_snd))⟩
include ha hY hCompact hProper in
theorem mid_interior(s t:I)(ht₀:t≠0)(ht₁:t≠1):
    midFamily H L a ha γ hγ hY hCompact (s,t)∈trimmed H L a:=by
  have ht:γ t∈trimmed H L a:=by simpa only [compl_compl,mem_compl_iff,not_not] using hProper.2.2 t ht₀ ht₁
  exact push_trim_interior H L a ha s ⟨γ t,ht⟩
include ha hY hCompact hz₀ hi₀ h0 in
theorem mid_left(s:I):
    midFamily H L a ha γ hγ hY hCompact (s,0)=
      stub H L a ha e₀ z₀ he₀ (unitInterval.symm s):=by
  change pushMap H L a s (γSub H L γ hγ 0)=P e₀ (stubZ H L a e₀ z₀ (unitInterval.symm s))
  unfold pushMap
  rw [radialMap_eq H L (fun _=>le_rfl) (fun _=>le_rfl) (push_mapsZero H L a ha s) hz₀ h0]
  congr 1
  apply Complex.ext
  · simp [radialLift,stubZ]
  · rw [radialLift_im,hi₀,push_boundary H L a ha]
    simp [stubZ]
include ha hY hCompact hz₁ hi₁ h1 in
theorem mid_right(s:I):
    midFamily H L a ha γ hγ hY hCompact (s,1)=
      stub H L a ha e₁ z₁ he₁ (unitInterval.symm s):=by
  change pushMap H L a s (γSub H L γ hγ 1)=P e₁ (stubZ H L a e₁ z₁ (unitInterval.symm s))
  unfold pushMap
  rw [radialMap_eq H L (fun _=>le_rfl) (fun _=>le_rfl) (push_mapsZero H L a ha s) hz₁ h1]
  congr 1
  apply Complex.ext
  · simp [radialLift,stubZ]
  · rw [radialLift_im,hi₁,push_boundary H L a ha]
    simp [stubZ]
include ha hY hCompact in
theorem mid_final:(midFamily H L a ha γ hγ hY hCompact).curry 1=γ:=by
  ext t
  exact push_one_id H L a ha (γSub H L γ hγ t)

include ha hY hCompact hz₀ hz₁ hi₀ hi₁ h0 h1 hProper in
theorem actual_trimmed_radial_concat:
    ∃w:C(I,ℂ),Proper (trimmed H L a)ᶜ w∧Hom (trimmed H L a)ᶜ w γ∧
      (∀t:I,w (firstThird t)=stub H L a ha e₀ z₀ he₀ t)∧
      (∀t:I,w (midThird t)=pushMap H L a 0 (γSub H L γ hγ t))∧
      (∀t:I,w (lastThird t)=stub H L a ha e₁ z₁ he₁ (unitInterval.symm t)):=by
  let Hm:=midFamily H L a ha γ hγ hY hCompact
  let p:=stub H L a ha e₀ z₀ he₀
  let q:=stub H L a ha e₁ z₁ he₁
  let revq:=revp q
  let b:=Hm.curry 0
  have e1:p 1=b 0:=by
    have he:=mid_left H L a ha γ hγ e₀ he₀ z₀ hz₀ hi₀ h0 hY hCompact 0
    simpa [Hm,p,b] using he.symm
  have e2:b 1=revq 0:=by
    have he:=mid_right H L a ha γ hγ e₁ he₁ z₁ hz₁ hi₁ h1 hY hCompact 0
    simpa [Hm,q,b,revq] using he
  let w:=glue p b revq e1 e2
  have hStart:w 0=γ 0:=by rw [show w 0=p 0 from glue_zero _ _,stub_zero H L a ha e₀ z₀ he₀ hi₀,h0]
  have hEnd:w 1=γ 1:=by
    rw [show w 1=revq 1 from glue_one _ _]
    change q (unitInterval.symm 1)=γ 1
    rw [show unitInterval.symm (1:I)=0 by simp,show q 0=P e₁ z₁ from stub_zero H L a ha e₁ z₁ he₁ hi₁,h1]
  have hb(t:I):b t∈trimmed H L a:=by
    by_cases ht:t=0
    · rw [ht,←e1];exact stub_interior H L a ha e₀ z₀ he₀ 1 one_ne_zero
    by_cases ht':t=1
    · rw [ht',e2];simpa [revq,revp_apply] using stub_interior H L a ha e₁ z₁ he₁ 1 one_ne_zero
    exact mid_interior H L a ha γ hγ hProper hY hCompact 0 t ht ht'
  have hw:Proper (trimmed H L a)ᶜ w:=by
    refine ⟨hStart.symm ▸ hProper.1,hEnd.symm ▸ hProper.2.1,?_⟩
    intro t ht₀ ht₁
    apply not_not.mpr
    change glue p b revq e1 e2 t∈trimmed H L a
    rcases glue_cases e1 e2 t with ⟨u,hu,hU⟩|⟨u,hu⟩|⟨u,hu,hU⟩ <;> rw [hu]
    · exact stub_interior H L a ha e₀ z₀ he₀ u (hU ht₀)
    · exact hb u
    · exact stub_interior H L a ha e₁ z₁ he₁ (unitInterval.symm u) (fun he=>hU ht₁ (by simpa using congrArg unitInterval.symm he))
  have hwL(t:I):w (firstThird t)=p t:=glue_first e1 e2 t
  have hwM(t:I):w (midThird t)=b t:=glue_mid_exact e1 e2 t
  have hwR(t:I):w (lastThird t)=revq t:=glue_last e1 e2 t
  let X:=piece w
  have hL(s:I):Hm (s,0)=X.a (lower X false s):=by
    have he:lower X false s=firstThird (unitInterval.symm s):=Subtype.ext (by
      change (1-(s:ℝ))*(1/3)+(s:ℝ)*0=(1-(s:ℝ))/3;ring)
    change Hm (s,0)=w (lower X false s)
    rw [he,hwL];exact mid_left H L a ha γ hγ e₀ he₀ z₀ hz₀ hi₀ h0 hY hCompact s
  have hR(s:I):Hm (s,1)=X.a (upper X false s):=by
    have he:upper X false s=lastThird s:=Subtype.ext (by
      change (1-(s:ℝ))*(2/3)+(s:ℝ)*1=(2+(s:ℝ))/3;ring)
    change Hm (s,1)=w (upper X false s)
    rw [he,hwR];exact mid_right H L a ha γ hγ e₁ he₁ z₁ hz₁ hi₁ h1 hY hCompact s
  have hcL:restrictPath w 0 X.l=p:=by
    ext t
    change w (lerpParam 0 leftThird t)=p t
    rw [show lerpParam 0 leftThird t=firstThird t from Subtype.ext (by
      change (1-(t:ℝ))*0+(t:ℝ)*(1/3)=(t:ℝ)/3;ring),hwL]
  have hcR:restrictPath w X.r 1=revq:=by
    ext t
    change w (lerpParam rightThird 1 t)=revq t
    rw [show lerpParam rightThird 1 t=lastThird t from Subtype.ext (by
      change (1-(t:ℝ))*(2/3)+(t:ℝ)*1=(2+(t:ℝ))/3;ring),hwR]
  have j1:restrictPath X.a 0 X.l 1=b 0:=by change restrictPath w 0 X.l 1=b 0;rw [hcL];exact e1
  have j2:b 1=restrictPath X.a X.r 1 0:=by change b 1=restrictPath w X.r 1 0;rw [hcR];exact e2
  have hHom:=actual_shrinking_stub_hom X X Hm hL hR (show (trimmed H L a)ᶜ⊆(trimmed H L a)ᶜ from subset_rfl) hw hw hw.1 hw.2.1
    (fun s t h0 h1=>by simpa only [mem_compl_iff,not_not] using mid_interior H L a ha γ hγ hProper hY hCompact s t h0 h1)
    b rfl j1 j2
  have he:glue (restrictPath X.a 0 X.l) b (restrictPath X.a X.r 1) j1 j2=w:=by
    ext t
    change g3 (restrictPath w 0 X.l) b (restrictPath w X.r 1) (3*(t:ℝ)-1)=g3 p b revq (3*(t:ℝ)-1)
    rw [hcL,hcR]
  rw [he,mid_final H L a ha γ hγ hY hCompact] at hHom
  exact ⟨w,hw,hHom,hwL,hwM,hwR⟩
end GeneralMultibrot.ActualPrimitiveThinTrimmedConc
#print axioms GeneralMultibrot.ActualPrimitiveThinTrimmedConc.actual_trimmed_radial_concat
