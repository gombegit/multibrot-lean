/- True compact shrinking-stub homotopy in the actual physical thin
source, from a full point-to-W expansion to the literal raw gap.
All endpoints are the same actual two physical boundary circles.
This adapts our checked shrinking-time lemma, not global strip
coordinate radial motion. -/
module
public import GeneralMultibrot.ActualPrimitiveFinitePointExpansion
public import GeneralMultibrot.ActualPrimitiveShrinkingStubs
public import GeneralMultibrot.ActualPrimitiveMappedPiece
public import GeneralMultibrot.ActualPrimitiveConcRegroup
public import GeneralMultibrot.ActualPrimitiveOuterStubGlue
public import GeneralMultibrot.ActualPrimitiveCompactProperOpenGeneral
@[expose] public section
noncomputable section
open Set Topology Metric Complex Function unitInterval
open GeneralMultibrot.ActualPrimitiveFinitePointExpansionCore
open GeneralMultibrot.PrimitiveKahnSource GeneralMultibrot.PrimitivePhysicalSegmentDecomposition
open GeneralMultibrot.ActualPrimitiveMappedPiece
open GeneralMultibrot.ActualPrimitiveConcRegroup
open GeneralMultibrot.ActualPrimitiveRawConcDeform
open GeneralMultibrot.ActualPrimitiveRawConcDeformInterior
open GeneralMultibrot.ActualPrimitiveShrinkingStubs
namespace GeneralMultibrot.ActualPrimitivePhysicalTrimConcat
set_option maxHeartbeats 4500000
variable {n:ℕ}{V:Set ℂ}(F:Frame (n:=n) V)
variable (γ:C(unitInterval,ℂ))(hγ:∀t:unitInterval,γ t∈F.punct)
variable (hProper:Proper F.thinᶜ γ)
variable (i j:Fin n)(h0:‖(F.A i).symm (γ 0)‖=1)(h1:‖(F.A j).symm (γ 1)‖=1)
def midFamily:C(unitInterval×unitInterval,ℂ):=⟨fun z=>F.expand (unitInterval.symm z.1) (γ z.2),
  F.expand_joint_cont.comp ((continuous_symm.comp continuous_fst).prodMk ((γ.continuous.subtype_mk hγ).comp continuous_snd))⟩
include hProper in
theorem mid_interior(s t:unitInterval)(ht₀:t≠0)(ht₁:t≠1):midFamily F γ hγ (s,t)∈F.thin:=by
  exact F.expand_thin (unitInterval.symm s) (not_not.mp (hProper.2.2 t ht₀ ht₁))
include h0 in
theorem mid_left(s:unitInterval):midFamily F γ hγ (s,0)=F.stub i (γ 0) (unitInterval.symm s):=F.expand_boundary i (γ 0) h0 _
include h1 in
theorem mid_right(s:unitInterval):midFamily F γ hγ (s,1)=F.stub j (γ 1) (unitInterval.symm s):=F.expand_boundary j (γ 1) h1 _
theorem mid_final:(midFamily F γ hγ).curry 1=γ:=by
  ext t
  change F.expand (unitInterval.symm 1) (γ t)=γ t
  rw [show unitInterval.symm (1:unitInterval)=0 by simp,F.expand_zero (hγ t)]

theorem stub_interior(i:Fin n)(x:ℂ)(hx:‖(F.A i).symm x‖=1)(t:unitInterval)(ht:t≠0):F.stub i x t∈F.thin:=
  F.stub_thin i x hx t (lt_of_le_of_ne t.property.1 (fun h=>ht (Subtype.ext h.symm)))
include hγ hProper h0 h1 in
theorem actual_physical_trim_concat:
    ∃w:C(unitInterval,ℂ),Proper F.thinᶜ w∧Hom F.thinᶜ w γ∧
      (∀t:unitInterval,w (firstThird t)=F.stub i (γ 0) t)∧
      (∀t:unitInterval,w (midThird t)=F.expand 1 (γ t))∧
      (∀t:unitInterval,w (lastThird t)=F.stub j (γ 1) (unitInterval.symm t)):=by
  let Hm:=midFamily F γ hγ
  let p:=F.stub i (γ 0)
  let q:=F.stub j (γ 1)
  let revq:=revp q
  let b:=Hm.curry 0
  have e1:p 1=b 0:=by
    have he:=mid_left F γ hγ i h0 0
    simpa [Hm,p,b] using he.symm
  have e2:b 1=revq 0:=by
    have he:=mid_right F γ hγ j h1 0
    simpa [Hm,q,b,revq] using he
  let w:=glue p b revq e1 e2
  have hStart:w 0=γ 0:=by rw [show w 0=p 0 from glue_zero _ _,show p 0=γ 0 from F.stub_zero i _]
  have hEnd:w 1=γ 1:=by
    rw [show w 1=revq 1 from glue_one _ _]
    change q (unitInterval.symm 1)=γ 1
    rw [show unitInterval.symm (1:unitInterval)=0 by simp,show q 0=γ 1 from F.stub_zero j _]
  have hb(t:unitInterval):b t∈F.thin:=by
    by_cases ht:t=0
    · rw [ht,←e1];exact stub_interior F i (γ 0) h0 1 one_ne_zero
    by_cases ht':t=1
    · rw [ht',e2];simpa [revq,revp_apply] using stub_interior F j (γ 1) h1 1 one_ne_zero
    exact mid_interior F γ hγ hProper 0 t ht ht'
  have hw:Proper F.thinᶜ w:=by
    refine ⟨hStart.symm ▸ hProper.1,hEnd.symm ▸ hProper.2.1,?_⟩
    intro t ht₀ ht₁
    apply not_not.mpr
    change glue p b revq e1 e2 t∈F.thin
    rcases glue_cases e1 e2 t with ⟨u,hu,hU⟩|⟨u,hu⟩|⟨u,hu,hU⟩ <;> rw [hu]
    · exact stub_interior F i (γ 0) h0 u (hU ht₀)
    · exact hb u
    · exact stub_interior F j (γ 1) h1 (unitInterval.symm u) (fun he=>hU ht₁ (by simpa using congrArg unitInterval.symm he))
  have hwL(t:unitInterval):w (firstThird t)=p t:=glue_first e1 e2 t
  have hwM(t:unitInterval):w (midThird t)=b t:=glue_mid_exact e1 e2 t
  have hwR(t:unitInterval):w (lastThird t)=revq t:=glue_last e1 e2 t
  let X:=piece w
  have hL(s:unitInterval):Hm (s,0)=X.a (lower X false s):=by
    have he:lower X false s=firstThird (unitInterval.symm s):=Subtype.ext (by
      change (1-(s:ℝ))*(1/3)+(s:ℝ)*0=(1-(s:ℝ))/3;ring)
    change Hm (s,0)=w (lower X false s)
    rw [he,hwL];exact mid_left F γ hγ i h0 s
  have hR(s:unitInterval):Hm (s,1)=X.a (upper X false s):=by
    have he:upper X false s=lastThird s:=Subtype.ext (by
      change (1-(s:ℝ))*(2/3)+(s:ℝ)*1=(2+(s:ℝ))/3;ring)
    change Hm (s,1)=w (upper X false s)
    rw [he,hwR];exact mid_right F γ hγ j h1 s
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
  have hHom:=actual_shrinking_stub_hom X X Hm hL hR (show F.thinᶜ⊆F.thinᶜ from subset_rfl) hw hw hw.1 hw.2.1
    (fun s t h0 h1=>by simpa only [mem_compl_iff,not_not] using mid_interior F γ hγ hProper s t h0 h1) b rfl j1 j2
  have he:glue (restrictPath X.a 0 X.l) b (restrictPath X.a X.r 1) j1 j2=w:=by
    ext t
    change g3 (restrictPath w 0 X.l) b (restrictPath w X.r 1) (3*(t:ℝ)-1)=g3 p b revq (3*(t:ℝ)-1)
    rw [hcL,hcR]
  rw [he,mid_final F γ hγ] at hHom
  refine ⟨w,hw,hHom,hwL,fun t=>?_,hwR⟩
  rw [hwM]
  change F.expand (unitInterval.symm 0) (γ t)=F.expand 1 (γ t)
  rw [show unitInterval.symm (0:unitInterval)=1 by simp]
end GeneralMultibrot.ActualPrimitivePhysicalTrimConcat
#print axioms GeneralMultibrot.ActualPrimitivePhysicalTrimConcat.actual_physical_trim_concat
