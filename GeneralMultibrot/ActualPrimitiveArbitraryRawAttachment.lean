/- Canonical actual attachment to an arbitrary reused top positive
Jordan contour, NOT assumed to be a global AF_t equipotential.
Use the actual bounded compact collapse and point expansion trim
homeomorphism. The inverse whole compact gap has literal raw middle,
true retained source tails, and the actual trimmed proper class. -/
module
public import GeneralMultibrot.ActualPrimitivePhysicalTrimStubs
public import GeneralMultibrot.ActualPrimitivePhysicalTrimConcat
public import GeneralMultibrot.ActualPrimitiveCompactGapProperGeneral
public import GeneralMultibrot.ActualPrimitiveDetouredTowerClass
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitivePhysicalTrimFrame
open GeneralMultibrot.ActualPrimitivePhysicalTrimConcat
open GeneralMultibrot.ActualPrimitiveCompactProperOpenGeneral
open GeneralMultibrot.ActualPrimitiveCompactGapProperGeneral
open GeneralMultibrot.ActualPrimitiveDetouredTowerClass (phom_map_homeo)
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (middleAt)
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery (J)
open GeneralMultibrot.ActualPrimitiveConcRegroup
namespace GeneralMultibrot.ActualPrimitiveArbitraryRawAttachment
set_option maxHeartbeats 5200000
variable {n:ℕ}{W G:Fin n→Set ℂ}{V:Set ℂ}
variable (D:TrimFrame W G V)(γ:C(unitInterval,ℂ))
variable (hγ:∀t:unitInterval,γ t∈D.original)(hOff:∀t:unitInterval,γ t∉D.C.host)
variable (hProper:Proper D.F.thinᶜ γ)
variable (i j:Fin n)(h0:‖(D.F.A i).symm (γ 0)‖=1)(h1:‖(D.F.A j).symm (γ 1)‖=1)
def gapThin(w:C(unitInterval,ℂ))(hw:Proper D.F.thinᶜ w)(t:J):D.F.thin:=
  ⟨w (clos t),not_not.mp (hw.2.2 _ (fun h=>t.property.1.ne' (congrArg Subtype.val h)) (fun h=>t.property.2.ne (congrArg Subtype.val h)))⟩
theorem gapThin_proper(w:C(unitInterval,ℂ))(hw:Proper D.F.thinᶜ w):IsProperMap (gapThin D w hw):=
  (Homeomorph.setCongr (compl_compl D.F.thin)).isProperMap.comp (actual_compact_gap_proper w hw)
theorem gapThin_hom {w v:C(unitInterval,ℂ)}(hw:Proper D.F.thinᶜ w)(hv:Proper D.F.thinᶜ v)(h:Hom D.F.thinᶜ w v):
    PHom (gapThin D w hw) (gapThin D v hv):=
  phom_map_homeo (Homeomorph.setCongr (compl_compl D.F.thin)) (actual_compact_Hom_open hw hv h)
include hγ in
theorem actual_raw_in_punct(t:unitInterval):γ t∈D.F.punct:=by
  refine ⟨(hγ t).1,?_⟩
  rintro ⟨i,hi⟩
  have hMark:D.F.mark i∈G i:=by
    rw [D.mark_eq]
    exact (D.C.D i).root
  exact (hγ t).2 (mem_iUnion.2 ⟨i,hi ▸ hMark⟩)
include hγ hOff hProper h0 h1 in
theorem actual_arbitrary_canonical_attachment:
    ∃β:J→D.original,IsProperMap β∧(∀t:unitInterval,(β (middleAt t):ℂ)=γ t)∧
      PHom (D.T∘β) (gapThin D γ hProper)∧
      (∀t:J,(t:ℝ)≤1/3→(β t:ℂ)∈closure (W i)\G i)∧
      (∀t:J,2/3≤(t:ℝ)→(β t:ℂ)∈closure (W j)\G j)∧
      (∀O:Set ℂ,IsOpen O→G i⊆O→∃δ>0,∀t:J,(t:ℝ)<δ→(β t:ℂ)∈O)∧
      (∀O:Set ℂ,IsOpen O→G j⊆O→∃δ>0,∀t:J,1-δ<(t:ℝ)→(β t:ℂ)∈O):=by
  obtain ⟨w,hw,hHom,hL,hM,hR⟩:=actual_physical_trim_concat D.F γ (actual_raw_in_punct D γ hγ) hProper i j h0 h1
  let v:=gapThin D w hw
  let β:=D.T.symm∘v
  have hβ:IsProperMap β:=D.T.symm.isProperMap.comp (gapThin_proper D w hw)
  have hEq:D.T∘β=v:=by funext t;exact D.T.apply_symm_apply (v t)
  have hPH:PHom (D.T∘β) (gapThin D γ hProper):=hEq.symm ▸ gapThin_hom D hw hProper hHom
  have hMid(t:unitInterval):(β (middleAt t):ℂ)=γ t:=by
    let x:D.original:=⟨γ t,hγ t⟩
    have he:v (middleAt t)=D.T x:=by
      apply Subtype.ext
      change w (clos (middleAt t))=D.F.expand 1 (D.C.map (γ t))
      rw [show clos (middleAt t)=midThird t from Subtype.ext rfl,hM,D.C.map_off (γ t) (hOff t)]
    change (D.T.symm (v (middleAt t)):ℂ)=γ t
    rw [he,D.T.symm_apply_apply]
  have leftTime(t:J)(ht:(t:ℝ)≤1/3):∃u:unitInterval,(u:ℝ)=3*(t:ℝ)∧∃hu:0<(u:ℝ),
      v t=⟨D.F.stub i (γ 0) u,D.F.stub_thin i (γ 0) h0 u hu⟩:=by
    let u:unitInterval:=⟨3*(t:ℝ),mul_nonneg (by norm_num) t.property.1.le,by linarith⟩
    have hu:0<(u:ℝ):=mul_pos (by norm_num) t.property.1
    refine ⟨u,rfl,hu,Subtype.ext ?_⟩
    change w (clos t)=D.F.stub i (γ 0) u
    rw [show clos t=firstThird u from Subtype.ext (by change (t:ℝ)=3*(t:ℝ)/3;ring),hL]
  have rightTime(t:J)(ht:2/3≤(t:ℝ)):∃u:unitInterval,(u:ℝ)=3*(1-(t:ℝ))∧∃hu:0<(u:ℝ),
      v t=⟨D.F.stub j (γ 1) u,D.F.stub_thin j (γ 1) h1 u hu⟩:=by
    let u:unitInterval:=⟨3*(1-(t:ℝ)),mul_nonneg (by norm_num) (sub_nonneg.2 t.property.2.le),by linarith⟩
    have hu:0<(u:ℝ):=mul_pos (by norm_num) (sub_pos.2 t.property.2)
    refine ⟨u,rfl,hu,Subtype.ext ?_⟩
    change w (clos t)=D.F.stub j (γ 1) u
    have he:clos t=lastThird (unitInterval.symm u):=Subtype.ext (by change (t:ℝ)=(2+(1-3*(1-(t:ℝ))))/3;ring)
    rw [he,hR];simp
  refine ⟨β,hβ,hMid,hPH,?_,?_,?_,?_⟩
  · intro t ht
    obtain ⟨u,_,hu,he⟩:=leftTime t ht
    change (D.T.symm (v t):ℂ)∈closure (W i)\G i
    rw [he];exact D.inverse_stub_in i (γ 0) h0 u hu
  · intro t ht
    obtain ⟨u,_,hu,he⟩:=rightTime t ht
    change (D.T.symm (v t):ℂ)∈closure (W j)\G j
    rw [he];exact D.inverse_stub_in j (γ 1) h1 u hu
  · intro O hO hGO
    obtain ⟨δ,hδ,hD⟩:=D.inverse_stub_low i (γ 0) h0 O hO hGO
    let ε:=min (1/3:ℝ) (δ/3)
    have hε:0<ε:=lt_min (by norm_num) (by positivity)
    refine ⟨ε,hε,fun t ht=>?_⟩
    obtain ⟨u,hu,hu',he⟩:=leftTime t (ht.le.trans (min_le_left _ _))
    change (D.T.symm (v t):ℂ)∈O
    rw [he]
    exact hD u hu' (by rw [hu];have hh:=ht.trans_le (min_le_right _ _);linarith) hu'
  · intro O hO hGO
    obtain ⟨δ,hδ,hD⟩:=D.inverse_stub_low j (γ 1) h1 O hO hGO
    let ε:=min (1/3:ℝ) (δ/3)
    have hε:0<ε:=lt_min (by norm_num) (by positivity)
    refine ⟨ε,hε,fun t ht=>?_⟩
    obtain ⟨u,hu,hu',he⟩:=rightTime t (by have hh:=min_le_left (1/3:ℝ) (δ/3);change 1-min (1/3:ℝ) (δ/3)<(t:ℝ) at ht;linarith)
    change (D.T.symm (v t):ℂ)∈O
    rw [he]
    exact hD u hu' (by rw [hu];have hh:=min_le_right (1/3:ℝ) (δ/3);change 1-min (1/3:ℝ) (δ/3)<(t:ℝ) at ht;linarith) hu'
end GeneralMultibrot.ActualPrimitiveArbitraryRawAttachment
#print axioms GeneralMultibrot.ActualPrimitiveArbitraryRawAttachment.actual_arbitrary_canonical_attachment
