/- Consolidated unbuilt exact source drafts. Namespaces unchanged; SHA archived. -/
module
public import GeneralMultibrot.ActualPrimitiveLiftFlowMechanics
public import GeneralMultibrot.PrimitiveFiniteFlowCoarea
public import GeneralMultibrot.PrimitiveActualGradientChain
public import GeneralMultibrot.ActualPrimitiveMeasuredFlowChain
@[expose] public section
section
/- Exact unbuilt source PrimitiveActualGradientTransport.lean SHA256 bf6305495a6549ff525eade0a4b0b70413dc379c86f1fd683b715b899c94511c; original archived. -/
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot.PrimitiveFiniteFlowCoarea
namespace GeneralMultibrot.PrimitiveActualGradientTransport
set_option maxHeartbeats 1400000
variable {L R:Type}[MeasurableSpace L][MeasurableSpace R]
variable {μ:Measure L}{ν:Measure R}(q:L→R)(hq:MeasurableEmbedding q)
    (hMass:Measure.map q μ=ν.restrict (range q))

include hq hMass in
/-- Exact outer transverse mass on actual images, not just a
bound for measurable subsets. -/
theorem actual_image_mass (A:Set L):ν (q '' A)=μ A:=by
  calc ν (q '' A)=(ν.restrict (range q)) (q '' A):=
        (Measure.restrict_eq_self _ (image_subset_range _ _)).symm
    _=(Measure.map q μ) (q '' A):=by rw [hMass]
    _=μ A:=by rw [hq.map_apply,hq.injective.preimage_image]

include hq hMass in
/-- The literal pair-coordinate mapping preserves the full product
outer measure on every set. This is needed for genuine crossed-leaf
pairs, which were not assumed Borel in the width argument. -/
theorem actual_pair_image_mass [SFinite μ][SFinite ν](A:Set (L×L)):
    (ν.prod ν) ((Prod.map q q) '' A)=(μ.prod μ) A:=by
  have hEmb:MeasurableEmbedding (Prod.map q q):=hq.prodMap hq
  have hSub:(Prod.map q q) '' A⊆range q ×ˢ range q:=by
    rintro _ ⟨⟨u,v⟩,hu,rfl⟩
    exact ⟨mem_range_self u,mem_range_self v⟩
  calc (ν.prod ν) ((Prod.map q q) '' A)=
      ((ν.prod ν).restrict (range q ×ˢ range q)) ((Prod.map q q) '' A):=
        (Measure.restrict_eq_self _ hSub).symm
    _=((ν.restrict (range q)).prod (ν.restrict (range q))) ((Prod.map q q) '' A):=by rw [Measure.prod_restrict]
    _=(Measure.map (Prod.map q q) (μ.prod μ)) ((Prod.map q q) '' A):=by
      rw [←hMass,Measure.map_prod_map _ _ hq.measurable hq.measurable]
    _=(μ.prod μ) A:=by rw [hEmb.map_apply,hEmb.injective.preimage_image]

variable {S:Type}[MeasurableSpace S]
variable (pos:R×ℝ→S)(dom:R→Set ℝ)
def pullDom (ℓ:L):Set ℝ:=dom (q ℓ)
def pullPos (z:L×ℝ):S:=pos (q z.1,z.2)

include hq hMass in
/-- True crossed pair labels inject into the repeated actual
rectangle crossing set. The full pair outer measure, rather than
a measurability assumption on intersections, controls the transfer. -/
theorem actual_pull_crossing_le [SFinite μ][SFinite ν]
    (γ:S≃ᵐS)(A B:Set L):
    (μ.prod μ) {z | z.1∈A∧z.2∈B∧∃s∈pullDom q dom z.1,∃t∈pullDom q dom z.2,
       pullPos q pos (z.1,s)=γ (pullPos q pos (z.2,t))}≤
      (ν.prod ν) {z | z.1∈q '' A∧z.2∈q '' B∧∃s∈dom z.1,∃t∈dom z.2,
       pos (z.1,s)=γ (pos (z.2,t))}:=by
  let V:Set (L×L):={z | z.1∈A∧z.2∈B∧∃s∈pullDom q dom z.1,∃t∈pullDom q dom z.2,
       pullPos q pos (z.1,s)=γ (pullPos q pos (z.2,t))}
  change (μ.prod μ) V≤_
  rw [←actual_pair_image_mass q hq hMass V]
  apply measure_mono
  rintro _ ⟨⟨u,v⟩,hu,rfl⟩
  exact ⟨⟨u,hu.1,rfl⟩,⟨v,hu.2.1,rfl⟩,hu.2.2⟩

end GeneralMultibrot.PrimitiveActualGradientTransport

end

section
/- Exact unbuilt source PrimitiveActualLiteralGradient.lean SHA256 2fa443dc7cc2f93b154b231aa1ac5e7c6f3e37536bc7f9e0ff138346c0b93b3b; original archived. -/
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.PrimitiveFiniteFlowCoarea
open GeneralMultibrot.PrimitiveActualGradientCoarea
open GeneralMultibrot.ActualPrimitiveFiniteLiftFlow
namespace GeneralMultibrot.PrimitiveActualLiteralGradient
set_option maxHeartbeats 1900000
variable {S:Type}[TopologicalSpace S][PolishSpace S][MeasurableSpace S][BorelSpace S]
variable {m:ℕ}{U:Set ((Fin m×ℝ)×ℝ)}(hU:MeasurableSet U)
variable (L:U→S)(hL:Measurable L)(hInj:Injective L)(z₀:S)
variable (X:Fin m→ℝ)(q:Fin m→ℂ→ℂ)
variable (H:ℂ→ℂ)(hH:Differentiable ℂ H)
variable {G F:S→ℂ}(hG:Continuous G)(hF:Continuous F)
variable (hComp:∀z,G z=H (F z))(hReg:∀z:S,deriv H (F z)≠0)
variable (hLoc:∀z:S,∃N∈𝓝 z,InjOn G N)
variable {AS:Measure S}(hA:∀B,MeasurableSet B→AS B=∫⁻ z,((B∩G⁻¹'{z}).encard:ℝ≥0∞))
variable (hq:∀i,DifferentiableOn ℂ (q i) (Bx (X i)))
variable (hqI:∀i,InjOn (q i) (Bx (X i)))
variable (hBox:∀v∈U,coord v∈Bx (X v.1.1))
variable (hOrig:∀v:U,F (L v)=q v.val.1.1 (coord v.val))

def rowDom (U:Set ((Fin m×ℝ)×ℝ))(ℓ:Fin m×ℝ):Set ℝ:={y|(ℓ,y)∈U}
def inverseCoord : S→ℂ:=Function.extend L (fun z=>coord z.val) (fun _=>0)

include hInj in
theorem inverse_at (i:Fin m)(x y:ℝ)(hy:y∈rowDom U (i,x)):
    inverseCoord L (pos L z₀ ((i,x),y))=(x:ℂ)+(y:ℂ)*I:=by
  change ((i,x),y)∈U at hy
  rw [pos,dif_pos hy]
  exact hInj.extend_apply _ _ ⟨((i,x),y),hy⟩

include hInj in
theorem literal_pos_inj:InjOn (pos L z₀) U:=by
  intro z hz w hw he
  rw [pos,dif_pos hz,pos,dif_pos hw] at he
  exact congrArg Subtype.val (hInj he)

include hBox in
theorem literal_box (i:Fin m)(x y:ℝ)(hy:y∈rowDom U (i,x)):
    x∈Ioo 0 (X i)∧y∈Ioo 0 1:=by
  have he:=hBox ((i,x),y) hy
  change (coord ((i,x),y)).re∈Ioo 0 (X i)∧(coord ((i,x),y)).im∈Ioo 0 1 at he
  simpa [coord] using he

include hOrig in
theorem literal_orig (i:Fin m)(x y:ℝ)(hy:y∈rowDom U (i,x)):
    F (pos L z₀ ((i,x),y))=q i ((x:ℂ)+(y:ℂ)*I):=by
  change ((i,x),y)∈U at hy
  rw [pos,dif_pos hy]
  exact hOrig ⟨((i,x),y),hy⟩

include hLoc in
theorem local_open_inj : ∀z:S,∃N:Set S,IsOpen N∧z∈N∧InjOn G N:=by
  intro z
  obtain ⟨N,hN,hI⟩:=hLoc z
  obtain ⟨V,hV,hVo,hz⟩:=mem_nhds_iff.1 hN
  exact ⟨V,hVo,hz,hI.mono hV⟩

def literalGrad (K:Set (Fin m×ℝ)):S→ℝ≥0∞:=
  grad (H:=H) (pos:=pos L z₀) (dom:=rowDom U) q (inverseCoord L) K

include hU hL hInj hH hG hF hComp hReg hLoc hA hq hqI hBox hOrig in
theorem actual_literal_gradient_energy (K:Set (Fin m×ℝ))(hK:MeasurableSet K):
    Measurable (literalGrad L z₀ q H K)∧
      ∫⁻z,literalGrad L z₀ q H K z^2 ∂AS≤(lm X) K:=by
  exact actual_gradient_energy X hG hF hH hComp hReg (local_open_inj hLoc) hA q hq hqI
    (pos_measurable hU L hL z₀) (show MeasurableSet {v:((Fin m×ℝ)×ℝ)|v.2∈rowDom U v.1} from hU)
    (literal_pos_inj L hInj z₀) (inverseCoord L) (inverse_at L hInj z₀)
    (literal_box X hBox) (literal_orig L z₀ q hOrig) K hK

include hU hL hInj hH hG hF hComp hReg hLoc hA hq hqI hBox hOrig in
theorem actual_literal_crossing (K K':Set (Fin m×ℝ))(hK:MeasurableSet K)(hK':MeasurableSet K')
    (γ:S≃ₜS)(hγ:∀z,G (γ z)=G z):
    ((lm X).prod (lm X)) (actualCrossingSet (pos L z₀) (rowDom U) γ.toMeasurableEquiv K K')≤
      ∫⁻z,literalGrad L z₀ q H K z*literalGrad L z₀ q H K' (γ.symm z) ∂AS:=by
  exact actual_crossing_coarea X hG hF hH hComp hReg (local_open_inj hLoc) hA q hq hqI
    (pos_measurable hU L hL z₀) (show MeasurableSet {v:((Fin m×ℝ)×ℝ)|v.2∈rowDom U v.1} from hU)
    (literal_pos_inj L hInj z₀) (inverseCoord L) (inverse_at L hInj z₀)
    (literal_box X hBox) (literal_orig L z₀ q hOrig) K K' hK hK' γ hγ

end GeneralMultibrot.PrimitiveActualLiteralGradient

end

section
/- Exact unbuilt source ActualPrimitiveMeasuredGradient.lean SHA256 ec4ba5fecea9412d1dc6f60a8ca21249b676e425cf3886a9e0611950dbfdef87; original archived. -/
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePreparedSource GeneralMultibrot.ActualPrimitivePreparedPrefixLift
open GeneralMultibrot.ActualPrimitiveIndexedLift GeneralMultibrot.ActualPrimitiveMeasuredFlow
open GeneralMultibrot.ActualPrimitiveMeasuredInclusion GeneralMultibrot.ActualPrimitiveCertifiedMeasuredSource
open GeneralMultibrot.PrimitiveActualRegularCover GeneralMultibrot.PrimitiveActualMarkedTower
open GeneralMultibrot.PrimitiveCountablePhysicalCoverCharts GeneralMultibrot.PrimitiveIndexedLiftField
open GeneralMultibrot.ActualPrimitiveFiniteLiftFlow GeneralMultibrot.ActualPrimitiveLiftFlowMeasureTransport
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.PrimitiveActualLiteralGradient GeneralMultibrot.PrimitiveActualGradientTransport
open GeneralMultibrot.PrimitiveFiniteFlowCoarea
namespace GeneralMultibrot.ActualPrimitiveMeasuredGradient
set_option maxHeartbeats 4000000
set_option Elab.async false
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {w Wout Cerr:ℝ}{A:Arcs p 1 w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:Prepared (τ:=τ) (c:=c) hd C H D A b hneq)
local instance : MeasurableSpace Q.W.data.Leaf := Q.W.data.mLeaf
local instance : StandardBorelSpace Q.W.data.Leaf := Q.W.borel
local instance : IsFiniteMeasure Q.W.data.μ := Q.W.data.finμ
variable {S:Type}[TopologicalSpace S][PolishSpace S][MeasurableSpace S][BorelSpace S]
variable {F:S→↥(regularSource (d:=d) c (τ*p) U)}{e:ℕ}(hF:IsCoveringMap F)
variable (T:ℕ→Chart F e)(hT:∀z:↥(regularSource (d:=d) c (τ*p) U),∃k,z∈(T k).U)
variable {G:S→ℂ}(hG:Continuous G)(hComp:∀z:S,G z=(criticalIter d c)^[τ*p] (F z).val)
variable (hLoc:∀z:S,∃N∈𝓝 z,InjOn G N)
variable {AS:Measure S}(hA:∀B,MeasurableSet B→AS B=∫⁻ y,((B∩G⁻¹'{y}).encard:ℝ≥0∞))
local notation "F₀"=>(criticalIter d c)^[τ*p]
local notation "L₀"=>Q.W.data.Leaf×Fin e
local notation "μ₀"=>Q.W.data.μ.prod (Measure.count:Measure (Fin e))
local notation "X₀"=>ActualPrimitiveMeasuredFlow.X (D:=D) (e:=e)

def repeatedOriginal (i:Fin (m*e)):ℂ→ℂ:=D.q (η (m:=m) (e:=e) i).1
theorem repeated_orig_hol(i:Fin (m*e)):DifferentiableOn ℂ (repeatedOriginal (D:=D) i)
    (GeneralMultibrot.FoliatedRectangleFlow.Bx (X₀ i)):=D.rect.hol _
theorem repeated_orig_inj(i:Fin (m*e)):InjOn (repeatedOriginal (D:=D) i)
    (GeneralMultibrot.FoliatedRectangleFlow.Bx (X₀ i)):=D.rect.inj _

def physicalFactor (F:S→↥(regularSource (d:=d) c (τ*p) U)):S→ℂ:=fun z=>(F z).val

theorem actual_physical_orig (z:sweptDom (e:=e) Q):
    physicalFactor (d:=d) (p:=p) (τ:=τ) (c:=c) (U:=U) F
      (ActualPrimitiveMeasuredFlow.lift Q hF T hT z)=
      repeatedOriginal (D:=D) z.val.1.1 (coord z.val):=by
  change (F (actualField (d:=d) (p:=p) (τ:=τ) (c:=c) (U:=U) Q hF T hT ⟨split (m:=m) (e:=e) z.val,z.property⟩)).val=_
  rw [actual_field_projection]
  rfl

theorem actual_factor_regular (hdeg:2≤d)(z:S):deriv F₀ (physicalFactor (d:=d) (p:=p) (τ:=τ) (c:=c) (U:=U) F z)≠0:=
  LittleCycleDynamics.iterate_deriv_ne_zero hdeg c (τ*p) (F z).property.2

theorem actual_transverse_embed:MeasurableEmbedding (transverseCoord (e:=e) Q):=
  (transverse_coord_measurable (e:=e) Q).measurableEmbedding (transverse_coord_inj (e:=e) Q)

theorem actual_transverse_exact:
    Measure.map (transverseCoord (e:=e) Q) μ₀=
      (lm X₀).restrict (range (transverseCoord (e:=e) Q)):=
  actual_up_coord_mass_exact D.X (η (m:=m) (e:=e))
    (actual_good_horizontal_mass D.rect.nonneg Q.W.J₀ Q.W.Ebad Q.W.Em Q.W.En).1
    Q.W.coord Q.W.coord_meas Q.W.μ_coord

theorem actual_lm_finite : IsFiniteMeasure (lm (ActualPrimitiveMeasuredFlow.X (D:=D) (e:=e))):=inferInstance

/-- Actual gradient on precisely the swept positions of the selected
original leaf labels; all factors in its density are physical
holomorphic chart derivatives. -/
def ugrad (z₀:S)(L:Set L₀):S→ℝ≥0∞:=
  literalGrad (ActualPrimitiveMeasuredFlow.lift Q hF T hT) z₀
    (repeatedOriginal (D:=D) (e:=e)) F₀ (transverseCoord (e:=e) Q '' L)

include hG hComp hLoc hA in
theorem actual_ugrad_energy (z₀:S)(L:Set L₀)(hL:MeasurableSet L):
    Measurable (ugrad Q hF T hT z₀ L)∧
    ∫⁻z,(ugrad Q hF T hT z₀ L z)^2 ∂AS≤μ₀ L:=by
  have hImg:MeasurableSet (transverseCoord (e:=e) Q '' L):=(actual_transverse_embed Q).measurableSet_image.2 hL
  have hP:=actual_literal_gradient_energy (swept_domain_measurable (e:=e) Q)
    (ActualPrimitiveMeasuredFlow.lift Q hF T hT) (ActualPrimitiveMeasuredFlow.lift_measurable Q hF T hT)
    (ActualPrimitiveMeasuredFlow.lift_injective Q hF T hT) z₀ X₀
    (repeatedOriginal (D:=D) (e:=e)) F₀ (LittleCycleDynamics.iterate_holo d c (τ*p))
    hG (continuous_subtype_val.comp hF.continuous) hComp (actual_factor_regular (p:=p) (τ:=τ) (d:=d) (c:=c) hd (F:=F))
    hLoc hA (repeated_orig_hol (D:=D) (e:=e)) (repeated_orig_inj (D:=D) (e:=e)) (box Q)
    (actual_physical_orig Q hF T hT) (transverseCoord (e:=e) Q '' L) hImg
  have hM:=actual_image_mass (transverseCoord (e:=e) Q) (actual_transverse_embed Q) (actual_transverse_exact Q) L
  exact ⟨hP.1,hP.2.trans_eq hM⟩

include hG hComp hLoc hA in
theorem actual_ugrad_coarea (z₀:S)(L L':Set L₀)(hL:MeasurableSet L)(hL':MeasurableSet L')
    (γ:S≃ₜS)(hγ:∀z,G (γ z)=G z):
    (Measure.prod μ₀ μ₀) {z | z.1∈L∧z.2∈L'∧∃t∈udom Q z.1,∃t'∈udom Q z.2,
      (uflow Q hF T hT hG hComp hLoc hA z₀).pos (z.1,t)=γ ((uflow Q hF T hT hG hComp hLoc hA z₀).pos (z.2,t'))}≤
    ∫⁻z,ugrad Q hF T hT z₀ L z*ugrad Q hF T hT z₀ L' (γ.symm z) ∂AS:=by
  let qC:=transverseCoord (e:=e) Q
  letI : IsFiniteMeasure (lm X₀):=actual_lm_finite (D:=D) (e:=e)
  have hImg:MeasurableSet (qC '' L):=(actual_transverse_embed Q).measurableSet_image.2 hL
  have hImg':MeasurableSet (qC '' L'):=(actual_transverse_embed Q).measurableSet_image.2 hL'
  let pos₀:=ActualPrimitiveFiniteLiftFlow.pos (ActualPrimitiveMeasuredFlow.lift Q hF T hT) z₀
  let dom₀:=rowDom (sweptDom (e:=e) Q)
  have hOuter:=actual_pull_crossing_le qC (actual_transverse_embed Q) (actual_transverse_exact Q) pos₀ dom₀ γ.toMeasurableEquiv L L'
  have hEnergy:=actual_literal_crossing (swept_domain_measurable (e:=e) Q)
    (ActualPrimitiveMeasuredFlow.lift Q hF T hT) (ActualPrimitiveMeasuredFlow.lift_measurable Q hF T hT)
    (ActualPrimitiveMeasuredFlow.lift_injective Q hF T hT) z₀ X₀
    (repeatedOriginal (D:=D) (e:=e)) F₀ (LittleCycleDynamics.iterate_holo d c (τ*p))
    hG (continuous_subtype_val.comp hF.continuous) hComp (actual_factor_regular (p:=p) (τ:=τ) (d:=d) (c:=c) hd (F:=F))
    hLoc hA (repeated_orig_hol (D:=D) (e:=e)) (repeated_orig_inj (D:=D) (e:=e)) (box Q)
    (actual_physical_orig Q hF T hT) (qC '' L) (qC '' L') hImg hImg' γ hγ
  exact hOuter.trans hEnergy
end GeneralMultibrot.ActualPrimitiveMeasuredGradient

end
