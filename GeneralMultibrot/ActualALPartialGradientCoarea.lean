/- Recovery reconstruction: actual local inverse charts on all
partial regular leaves yield the full measured energy and crossing
coarea, with no holomorphic extension outside the true source. -/
module
public import GeneralMultibrot.ActualALPartialGradient
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.PrimitiveFiniteFlowCoarea
open GeneralMultibrot.PrimitiveCoverCoarea GeneralMultibrot.PrimitivePhysicalCoordinatePatch
open GeneralMultibrot.PrimitiveActualGradientCoarea GeneralMultibrot.ActualALPartialGradient
namespace GeneralMultibrot.ActualALPartialGradientCoarea
set_option maxHeartbeats 2300000
variable {S:Type}[TopologicalSpace S][PolishSpace S][MeasurableSpace S][BorelSpace S]
variable {m:ℕ}(X:Fin m→ℝ)
variable {G F:S→ℂ}(hG:Continuous G)(hF:Continuous F)
variable {H:ℂ→ℂ}{W:Set ℂ}(hWo:IsOpen W)(hH:DifferentiableOn ℂ H W)
variable (hComp:∀z,G z=H (F z))
variable (hReg:∀z:S,deriv H (F z)≠0)
variable (hLocal:∀z:S,∃N:Set S,IsOpen N∧z∈N∧InjOn G N)
variable {AS:Measure S}(hA:∀B,MeasurableSet B→AS B=∫⁻ z,((B∩G⁻¹'{z}).encard:ℝ≥0∞))
variable (q:Fin m→ℂ→ℂ)(B:Fin m→Set ℂ)
variable (hB:∀i,IsOpen (B i))(hq:∀i,DifferentiableOn ℂ (q i) (B i))
variable (hqI:∀i,InjOn (q i) (B i))(hQW:∀i,MapsTo (q i) (B i) W)
variable {pos:((Fin m×ℝ)×ℝ)→S}{dom:Fin m×ℝ→Set ℝ}
variable (hpos:Measurable pos)(hdom:MeasurableSet {z:((Fin m×ℝ)×ℝ)|z.2∈dom z.1})
variable (hinj:InjOn pos {z:((Fin m×ℝ)×ℝ)|z.2∈dom z.1})
variable (u:S→ℂ)
variable (hInv:∀i x y,y∈dom (i,x)→u (pos ((i,x),y))=(x:ℂ)+y*I)
variable (hBox:∀i x y,y∈dom (i,x)→x∈Ioo 0 (X i)∧y∈Ioo 0 1)
variable (hGood:∀i x y,y∈dom (i,x)→(x:ℂ)+y*I∈B i)
variable (hOrig:∀i x y,y∈dom (i,x)→F (pos ((i,x),y))=q i ((x:ℂ)+y*I))

include hInv hGood hOrig in
theorem actual_partial_coordinate_on (L:Set (Fin m×ℝ))(i:Fin m)(z:S)(hz:z∈swept pos dom L i):
    u z∈B i∧q i (u z)=F z:=by
  obtain ⟨⟨⟨j,x⟩,y⟩,⟨hL,he,hy⟩,rfl⟩:=hz
  change j=i at he
  subst j
  rw [hInv _ _ _ hy,hOrig _ _ _ hy]
  exact ⟨hGood i x y hy,rfl⟩

include hG hF hWo hH hComp hReg hLocal hB hq hqI hQW hInv hGood hOrig in
theorem actual_partial_single (L:Set (Fin m×ℝ))(i:Fin m)(z:swept pos dom L i):
    Nonempty (Single (G:=G) (swept pos dom L i) u (gradient (q i) H (swept pos dom L i) u) z.val):=
  actual_partial_single_coordinate hF hG (hB i) (hq i) (hqI i) hWo hH (hQW i) hComp
    (actual_partial_coordinate_on q B u hInv hGood hOrig L i) (fun z _=>hReg z) z.property hLocal

include hG hF hWo hH hComp hReg hLocal hA hB hq hqI hQW hpos hdom hinj hInv hBox hGood hOrig in
theorem actual_partial_gradient_energy (L:Set (Fin m×ℝ))(hL:MeasurableSet L):
    Measurable (grad (H:=H) (pos:=pos) (dom:=dom) q u L)∧∫⁻z,(grad (H:=H) (pos:=pos) (dom:=dom) q u L z)^2 ∂AS≤(lm X) L:=by
  have hExist(i:Fin m):∃P:Patches (G:=G) (swept pos dom L i) u ((swept pos dom L i).indicator (grad (H:=H) (pos:=pos) (dom:=dom) q u L)),
      (∀n,InjOn (P.one n) (P.op n))∧
      ∀n z,z∈P.op n→‖fderiv ℝ (P.one n) z‖^2≤(1:ℝ)*|(fderiv ℝ (P.one n) z).det|:=by
    rw [gradient_indicator (H:=H) (pos:=pos) (dom:=dom) q hinj (u:=u) L i]
    exact actual_single_patches hG (swept_meas hpos hdom hinj hL i)
      (actual_partial_single hG hF hWo hH hComp hReg hLocal q B hB hq hqI hQW u hInv hGood hOrig L i)
  choose P hPi hPj using hExist
  have he:=actual_finite_gradient_energy X hG hA hpos hdom hinj L hL (fun _=>u)
    hInv hBox (grad (H:=H) (pos:=pos) (dom:=dom) q u L) (fun z hz=>gradient_off_all (H:=H) (pos:=pos) (dom:=dom) q u L hz)
    (κ:=1) zero_le_one P hPi hPj
  simpa using he

include hG hF hWo hH hComp hReg hLocal hA hB hq hqI hQW hpos hdom hinj hInv hBox hGood hOrig in
theorem actual_partial_crossing_coarea (L L':Set (Fin m×ℝ))(hL:MeasurableSet L)(hL':MeasurableSet L')
    (γ:S≃ₜ S)(hγ:∀z,G (γ z)=G z):
    ((lm X).prod (lm X)) (actualCrossingSet pos dom γ.toMeasurableEquiv L L')≤
      ∫⁻z,grad (H:=H) (pos:=pos) (dom:=dom) q u L z*grad (H:=H) (pos:=pos) (dom:=dom) q u L' (γ.symm z) ∂AS:=by
  let g:=γ.toMeasurableEquiv
  have hInvG(z:S):G (γ.symm z)=G z:=by rw [←hγ (γ.symm z),γ.apply_symm_apply]
  refine actual_deck_crossing_coarea X hG hA hpos hdom hinj g L L' hL hL'
    (fun _=>u) hInv (grad (H:=H) (pos:=pos) (dom:=dom) q u L) (grad (H:=H) (pos:=pos) (dom:=dom) q u L') ?_
  intro i j z
  let E:=swept pos dom L i
  let E':=γ '' swept pos dom L' j
  let A:Single (G:=G) E u (gradient (q i) H E u) z.val:=
    (actual_partial_single hG hF hWo hH hComp hReg hLocal q B hB hq hqI hQW u hInv hGood hOrig L i ⟨z.val,z.property.1⟩).some
  have hCoord:∀y∈E',(u∘γ.symm) y∈B j∧q j ((u∘γ.symm) y)=(F∘γ.symm) y:=by
    rintro _ ⟨y,hy,rfl⟩
    simp only [comp_apply,γ.symm_apply_apply]
    exact actual_partial_coordinate_on q B u hInv hGood hOrig L' j y hy
  have hComp':∀y,G y=H ((F∘γ.symm) y):=fun y=>(hInvG y).symm.trans (hComp (γ.symm y))
  have hReg':∀y∈E',deriv H ((F∘γ.symm) y)≠0:=fun y _=>hReg (γ.symm y)
  let B:Single (G:=G) E' (u∘γ.symm) (gradient (q j) H E' (u∘γ.symm)) z.val:=
    (actual_partial_single_coordinate (hF.comp γ.symm.continuous) hG (hB j) (hq j) (hqI j) hWo hH (hQW j) hComp'
      hCoord hReg' z.property.2 hLocal).some
  let K:=A.pair B
  refine ⟨{
    source := K.source
    target := K.target
    one := K.one
    two := K.two
    source_open := K.source_open
    mem_source := K.mem_source
    inj := K.inj
    target_open := K.target_open
    maps := K.maps
    d₁ := K.d₁
    d₂ := K.d₂
    actual₁ := K.actual₁
    actual₂ := K.actual₂
    grad₁ := ?_
    grad₂ := ?_ }⟩
  · intro y hy
    rw [gradient_on_swept (H:=H) (pos:=pos) (dom:=dom) q hinj (u:=u) L i hy.2.1]
    exact K.grad₁ y hy
  · intro y hy
    have hY:γ.symm y∈swept pos dom L' j:=by
      obtain ⟨x,hx,he⟩:=hy.2.2
      rw [←he]
      change γ.symm (γ x)∈swept pos dom L' j
      rwa [γ.symm_apply_apply]
    change grad (H:=H) (pos:=pos) (dom:=dom) q u L' (γ.symm y)=_
    rw [gradient_on_swept (H:=H) (pos:=pos) (dom:=dom) q hinj (u:=u) L' j hY]
    have he:gradient (q j) H (swept pos dom L' j) u (γ.symm y)=gradient (q j) H E' (u∘γ.symm) y:=by
      have hYE':y∈E':=hy.2.2
      rw [gradient,gradient,indicator_of_mem hY,indicator_of_mem hYE']
      rfl
    rw [he]
    exact K.grad₂ y hy
end GeneralMultibrot.ActualALPartialGradientCoarea
