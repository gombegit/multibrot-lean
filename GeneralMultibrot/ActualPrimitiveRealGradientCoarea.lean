/- Actual finite real QR coarea and transverse gradient on the
literal regular cover. Source-only until generic coarea cone restores. -/
module
public import GeneralMultibrot.ActualPrimitiveRealCoordinatePatches
public import GeneralMultibrot.ActualPrimitivePseudoFiniteFlowCoarea
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.ActualPrimitivePseudoFiniteFlowCoarea
open GeneralMultibrot.ActualPrimitivePseudoCoverCoarea GeneralMultibrot.ActualPrimitiveRealPhysicalCoordinatePatch
open GeneralMultibrot.ActualPrimitiveRealCoordinatePatches GeneralMultibrot.ActualPrimitivePseudoQR
namespace GeneralMultibrot.ActualPrimitiveRealGradientCoarea
set_option maxHeartbeats 2300000
variable {S:Type}[TopologicalSpace S][PolishSpace S][MeasurableSpace S][BorelSpace S]
variable {m:ℕ}(X:Fin m→ℝ)
variable {G F:S→ℂ}(hG:Continuous G)(hF:Continuous F)
variable {H:ℂ→ℂ}{V:Set ℂ}{κ:ℝ}
variable (hκ:0<κ)(hV:IsOpen V)(hH:ContDiffOn ℝ 1 H V)(hComp:∀z,G z=H (F z))
variable (hReg:∀z∈V,∃A:ℂ≃L[ℝ]ℂ,HasFDerivAt H (A:ℂ→L[ℝ]ℂ) z∧QR κ (A:ℂ→L[ℝ]ℂ))
variable (hFV:∀z:S,F z∈V)
variable (hLocal:∀z:S,∃N:Set S,IsOpen N∧z∈N∧InjOn G N)
variable {AS:Measure S}(hA:∀B,MeasurableSet B→AS B=∫⁻ z,((B∩G⁻¹'{z}).encard:ℝ≥0∞))
variable (q:Fin m→ℂ→ℂ)(hq:∀i,DifferentiableOn ℂ (q i) (Bx (X i)))
variable (hqI:∀i,InjOn (q i) (Bx (X i)))
variable {pos:((Fin m×ℝ)×ℝ)→S}{dom:Fin m×ℝ→Set ℝ}
variable (hpos:Measurable pos)(hdom:MeasurableSet {z:((Fin m×ℝ)×ℝ)|z.2∈dom z.1})
variable (hinj:InjOn pos {z:((Fin m×ℝ)×ℝ)|z.2∈dom z.1})
variable (u:S→ℂ)
variable (hInv:∀i x y,y∈dom (i,x)→u (pos ((i,x),y))=(x:ℂ)+y*I)
variable (hBox:∀i x y,y∈dom (i,x)→x∈Ioo 0 (X i)∧y∈Ioo 0 1)
variable (hOrig:∀i x y,y∈dom (i,x)→F (pos ((i,x),y))=q i ((x:ℂ)+y*I))

def grad (L:Set (Fin m×ℝ))(z:S):ℝ≥0∞:=∑'i:Fin m,gradient (q i) H (swept pos dom L i) u z

include hinj in
theorem gradient_on_swept (L:Set (Fin m×ℝ))(i:Fin m){z:S}(hz:z∈swept pos dom L i):
    grad (H:=H) (pos:=pos) (dom:=dom) q u L z=gradient (q i) H (swept pos dom L i) u z:=by
  unfold grad
  rw [tsum_eq_single i]
  intro j hj
  have hn:z∉swept pos dom L j:=fun h=>disjoint_left.1 (swept_disj hinj L hj) h hz
  exact indicator_of_notMem hn _

theorem gradient_off_all (L:Set (Fin m×ℝ)){z:S}(hz:z∉⋃i,swept pos dom L i):
    grad (H:=H) (pos:=pos) (dom:=dom) q u L z=0:=by
  unfold grad
  have h0:∀i:Fin m,gradient (q i) H (swept pos dom L i) u z=0:=fun i=>
    indicator_of_notMem (fun h=>hz (mem_iUnion.2 ⟨i,h⟩)) _
  simp [h0]

include hInv hBox hOrig in
theorem actual_coordinate_on (L:Set (Fin m×ℝ))(i:Fin m)(z:S)(hz:z∈swept pos dom L i):
    u z∈Bx (X i)∧q i (u z)=F z:=by
  obtain ⟨⟨⟨j,x⟩,y⟩,⟨hL,he,hy⟩,rfl⟩:=hz
  change j=i at he
  subst j
  rw [hInv _ _ _ hy,hOrig _ _ _ hy]
  exact ⟨by
    have hb:=hBox i x y hy
    exact ⟨by simpa using hb.1,by simpa using hb.2⟩,rfl⟩

include hG hF hκ hV hH hComp hReg hFV hLocal hq hqI hInv hBox hOrig in
theorem actual_single (L:Set (Fin m×ℝ))(i:Fin m)(z:swept pos dom L i):
    Nonempty (Single (G:=G) (κ:=κ) (swept pos dom L i) u (gradient (q i) H (swept pos dom L i) u) z.val):=
  actual_real_single_coordinate hF hG (isOpen_Bx _) (hq i) (hqI i) hV hH hReg hκ hComp
    (actual_coordinate_on X q u hInv hBox hOrig L i) (fun z _=>hFV z) z.property hLocal

include hinj in
theorem gradient_indicator (L:Set (Fin m×ℝ))(i:Fin m):
    (swept pos dom L i).indicator (grad (H:=H) (pos:=pos) (dom:=dom) q u L)=gradient (q i) H (swept pos dom L i) u:=by
  funext z
  by_cases hz:z∈swept pos dom L i
  · rw [indicator_of_mem hz,gradient_on_swept (H:=H) (pos:=pos) (dom:=dom) q hinj (u:=u) L i hz]
  · rw [indicator_of_notMem hz,gradient,indicator_of_notMem hz]

include hG hF hκ hV hH hComp hReg hFV hLocal hA hq hqI hpos hdom hinj hInv hBox hOrig in
theorem actual_gradient_energy (L:Set (Fin m×ℝ))(hL:MeasurableSet L):
    Measurable (grad (H:=H) (pos:=pos) (dom:=dom) q u L)∧∫⁻z,(grad (H:=H) (pos:=pos) (dom:=dom) q u L z)^2 ∂AS≤ENNReal.ofReal κ*(lm X) L:=by
  have hExist(i:Fin m):∃P:Patches (G:=G) (swept pos dom L i) u ((swept pos dom L i).indicator (grad (H:=H) (pos:=pos) (dom:=dom) q u L)),
      (∀n,InjOn (P.one n) (P.op n))∧
      ∀n z,z∈P.op n→‖fderiv ℝ (P.one n) z‖^2≤κ*|(fderiv ℝ (P.one n) z).det|:=by
    rw [gradient_indicator (H:=H) (pos:=pos) (dom:=dom) q hinj (u:=u) L i]
    exact actual_single_patches hκ.le hG (swept_meas hpos hdom hinj hL i)
      (actual_single X hG hF hκ hV hH hComp hReg hFV hLocal q hq hqI u hInv hBox hOrig L i)
  choose P hPi hPj using hExist
  have he:=actual_finite_gradient_energy X hG hA hpos hdom hinj L hL (fun _=>u)
    hInv hBox (grad (H:=H) (pos:=pos) (dom:=dom) q u L) (fun z hz=>gradient_off_all (H:=H) (pos:=pos) (dom:=dom) q u L hz)
    (κ:=κ) hκ.le P hPi hPj
  simpa using he

include hG hF hκ hV hH hComp hReg hFV hLocal hA hq hqI hpos hdom hinj hInv hBox hOrig in
theorem actual_crossing_coarea (L L':Set (Fin m×ℝ))(hL:MeasurableSet L)(hL':MeasurableSet L')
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
  let A:Single (G:=G) (κ:=κ) E u (gradient (q i) H E u) z.val:=
    (actual_single X hG hF hκ hV hH hComp hReg hFV hLocal q hq hqI u hInv hBox hOrig L i ⟨z.val,z.property.1⟩).some
  have hCoord:∀y∈E',(u∘γ.symm) y∈Bx (X j)∧q j ((u∘γ.symm) y)=(F∘γ.symm) y:=by
    rintro _ ⟨y,hy,rfl⟩
    simp only [comp_apply,γ.symm_apply_apply]
    exact actual_coordinate_on X q u hInv hBox hOrig L' j y hy
  have hComp':∀y,G y=H ((F∘γ.symm) y):=fun y=>(hInvG y).symm.trans (hComp (γ.symm y))
  have hFV':∀y∈E',(F∘γ.symm) y∈V:=fun y _=>hFV (γ.symm y)
  let B:Single (G:=G) (κ:=κ) E' (u∘γ.symm) (gradient (q j) H E' (u∘γ.symm)) z.val:=
    (actual_real_single_coordinate (hF.comp γ.symm.continuous) hG (isOpen_Bx _) (hq j) (hqI j) hV hH hReg hκ hComp'
      hCoord hFV' z.property.2 hLocal).some
  let K:=ActualPrimitiveRealCoordinatePatches.Single.pair A B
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
end GeneralMultibrot.ActualPrimitiveRealGradientCoarea
