/- Consolidated previously unbuilt actual primitive components; original exact private sources SHA-archived. -/
module
public import GeneralMultibrot.PrimitiveCoverCoarea
public import GeneralMultibrot.CanonicalActualPartialLiftFlow
public import GeneralMultibrot.UnboundedFiniteOrbitArea
public import GeneralMultibrot.PrimitiveFiniteFlowCoarea
@[expose] public section
section
/- Source draft PrimitivePhysicalCoordinatePatch.lean SHA256 3086358bc65bd1fb67bc3dbdc8b587b06cc59b68b05bf60a74d569629d026428; exact archived body. -/
/- Exact inverse coordinates on actual overlapping projected
holomorphic rectangles.  The factor and projection are genuine
continuous maps, the original rectangles holomorphic and injective.
A second inverse coordinate for a deck-translated rectangle comes
from the same construction with the factor composed with the deck
inverse.  No coarea or integrated gradient estimate is assumed. -/
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot.PrimitiveCoverCoarea
open GeneralMultibrot.UnboundedPLYLin (exists_local_inverse)
namespace GeneralMultibrot.PrimitivePhysicalCoordinatePatch
set_option maxHeartbeats 1800000
variable {S:Type}[TopologicalSpace S]{G:S→ℂ}

structure Single (E:Set S)(u:S→ℂ)(gu:S→ℝ≥0∞)(x:S) where
  source:Set S
  target:Set ℂ
  one:ℂ→ℂ
  source_open:IsOpen source
  mem_source:x∈source
  inj:InjOn G source
  target_open:IsOpen target
  maps:MapsTo G source target
  hol:DifferentiableOn ℂ one target
  one_inj:InjOn one target
  actual:∀y∈source∩E,u y=one (G y)
  grad:∀y∈source∩E,gu y=ENNReal.ofReal ‖fderiv ℝ one (G y)‖

/-- The literal inverse-coordinate gradient is the reciprocal
of the genuine projected holomorphic derivative. -/
def gradient (q H:ℂ→ℂ)(E:Set S)(u:S→ℂ):S→ℝ≥0∞:=
  E.indicator (fun z=>ENNReal.ofReal (‖deriv (H∘q) (u z)‖⁻¹))

variable {F:S→ℂ}(hF:Continuous F)(hG:Continuous G)
variable {q H:ℂ→ℂ}{B:Set ℂ}(hB:IsOpen B)(hq:DifferentiableOn ℂ q B)(hqI:InjOn q B)
variable (hH:Differentiable ℂ H)(hComp:∀z,G z=H (F z))
variable {E:Set S}{u:S→ℂ}
variable (hu:∀z∈E,u z∈B∧q (u z)=F z)
variable (hReg:∀z∈E,deriv H (F z)≠0)

include hF hG hB hq hqI hH hComp hu hReg in
theorem actual_single_coordinate {x:S}(hx:x∈E)
    (hLocal:∀z:S,∃N:Set S,IsOpen N∧z∈N∧InjOn G N):
    Nonempty (Single (G:=G) E u (gradient q H E u) x):=by
  have hxB: u x∈B:=(hu x hx).1
  have hxq:q (u x)=F x:=(hu x hx).2
  have hqa:=hq.analyticOnNhd hB (u x) hxB
  have hqn:deriv q (u x)≠0:=TauCeti.deriv_ne_zero_of_injOn hq hB hqI hxB
  obtain ⟨r,hrA,hr0,_,_,hrR⟩:=exists_local_inverse hqa hxq hqa.differentiableAt.hasDerivAt hqn
  let f:=H∘q
  have hfA:AnalyticAt ℂ f (u x):=
    ((hH.differentiableOn.analyticOnNhd isOpen_univ) (q (u x)) (mem_univ _)).comp hqa
  have hfe:f (u x)=G x:=by change H (q (u x))=G x;rw [hxq,hComp]
  have hfn:deriv f (u x)≠0:=by
    have hh:deriv f (u x)=deriv H (q (u x))*deriv q (u x):=
      (hH (q (u x))).hasDerivAt.comp (u x) hqa.differentiableAt.hasDerivAt |>.deriv
    rw [hh,hxq]
    exact mul_ne_zero (hReg x hx) hqn
  obtain ⟨v,hvA,hv0,_,hvL,hvR⟩:=exists_local_inverse hfA hfe hfA.differentiableAt.hasDerivAt hfn
  have hvEv:∀ᶠ w in 𝓝 (G x),AnalyticAt ℂ v w∧v w∈B∧f (v w)=w:=by
    have hUb:v (G x)∈B:=by rw [hv0];exact hxB
    have hU:∀ᶠ w in 𝓝 (G x),v w∈B:=
      hvA.continuousAt.eventually_mem (hB.mem_nhds hUb)
    filter_upwards [hvA.eventually_analyticAt,hU,hvR] with w h1 h2 h3
    exact ⟨h1,h2,h3⟩
  obtain ⟨T,hTv,hTo,hTx⟩:=_root_.mem_nhds_iff.mp hvEv
  have hTana:∀w∈T,AnalyticAt ℂ v w:=fun w hw=>(hTv hw).1
  have hTB:∀w∈T,v w∈B:=fun w hw=>(hTv hw).2.1
  have hTinv:∀w∈T,f (v w)=w:=fun w hw=>(hTv hw).2.2
  have hrEv:∀ᶠ z in 𝓝 (F x),r z∈B∧q (r z)=z∧v (f (r z))=r z:=by
    have hrB0:r (F x)∈B:=by rw [hr0];exact hxB
    have hrB:∀ᶠ z in 𝓝 (F x),r z∈B:=
      hrA.continuousAt.eventually_mem (hB.mem_nhds hrB0)
    have hrC:Tendsto r (𝓝 (F x)) (𝓝 (u x)):=by rw [←hr0];exact hrA.continuousAt.tendsto
    have hrV:∀ᶠ z in 𝓝 (F x),v (f (r z))=r z:=hrC.eventually hvL
    filter_upwards [hrB,hrR,hrV] with z h1 h2 h3
    exact ⟨h1,h2,h3⟩
  obtain ⟨U,hUr,hUo,hUx⟩:=_root_.mem_nhds_iff.mp hrEv
  obtain ⟨N,hNo,hNx,hNi⟩:=hLocal x
  let V:=N∩F⁻¹' U∩G⁻¹' T
  have hVo:IsOpen V:=(hNo.inter (hUo.preimage hF)).inter (hTo.preimage hG)
  have hxV:x∈V:=⟨⟨hNx,hUx⟩,hTx⟩
  have hVc:∀y∈V∩E,u y=v (G y):=by
    intro y hy
    have hr:=hUr hy.1.1.2
    have huq:=hu y hy.2
    have he:u y=r (F y):=hqI huq.1 hr.1 (huq.2.trans hr.2.1.symm)
    have hv:f (r (F y))=G y:=by change H (q (r (F y)))=G y;rw [hr.2.1,hComp]
    calc
      u y=r (F y):=he
      _=v (f (r (F y))):=hr.2.2.symm
      _=v (G y):=congrArg v hv
  have hTdiff:DifferentiableOn ℂ v T:=fun w hw=>(hTana w hw).differentiableAt.differentiableWithinAt
  refine ⟨{
    source := V
    target := T
    one := v
    source_open := hVo
    mem_source := hxV
    inj := hNi.mono (fun _ hz=>hz.1.1)
    target_open := hTo
    maps := fun _ hz=>hz.2
    hol := hTdiff
    one_inj := ?_
    actual := hVc
    grad := ?_ }⟩
  · intro y hy z hz hv
    exact (hTinv y hy).symm.trans ((congrArg f hv).trans (hTinv z hz))
  · intro y hy
    have hyT:G y∈T:=hy.1.2
    have hV:=hVc y hy
    have he: f∘v=ᶠ[𝓝 (G y)] id:=by
      filter_upwards [hTo.mem_nhds hyT] with w hw
      exact hTinv w hw
    have hd:HasDerivAt f (deriv f (v (G y))) (v (G y)):=((hH _).comp _ (hq.differentiableAt (hB.mem_nhds (hTB _ hyT)))).hasDerivAt
    have hvd:HasDerivAt v (deriv v (G y)) (G y):=(hTana _ hyT).differentiableAt.hasDerivAt
    have hD:deriv f (v (G y))*deriv v (G y)=1:= by
      have hDer:HasDerivAt (f∘v) (deriv f (v (G y))*deriv v (G y)) (G y):=hd.comp _ hvd
      rw [←hDer.deriv,he.deriv_eq]
      simp
    have hn:deriv f (v (G y))≠0:=by intro hz;rw [hz,zero_mul] at hD;exact zero_ne_one hD
    have hvd':deriv v (G y)=(deriv f (v (G y)))⁻¹:=((mul_eq_one_iff_inv_eq₀ hn).1 hD).symm
    rw [gradient,indicator_of_mem hy.2,hV]
    have hNorm:‖fderiv ℝ v (G y)‖=‖deriv v (G y)‖:=by
      rw [(hvd.hasFDerivAt.restrictScalars ℝ).fderiv,ContinuousLinearMap.norm_restrictScalars,←hvd.hasFDerivAt.fderiv,←norm_deriv_eq_norm_fderiv]
    exact congrArg ENNReal.ofReal (by rw [hNorm,hvd',norm_inv])

/-- On a real overlap, the actual analytic coordinate charts can be
restricted to one common physical source and target. -/
def Single.pair {E E':Set S}{u v:S→ℂ}{gu gv:S→ℝ≥0∞}{x:S}
    (A:Single (G:=G) E u gu x)(B:Single (G:=G) E' v gv x):LocalPair (G:=G) (E∩E') u v gu gv x where
  source:=A.source∩B.source
  target:=A.target∩B.target
  one:=A.one
  two:=B.one
  source_open:=A.source_open.inter B.source_open
  mem_source:=⟨A.mem_source,B.mem_source⟩
  inj:=A.inj.mono inter_subset_left
  target_open:=A.target_open.inter B.target_open
  maps:=fun _ h=>⟨A.maps h.1,B.maps h.2⟩
  d₁:= (A.hol.restrictScalars ℝ).mono inter_subset_left
  d₂:= (B.hol.restrictScalars ℝ).mono inter_subset_right
  actual₁:=fun y h=>A.actual y ⟨h.1.1,h.2.1⟩
  actual₂:=fun y h=>B.actual y ⟨h.1.2,h.2.2⟩
  grad₁:=fun y h=>A.grad y ⟨h.1.1,h.2.1⟩
  grad₂:=fun y h=>B.grad y ⟨h.1.2,h.2.2⟩
section Countable
variable [PolishSpace S][MeasurableSpace S][BorelSpace S]
variable {E:Set S}{u:S→ℂ}{gu:S→ℝ≥0∞}

/-- Countable genuine holomorphic inverse charts yield the precise
measurable sheet partition for the gradient energy at κ=1. -/
theorem actual_single_patches (hGc:Continuous G)(hE:MeasurableSet E)
    (hLocal:∀x:E,Nonempty (Single (G:=G) E u gu x.val)):
    ∃P:Patches (G:=G) E u gu,
      (∀n,InjOn (P.one n) (P.op n))∧
      ∀n z,z∈P.op n→‖fderiv ℝ (P.one n) z‖^2≤(1:ℝ)*|(fderiv ℝ (P.one n) z).det|:=by
  rcases E.eq_empty_or_nonempty with hE0|hNE
  · subst E
    let P:Patches (G:=G) (∅:Set S) u gu:=
      {piece:=fun _=>∅,op:=fun _=>∅,one:=fun _ _=>0,
       meas:=fun _=>MeasurableSet.empty,
       im_meas:=fun _=>by simp,disj:=fun _ _ _=>by simp,
       union:=by simp,inj:=fun _=>injOn_empty _,
       open_chart:=fun _=>isOpen_empty,chart_sub:=fun _=>by simp,
       holo:=fun _=>by simp,actual:=fun _ x hx=>False.elim hx,
       grad_actual:=fun _ x hx=>False.elim hx}
    exact ⟨P,fun n=>injOn_empty _,fun n z hz=>False.elim hz⟩
  · letI:Nonempty E:=⟨⟨hNE.choose,hNE.choose_spec⟩⟩
    let U (x:E):=(hLocal x).some
    have hcover:E⊆⋃x:E,(U x).source:=fun x hx=>mem_iUnion.2 ⟨⟨x,hx⟩,(U ⟨x,hx⟩).mem_source⟩
    obtain ⟨f,hf⟩:=(HereditarilyLindelofSpace.isLindelof E).indexed_countable_subcover
      (fun x:E=>(U x).source) (fun x=>(U x).source_open) hcover
    let T (n:ℕ):=(U (f n)).source
    let A (n:ℕ):=disjointed T n∩E
    have hAU:⋃n,A n=E:=by
      dsimp [A]
      rw [←iUnion_inter,iUnion_disjointed]
      exact inter_eq_right.2 hf
    have hSub(n:ℕ):A n⊆(U (f n)).source∩E:=inter_subset_inter (disjointed_subset T n) Subset.rfl
    have hm(n:ℕ):MeasurableSet (A n):=(MeasurableSet.disjointed (fun n=>(U (f n)).source_open.measurableSet) n).inter hE
    have hi(n:ℕ):InjOn G (A n):=(U (f n)).inj.mono fun _ hz=>(hSub n hz).1
    let P:Patches (G:=G) E u gu:=
      {piece:=A,op:=fun n=>(U (f n)).target,one:=fun n=>(U (f n)).one,
       meas:=hm,im_meas:=fun n=>(hm n).image_of_continuousOn_injOn hGc.continuousOn (hi n),
       disj:=fun n j hne=>(disjoint_disjointed T hne).mono inter_subset_left inter_subset_left,
       union:=hAU,inj:=hi,open_chart:=fun n=>(U (f n)).target_open,
       chart_sub:=fun n z hz=>by obtain ⟨x,hx,rfl⟩:=hz;exact (U (f n)).maps (hSub n hx).1,
       holo:=fun n=>((U (f n)).hol.restrictScalars ℝ),
       actual:=fun n y hy=>(U (f n)).actual y (hSub n hy),
       grad_actual:=fun n y hy=>(U (f n)).grad y (hSub n hy)}
    refine ⟨P,fun n=>(U (f n)).one_inj,fun n z hz=>?_⟩
    have hJ:=GeneralMultibrot.CanonicalJointOpenLift.actual_holomorphic_metric_jacobian
      (U (f n)).target_open (U (f n)).hol hz
    rw [one_mul,hJ.1,abs_of_nonneg]
    rw [hJ.2];positivity
end Countable
end GeneralMultibrot.PrimitivePhysicalCoordinatePatch
end

section
/- Source draft PrimitiveActualGradientCoarea.lean SHA256 a8f2bca4e02f9697a9bd65d5345f17a9e2a0618b7674d13ee74d71f1e95dec37; exact archived body. -/
/- Genuine selected lifted-leaf gradient and intersecting-leaf
coarea, derived from actual holomorphic physical projection,
factor, and injective source rectangles.  The inequalities are
those required by retained Cover, with unit conformal distortion. -/
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.PrimitiveFiniteFlowCoarea
open GeneralMultibrot.PrimitiveCoverCoarea GeneralMultibrot.PrimitivePhysicalCoordinatePatch
namespace GeneralMultibrot.PrimitiveActualGradientCoarea
set_option maxHeartbeats 2300000
variable {S:Type}[TopologicalSpace S][PolishSpace S][MeasurableSpace S][BorelSpace S]
variable {m:ℕ}(X:Fin m→ℝ)
variable {G F:S→ℂ}(hG:Continuous G)(hF:Continuous F)
variable {H:ℂ→ℂ}(hH:Differentiable ℂ H)(hComp:∀z,G z=H (F z))
variable (hReg:∀z:S,deriv H (F z)≠0)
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
    exact GeneralMultibrot.CanonicalQuadCore.bx_pt hb.1 hb.2,rfl⟩

include hG hF hH hComp hReg hLocal hq hqI hInv hBox hOrig in
theorem actual_single (L:Set (Fin m×ℝ))(i:Fin m)(z:swept pos dom L i):
    Nonempty (Single (G:=G) (swept pos dom L i) u (gradient (q i) H (swept pos dom L i) u) z.val):=
  actual_single_coordinate hF hG (isOpen_Bx _) (hq i) (hqI i) hH hComp
    (actual_coordinate_on X q u hInv hBox hOrig L i) (fun z _=>hReg z) z.property hLocal

include hinj in
theorem gradient_indicator (L:Set (Fin m×ℝ))(i:Fin m):
    (swept pos dom L i).indicator (grad (H:=H) (pos:=pos) (dom:=dom) q u L)=gradient (q i) H (swept pos dom L i) u:=by
  funext z
  by_cases hz:z∈swept pos dom L i
  · rw [indicator_of_mem hz,gradient_on_swept (H:=H) (pos:=pos) (dom:=dom) q hinj (u:=u) L i hz]
  · rw [indicator_of_notMem hz,gradient,indicator_of_notMem hz]

include hG hF hH hComp hReg hLocal hA hq hqI hpos hdom hinj hInv hBox hOrig in
theorem actual_gradient_energy (L:Set (Fin m×ℝ))(hL:MeasurableSet L):
    Measurable (grad (H:=H) (pos:=pos) (dom:=dom) q u L)∧∫⁻z,(grad (H:=H) (pos:=pos) (dom:=dom) q u L z)^2 ∂AS≤(lm X) L:=by
  have hExist(i:Fin m):∃P:Patches (G:=G) (swept pos dom L i) u ((swept pos dom L i).indicator (grad (H:=H) (pos:=pos) (dom:=dom) q u L)),
      (∀n,InjOn (P.one n) (P.op n))∧
      ∀n z,z∈P.op n→‖fderiv ℝ (P.one n) z‖^2≤(1:ℝ)*|(fderiv ℝ (P.one n) z).det|:=by
    rw [gradient_indicator (H:=H) (pos:=pos) (dom:=dom) q hinj (u:=u) L i]
    exact actual_single_patches hG (swept_meas hpos hdom hinj hL i)
      (actual_single X hG hF hH hComp hReg hLocal q hq hqI u hInv hBox hOrig L i)
  choose P hPi hPj using hExist
  have he:=actual_finite_gradient_energy X hG hA hpos hdom hinj L hL (fun _=>u)
    hInv hBox (grad (H:=H) (pos:=pos) (dom:=dom) q u L) (fun z hz=>gradient_off_all (H:=H) (pos:=pos) (dom:=dom) q u L hz)
    (κ:=1) zero_le_one P hPi hPj
  simpa using he

include hG hF hH hComp hReg hLocal hA hq hqI hpos hdom hinj hInv hBox hOrig in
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
  let A:Single (G:=G) E u (gradient (q i) H E u) z.val:=
    (actual_single X hG hF hH hComp hReg hLocal q hq hqI u hInv hBox hOrig L i ⟨z.val,z.property.1⟩).some
  have hCoord:∀y∈E',(u∘γ.symm) y∈Bx (X j)∧q j ((u∘γ.symm) y)=(F∘γ.symm) y:=by
    rintro _ ⟨y,hy,rfl⟩
    simp only [comp_apply,γ.symm_apply_apply]
    exact actual_coordinate_on X q u hInv hBox hOrig L' j y hy
  have hComp':∀y,G y=H ((F∘γ.symm) y):=fun y=>(hInvG y).symm.trans (hComp (γ.symm y))
  have hReg':∀y∈E',deriv H ((F∘γ.symm) y)≠0:=fun y _=>hReg (γ.symm y)
  let B:Single (G:=G) E' (u∘γ.symm) (gradient (q j) H E' (u∘γ.symm)) z.val:=
    (actual_single_coordinate (hF.comp γ.symm.continuous) hG (isOpen_Bx _) (hq j) (hqI j) hH hComp'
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
end GeneralMultibrot.PrimitiveActualGradientCoarea
end
