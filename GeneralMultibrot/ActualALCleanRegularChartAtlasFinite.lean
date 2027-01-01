/- Exact regular label, true open chart and enlarged vertical slab.
The only geometric input besides C¹ is injectivity of physical contour
germs after quotienting duplicate whole contour lifts. -/
module
public import GeneralMultibrot.ActualALRegularLabelNull
public import GeneralMultibrot.ActualALCleanLabelRectangle
public import GeneralMultibrot.ActualALRegularChartContactAtlas
@[expose] public section
noncomputable section
open Set Complex Function Topology MeasureTheory
open GeneralMultibrot.ActualALRegularLabelNull
open GeneralMultibrot.ActualALCleanLabelRectangle
open GeneralMultibrot.ActualALRegularChartContactAtlas
namespace GeneralMultibrot.ActualALCleanRegularChartAtlasFinite
set_option maxHeartbeats 1400000
theorem actual_clean_regular_chart_atlas_finite {m:ℕ}{q:ℂ→ℂ}{O:Set ℂ}
    (hO:IsOpen O)(hq:DifferentiableOn ℂ q O)(hi:InjOn q O)
    (C:Fin m→ℝ→ℂ)(hC:∀i u,ContDiffAt ℝ 1 (C i) u)
    (hSep:∀i j u v,u∈Ioo (0:ℝ) 1→v∈Ioo (0:ℝ) 1→
      C i u=C j v→i=j∧u=v):
    let Q:=DifferentiableOn.toOpenPartialHomeomorph hq hO hi
    ∃E:Set ℝ,MeasurableSet E∧volume E=0∧
      ∀x∉E,∀a b:ℝ,a≤b→(∀y∈Icc a b,(x:ℂ)+(y:ℂ)*I∈O)→
      ∃l r δ:ℝ,l<a∧b<r∧0<δ∧
      let W:Set ℂ:=Icc (x-δ) (x+δ) ×ℂ Icc l r
      let R:=Σi:Fin m,↥{u∈Icc (0:ℝ) 1∩(C i)⁻¹'(q '' W)|(Q.symm (C i u)).re=x}
      W⊆O∧Finite R∧∃V:Set ℝ,IsOpen V∧x∈V∧∃H:R→ℝ→ℝ,
      (∀p:R,ContinuousOn (H p) V∧H p x=(Q.symm (C p.1 p.2.val)).im)∧
      (∀z∈V,∀y:ℝ,((z:ℂ)+(y:ℂ)*I∈W∧∃i,q ((z:ℂ)+(y:ℂ)*I)∈C i '' Icc 0 1)↔
        ∃p:R,H p z=y)∧
      (∀z∈V,Injective (fun p:R=>H p z))∧
      ∀z∈V,∀p p':R,(Q.symm (C p.1 p.2.val)).im<(Q.symm (C p'.1 p'.2.val)).im→H p z<H p' z:=by
  classical
  let Q:=DifferentiableOn.toOpenPartialHomeomorph hq hO hi
  have hQ : (Q : ℂ → ℂ) = q := hq.toOpenPartialHomeomorph_coe hO hi
  have hSource:Q.source=O:=by simp [Q]
  have hCont(i:Fin m):Continuous (C i):=continuous_iff_continuousAt.2 fun u=>(hC i u).continuousAt
  obtain ⟨E,hEm,hEn,hClean⟩:=actual_regular_label_null hO hq hi C
    (fun i u=>(hC i u).differentiableAt (by norm_num))
  refine ⟨E,hEm,hEn,?_⟩
  intro x hx a b hab hSlab
  obtain ⟨hReg,hFin⟩:=hClean x hx
  let D:Set ℝ:={y|∃i,q ((x:ℂ)+(y:ℂ)*I)∈C i '' Icc 0 1}
  obtain ⟨l,r,δ,hla,hbr,hd,hln,hrn,hWO⟩:=actual_clean_label_rectangle O hO x a b hab hSlab D
    (fun l r hV=>(hFin l r hV).subset fun _ hy => ⟨hy.2,hy.1⟩)
  refine ⟨l,r,δ,hla,hbr,hd,?_⟩
  let W:Set ℂ:=Icc (x-δ) (x+δ) ×ℂ Icc l r
  refine ⟨hWO,?_⟩
  let K(i:Fin m):Set ℝ:=Icc 0 1∩(C i)⁻¹'(q '' W)
  let R(i:Fin m):Set ℝ:={u∈K i|(Q.symm (C i u)).re=x}
  have hData(i:Fin m)(u:ℝ)(hu:u∈R i):
      Q.symm (C i u)∈W∧C i u∈Q.target∧q (Q.symm (C i u))=C i u:=by
    obtain ⟨w,hw,he⟩:=hu.1.2
    have hwQ:w∈Q.source:=hSource.symm ▸ hWO hw
    have heQ:Q w=C i u:=by rw [hQ];exact he
    have hEq:Q.symm (C i u)=w:=by rw [←heQ,Q.left_inv hwQ]
    exact ⟨hEq.symm ▸ hw,heQ ▸ Q.map_source hwQ,by rw [hEq];exact he⟩
  have hpReg(i:Fin m)(u:ℝ)(hu:u∈R i):u∈Ioo (0:ℝ) 1∧
      deriv (fun v:ℝ=>(Q.symm (C i v)).re) u≠0:=
    hReg i u hu.1.1 (hData i u hu).2.1 hu.2
  have hLevel(i:Fin m)(u:ℝ)(hu:u∈R i):
      (Q.symm (C i u)).im∈D∩Icc l r:=by
    have hD:=hData i u hu
    have hz:Q.symm (C i u)=(x:ℂ)+((Q.symm (C i u)).im:ℂ)*I:=by
      rw [←hu.2,Complex.re_add_im]
    refine ⟨⟨i,u,hu.1.1,?_⟩,(Complex.mem_reProdIm.1 hD.1).2⟩
    rw [←hz]
    exact hD.2.2.symm
  have hEq(i j:Fin m)(u v:ℝ)(hu:u∈R i)(hv:v∈R j)
      (hIm:(Q.symm (C i u)).im=(Q.symm (C j v)).im):i=j∧u=v:=by
    have hZ:Q.symm (C i u)=Q.symm (C j v):=Complex.ext (hu.2.trans hv.2.symm) hIm
    have he:C i u=C j v:=by
      calc
        C i u=q (Q.symm (C i u)):=(hData i u hu).2.2.symm
        _=q (Q.symm (C j v)):=congrArg q hZ
        _=C j v:=(hData j v hv).2.2
    exact hSep i j u v (hpReg i u hu).1 (hpReg j v hv).1 he
  have hVert:∀y∈Icc l r,(x:ℂ)+(y:ℂ)*I∈O:=by
    intro y hy
    apply hWO
    exact Complex.mem_reProdIm.2 ⟨by simpa using (show x∈Icc (x-δ) (x+δ) from ⟨by linarith,by linarith⟩),by simpa using hy⟩
  have hDF:(D∩Icc l r).Finite:=(hFin l r hVert).subset fun _ hy => ⟨hy.2,hy.1⟩
  have hRF(i:Fin m):(R i).Finite:=by
    apply Set.Finite.of_finite_image (f:=fun u=>(Q.symm (C i u)).im)
    · exact hDF.subset (by rintro _ ⟨u,hu,rfl⟩;exact hLevel i u hu)
    · intro u hu v hv he
      exact (hEq i i u v hu hv he).2
  have hInt(i:Fin m)(u:ℝ)(hu:u∈K i)(he:(Q.symm (C i u)).re=x):
      u∈Ioo (0:ℝ) 1∧Q.symm (C i u)∈interior W:=by
    let hRU:u∈R i:=⟨hu,he⟩
    have hh:=hLevel i u hRU
    have hl:l<(Q.symm (C i u)).im:=lt_of_le_of_ne hh.2.1 (fun h=>hln (h.symm ▸ hh.1))
    have hr:(Q.symm (C i u)).im<r:=lt_of_le_of_ne hh.2.2 (fun h=>hrn (h ▸ hh.1))
    refine ⟨(hpReg i u hRU).1,?_⟩
    simp only [W,Complex.interior_reProdIm,interior_Icc,Complex.mem_reProdIm,mem_Ioo]
    exact ⟨⟨by rw [he];linarith,by rw [he];linarith⟩,hl,hr⟩
  have hDis(p p':Σi:Fin m,↥(R i))(hne:p≠p'):
      (Q.symm (C p.1 p.2.val)).im≠(Q.symm (C p'.1 p'.2.val)).im:=by
    intro he
    rcases p with ⟨i,u⟩
    rcases p' with ⟨j,v⟩
    obtain ⟨hij,huv⟩:=hEq i j u.val v.val u.property v.property he
    subst j
    exact hne (congrArg (fun w:↥(R i)=>(⟨i,w⟩:Σi:Fin m,↥(R i))) (Subtype.ext huv))
  letI (i:Fin m):Finite (R i):=(hRF i).to_subtype
  refine ⟨inferInstance,?_⟩
  exact actual_regular_chart_contact_atlas hO hq hi W
    (isCompact_Icc.reProdIm isCompact_Icc) hWO C hCont hC x hRF hInt
    (fun i u hu he=>(hpReg i u ⟨hu,he⟩).2) hDis
end GeneralMultibrot.ActualALCleanRegularChartAtlasFinite
