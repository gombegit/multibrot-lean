/-
Actual local-chart contact classification assembled from the finite
regular-contour atlas. The chart is literally the inverse of the
injective holomorphic initial lift, and the contour parameter pieces
are exactly inverse images of the one enlarged good rectangle.
-/
module
public import GeneralMultibrot.ActualALCompactChartContactParameters
public import GeneralMultibrot.ActualALInverseChartProjectionStrict
public import GeneralMultibrot.ActualALRegularContourFamilyAtlas
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.ActualALCompactChartContactParameters
open GeneralMultibrot.ActualALInverseChartProjectionStrict
open GeneralMultibrot.ActualALRegularContourFamilyAtlas
namespace GeneralMultibrot.ActualALRegularChartContactAtlas
set_option maxHeartbeats 1600000
set_option Elab.async false

/-- Exact same actual chart and compact contour pieces are used in
the regular branch theorem and contact readout. The local hypotheses
are precisely finite regular roots, exclusion of contour/slab
endpoints, and distinct physical heights at the initial label. -/
theorem actual_regular_chart_contact_atlas {ι:Type}[Finite ι]
    {O:Set ℂ}{q:ℂ→ℂ}(hO:IsOpen O)(hq:DifferentiableOn ℂ q O)(hi:InjOn q O)
    (W:Set ℂ)(hW:IsCompact W)(hWO:W⊆O)
    (Γ:ι→ℝ→ℂ)(hΓ:∀i,Continuous (Γ i))(hC1:∀i t,ContDiffAt ℝ 1 (Γ i) t)
    (x₀:ℝ)
    (hFin:let Q:=DifferentiableOn.toOpenPartialHomeomorph hq hO hi
      ∀i,{t∈Icc (0:ℝ) 1∩(Γ i)⁻¹'(q '' W)|(Q.symm (Γ i t)).re=x₀}.Finite)
    (hInt:let Q:=DifferentiableOn.toOpenPartialHomeomorph hq hO hi
      ∀i, ∀t∈Icc (0:ℝ) 1∩(Γ i)⁻¹'(q '' W),(Q.symm (Γ i t)).re=x₀→
        t∈Ioo (0:ℝ) 1∧Q.symm (Γ i t)∈interior W)
    (hNon:let Q:=DifferentiableOn.toOpenPartialHomeomorph hq hO hi
      ∀i, ∀t∈Icc (0:ℝ) 1∩(Γ i)⁻¹'(q '' W),(Q.symm (Γ i t)).re=x₀→
        deriv (fun v:ℝ=>(Q.symm (Γ i v)).re) t≠0)
    (hDis:let Q:=DifferentiableOn.toOpenPartialHomeomorph hq hO hi
      let R:=Σi:ι,↥{t∈Icc (0:ℝ) 1∩(Γ i)⁻¹'(q '' W)|(Q.symm (Γ i t)).re=x₀}
      ∀a b:R,a≠b→(Q.symm (Γ a.1 a.2.val)).im≠(Q.symm (Γ b.1 b.2.val)).im):
    let Q:=DifferentiableOn.toOpenPartialHomeomorph hq hO hi
    let R:=Σi:ι,↥{t∈Icc (0:ℝ) 1∩(Γ i)⁻¹'(q '' W)|(Q.symm (Γ i t)).re=x₀}
    ∃V:Set ℝ,IsOpen V∧x₀∈V∧∃H:R→ℝ→ℝ,
      (∀a:R,ContinuousOn (H a) V∧H a x₀=(Q.symm (Γ a.1 a.2.val)).im)∧
      (∀x∈V,∀y:ℝ,((x:ℂ)+(y:ℂ)*I∈W∧∃i,q ((x:ℂ)+(y:ℂ)*I)∈Γ i '' Icc 0 1)↔
        ∃a:R,H a x=y)∧
      (∀x∈V,Injective (fun a:R=>H a x))∧
      ∀x∈V,∀a b:R,(Q.symm (Γ a.1 a.2.val)).im<(Q.symm (Γ b.1 b.2.val)).im→H a x<H b x:=by
  classical
  let Q:=DifferentiableOn.toOpenPartialHomeomorph hq hO hi
  have hSource:Q.source=O:=by simp [Q]
  have hWF:W⊆Q.source:=hSource.symm ▸ hWO
  have hQ : (Q : ℂ → ℂ) = q := hq.toOpenPartialHomeomorph_coe hO hi
  have hChart := fun i : ι => actual_compact_chart_contact_parameters Q W hW hWF (Γ i) (hΓ i)
  simp only [hQ] at hChart
  let K(i:ι):Set ℝ:=Icc 0 1∩(Γ i)⁻¹'(q '' W)
  let f(i:ι)(t:ℝ):ℝ:=(Q.symm (Γ i t)).re
  let z(i:ι)(t:ℝ):ℝ:=(Q.symm (Γ i t)).im
  let R:=Σi:ι,↥{t∈K i|f i t=x₀}
  have hK(i:ι):IsCompact (K i):=(hChart i).1
  have hf(i:ι):ContinuousOn (f i) (K i):=(hChart i).2.1
  have hz(i:ι):ContinuousOn (z i) (K i):=(hChart i).2.2.1
  have hInterior(i:ι)(t:ℝ)(ht:t∈K i)(he:f i t=x₀):t∈interior (K i):=by
    have hIt:=hInt i t ht he
    have hTar:Γ i t∈Q.target:=by
      obtain ⟨w,hw,he⟩:=ht.2
      rw [← he, ← hQ]
      exact Q.map_source (hWF hw)
    exact (hChart i).2.2.2.2 t hIt.1 hIt.2 hTar
  have hDer(i:ι)(t:ℝ)(ht:t∈K i)(he:f i t=x₀):HasStrictDerivAt (f i) (deriv (f i) t) t:=by
    obtain ⟨w,hw,heW⟩:=ht.2
    exact actual_inverse_chart_projection_strict hO hq hi (Γ i) t (hC1 i t)
      ⟨w,hWO hw,heW⟩
  have hDistinct(i j:ι)(t:↥{v∈K i|f i v=x₀})(s:↥{v∈K j|f j v=x₀})
      (hne:(⟨i,t⟩:R)≠⟨j,s⟩):z i t.val≠z j s.val:=hDis ⟨i,t⟩ ⟨j,s⟩ hne
  obtain ⟨V,hVo,hVx,H,hH,hExact,hInj,hOrder⟩:=
    actual_regular_contour_family_atlas K hK f (fun i=>deriv (f i)) z hf hz x₀
      hFin hInterior hDer hNon hDistinct
  refine ⟨V,hVo,hVx,H,hH,?_,hInj,hOrder⟩
  intro x hx y
  constructor
  · rintro ⟨hWxy,i,hΓxy⟩
    have hRead:q ((x:ℂ)+(y:ℂ)*I)∈Γ i '' Icc 0 1↔
        ∃t∈K i,f i t=((x:ℂ)+(y:ℂ)*I).re∧z i t=((x:ℂ)+(y:ℂ)*I).im:=
      (hChart i).2.2.2.1
        ((x:ℂ)+(y:ℂ)*I) hWxy
    obtain ⟨t,ht,htR,htI⟩:=hRead.1 hΓxy
    have hfx:f i t=x:=by simpa [f] using htR
    have hzy:z i t=y:=by simpa [z] using htI
    exact (hExact x hx y).1 ⟨i,t,ht,hfx,hzy⟩
  · intro h
    obtain ⟨i,t,ht,hxt,hyt⟩:=(hExact x hx y).2 h
    obtain ⟨w,hw,he⟩:=ht.2
    have hInv:Q.symm (Γ i t)=w:=by rw [←he, ←hQ, Q.left_inv (hWF hw)]
    have hwxy:w=(x:ℂ)+(y:ℂ)*I:=by
      apply Complex.ext
      · simpa [f,hInv] using hxt
      · simpa [z,hInv] using hyt
    rw [hwxy] at hw he
    exact ⟨hw,i,⟨t,ht.1,he.symm⟩⟩

end GeneralMultibrot.ActualALRegularChartContactAtlas
