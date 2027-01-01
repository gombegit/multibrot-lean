/- Recovery reconstruction: genuine contour transversality on
the joint open initial-lift domain, not just an entire rectangle.
Every compact actual good-height slab has finite contacts after
one true Sard null set, independent of the chosen slab. -/
module
public import GeneralMultibrot.ActualPrimitiveRectangleContacts
public import GeneralMultibrot.ActualALEscapeTerminalLabels
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Classical ENNReal
open GeneralMultibrot.ActualPrimitiveRectangleContacts
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
namespace GeneralMultibrot.ActualALEscapeNullRegistry
set_option maxHeartbeats 3000000
theorem actual_finite_open_lift_contour_contacts {m:ℕ}{q:ℂ→ℂ}{O:Set ℂ} (hO:IsOpen O)
    (hq:DifferentiableOn ℂ q O)(hi:InjOn q O)
    (C:Fin m→ℝ→ℂ)(hC:∀ i t,DifferentiableAt ℝ (C i) t):
    ∃ E:Set ℝ,volume E=0∧
      ∀ x:ℝ,x∉E→∀ a b:ℝ,(∀y∈Icc a b,((x:ℂ)+(y:ℂ)*I)∈O)→
        {y∈Icc a b|∃i,q ((x:ℂ)+(y:ℂ)*I)∈C i '' Icc 0 1}.Finite:=by
  let Q:=DifferentiableOn.toOpenPartialHomeomorph hq hO hi
  have hSource:Q.source=O:=by simp [Q]
  have hTarget:Q.target=q '' O:=by simp [Q]
  have hQ(z:ℂ):Q z=q z:=by simp [Q]
  have hInv:DifferentiableOn ℂ Q.symm Q.target:=by
    rw [hTarget]
    exact DifferentiableOn.differentiableOn_toOpenPartialHomeomorph_symm hq hO hi
  let g:Fin m→ℝ→ℝ:=fun i t=>(Q.symm (C i t)).re
  let S:Fin m→Set ℝ:=fun i=>(C i)⁻¹' Q.target
  have hCont(i:Fin m):Continuous (C i):=continuous_iff_continuousAt.2 fun t=>(hC i t).continuousAt
  have hDiff(i:Fin m):∀t∈S i,DifferentiableAt ℝ (g i) t:=by
    intro t ht
    have hI:=hInv.differentiableAt (Q.open_target.mem_nhds ht)
    have hIR:DifferentiableAt ℝ Q.symm (C i t):=hI.restrictScalars ℝ
    exact Complex.reCLM.differentiableAt.comp t (hIR.comp t (hC i t))
  let E:=⋃i,g i '' {t∈S i|deriv (g i) t=0}
  have hNull(i:Fin m):volume (g i '' {t∈S i|deriv (g i) t=0})=0:=real_critical_values_null (hDiff i)
  have hE:volume E=0:=by
    apply le_antisymm _ bot_le
    calc
      volume E≤∑'i,volume (g i '' {t∈S i|deriv (g i) t=0}):=measure_iUnion_le _
      _=0:=by simp only [hNull,tsum_zero]
  refine ⟨E,hE,?_⟩
  intro x hxE a b hZ
  let L:ℝ→ℂ:=fun y=>q ((x:ℂ)+(y:ℂ)*I)
  have hLc:ContinuousOn L (Icc a b):=hq.continuousOn.comp (by fun_prop) hZ
  have hLci:IsCompact (L '' Icc a b):=isCompact_Icc.image_of_continuousOn hLc
  have hLi:InjOn L (Icc a b):=by
    intro y hy z hz he
    have e:=hi (hZ y hy) (hZ z hz) he
    simpa using congrArg Complex.im e
  let T:Fin m→Set ℝ:=fun i=>Icc 0 1∩(C i)⁻¹' (L '' Icc a b)
  have hTi (i:Fin m)(t:ℝ)(ht:t∈T i):t∈S i∧g i t=x:=by
    obtain ⟨y,hy,hyt⟩:=ht.2
    have hz:((x:ℂ)+(y:ℂ)*I)∈Q.source:=by rw [hSource];exact hZ y hy
    have hQy:Q ((x:ℂ)+(y:ℂ)*I)=L y:=hQ _
    have hTarg:C i t∈Q.target:=hyt ▸ hQy ▸ Q.map_source hz
    have hEq:Q.symm (C i t)=((x:ℂ)+(y:ℂ)*I):=by rw [←hyt,←hQy];exact Q.left_inv hz
    exact ⟨hTarg,by change (Q.symm (C i t)).re=x;rw [hEq];simp⟩
  have hTfin(i:Fin m):(T i).Finite:=by
    have hTc:IsCompact (T i):=isCompact_Icc.inter_right (hLci.isClosed.preimage (hCont i))
    apply hTc.finite
    apply isDiscrete_iff_forall_mem_exists_isOpen.2
    intro t ht
    have hinfo:=hTi i t ht
    have hDer:deriv (g i) t≠0:=by
      intro hz
      exact hxE (mem_iUnion.2 ⟨i,t,⟨hinfo.1,hz⟩,hinfo.2⟩)
    have hEv:∀ᶠ v in 𝓝[≠] t,g i v≠x:=
      ((hDiff i t hinfo.1).hasDerivAt.eventually_ne hDer)
    have hV : ∀ᶠ v in 𝓝 t, (v ≠ t) → g i v ≠ x := by
      simpa only [eventually_nhdsWithin_iff,mem_compl_iff,mem_singleton_iff] using hEv
    obtain ⟨U,hU,hOpen,htU⟩:=_root_.mem_nhds_iff.1 hV
    refine ⟨U,hOpen,?_⟩
    ext v
    constructor
    · rintro ⟨hv,hvt⟩
      by_contra hne
      have hneq:v≠t:=fun h=>hne (mem_singleton_iff.2 h)
      exact hU hv hneq (hTi i v hvt).2
    · intro hv
      have he:v=t:=mem_singleton_iff.1 hv
      subst v
      exact ⟨htU,ht⟩
  let D:={y∈Icc a b|∃i,L y∈C i '' Icc 0 1}
  have hD:L '' D⊆⋃i,C i '' T i:=by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨i,t,ht,he⟩:=hy.2
    exact mem_iUnion.2 ⟨i,t,⟨ht,⟨y,hy.1,he.symm⟩⟩,he⟩
  have hFin: (⋃i,C i '' T i).Finite:=Set.finite_iUnion fun i=>(hTfin i).image _
  exact Set.Finite.of_finite_image (hFin.subset hD) (hLi.mono fun y hy=>hy.1)


variable {B:ℝ}{q f:ℂ→ℂ}{D:Set ℂ}(A:MarkedInitialLift B q f D)
variable {m:ℕ}(C:Fin m→ℝ→ℂ)(hC:∀i t,DifferentiableAt ℝ (C i) t)

include hC in
theorem actual_escape_null_registry (hq:InjOn q (Bx B)):
    ∃E:Set ℝ,MeasurableSet E∧volume E=0∧
      ∀x∉E,∀a b:ℝ,(∀y∈Icc a b,linePt x y∈A.Good)→
        {y∈Icc a b|∃i,A.endpoint (linePt x y)∈C i '' Icc 0 1}.Finite:=by
  have hO:=A.actual_partial_lift_open_holomorphic
  have hI:InjOn A.endpoint A.Good:=by
    intro z hz v hv he
    apply hq (hO.2.1 hz) (hO.2.1 hv)
    rw[←(A.endpoint_maps_eq hz).2,←(A.endpoint_maps_eq hv).2,he]
  obtain ⟨N,hN,hFin⟩:=actual_finite_open_lift_contour_contacts hO.1 hO.2.2.1 hI C hC
  let E:=toMeasurable volume N
  refine ⟨E,measurableSet_toMeasurable _ _,(measure_toMeasurable (μ:=volume) N).trans hN,?_⟩
  intro x hx a b hA
  have hxN:x∉N:=fun hz=>hx (subset_toMeasurable volume N hz)
  simpa[linePt] using hFin x hxN a b (by simpa[linePt] using hA)

end GeneralMultibrot.ActualALEscapeNullRegistry
