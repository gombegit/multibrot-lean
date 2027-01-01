/- Actual Euclidean Sard/transversality for the canonical horizontal
holomorphic rectangle foliation. A finite family of genuine analytic
contour lifts produces a null bad transverse set, and on every compact
interior segment the actual contact heights are finite. No presumed
finite contact combinatorics. -/
module
public import GeneralMultibrot.CanonicalMeasuredFamily
public import GeneralMultibrot.TransverseOverlap
public import GeneralMultibrot.ActualLevelInnerBoundary
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot.FoliatedRectangleFlow (Bx isOpen_Bx)
namespace GeneralMultibrot.ActualPrimitiveRectangleContacts
set_option maxHeartbeats 2300000

/-- Exact one-dimensional Sard nullity, on an arbitrary open subset of
the real line, for the actual transverse coordinate. -/
theorem real_critical_values_null {f:ℝ→ℝ}{U:Set ℝ}
    (hf:∀t∈U,DifferentiableAt ℝ f t):
    volume (f '' {t∈U|deriv f t=0})=0:=by
  let S:={t∈U|deriv f t=0}
  have hDer:∀ t∈S,HasFDerivWithinAt f (0:ℝ→L[ℝ]ℝ) S t:=by
    intro t ht
    have hh:HasDerivAt f 0 t:=(ht.2 ▸ (hf t ht.1).hasDerivAt)
    simpa only [ContinuousLinearMap.toSpanSingleton_zero] using hh.hasFDerivAt.hasFDerivWithinAt
  exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume hDer
    (fun t ht=>by simp)

/-- Finite physical contact times for almost every vertical leaf of a
univalent holomorphic rectangle. Curves are genuine differentiable
physical contour parametrizations on the whole real line; only their
compact intervals [0,1] are needed for the intersection set. -/
theorem actual_finite_rectangle_contour_contacts {m:ℕ}{q:ℂ→ℂ}{X:ℝ}
    (hq:DifferentiableOn ℂ q (Bx X))(hi:InjOn q (Bx X))
    (C:Fin m→ℝ→ℂ)(hC:∀ i t,DifferentiableAt ℝ (C i) t):
    ∃ E:Set ℝ,volume E=0∧
      ∀ x∈Ioo 0 X,x∉E→∀ a b:ℝ,0<a→b<1→
        {y∈Icc a b|∃i,q ((x:ℂ)+(y:ℂ)*I)∈C i '' Icc 0 1}.Finite:=by
  let Q:=DifferentiableOn.toOpenPartialHomeomorph hq (isOpen_Bx X) hi
  have hSource:Q.source=Bx X:=by simp [Q]
  have hTarget:Q.target=q '' Bx X:=by simp [Q]
  have hQ(z:ℂ):Q z=q z:=by simp [Q]
  have hInv:DifferentiableOn ℂ Q.symm Q.target:=by
    rw [hTarget]
    exact DifferentiableOn.differentiableOn_toOpenPartialHomeomorph_symm hq (isOpen_Bx X) hi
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
  intro x hx hxE a b ha hb
  let L:ℝ→ℂ:=fun y=>q ((x:ℂ)+(y:ℂ)*I)
  have hZ(y:ℝ)(hy:y∈Icc a b):((x:ℂ)+(y:ℂ)*I)∈Bx X:=by
    exact GeneralMultibrot.CanonicalQuadCore.bx_pt hx ⟨ha.trans_le hy.1,hy.2.trans_lt hb⟩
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

end GeneralMultibrot.ActualPrimitiveRectangleContacts
