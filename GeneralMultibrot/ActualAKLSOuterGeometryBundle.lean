module
public import GeneralMultibrot.ActualAKLSSatelliteContacts
public import Mathlib.Topology.LocallyFinite
public import GeneralMultibrot.ActualAKLSContactModelAlignment
public import GeneralMultibrot.ActualSharedRelativeChartSelection
public import GeneralMultibrot.ActualRelativeSlitGraph
public import GeneralMultibrot.ActualRelativeFirstKingdom
public import GeneralMultibrot.ActualNoncentralFirstKingdom

@[expose] public section
noncomputable section


open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualAKLSFinitePhaseComparisons GeneralMultibrot.ActualAKLSSatelliteContacts
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPrimitiveMixedDeepReturns
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualRayReturnOrder
namespace GeneralMultibrot.ActualAKLSWholeLittleCycleComparison
set_option maxHeartbeats 4000000

/-- A phasewise comparison glues continuously to the whole finite
cycle as soon as true incidence agrees. Each phase chart is a genuine
global QC map already, not an assumed continuous inverse branch. -/
theorem actual_cycle_comparison_of_phase_incidence {d n:ℕ}(hd:2≤d)(hn:0<n)
    {a b:ℂ}(Ta:TrackedReturn d hd a n)(Tb:TrackedReturn d hd b n)
    {H:ℂ→ℂ}{bH:NoWanderingDomains.BeltramiCoeff}(hH:NoWanderingDomains.IsQCAnalytic H bH)
    (hH0:H 0=0)(hImg:H '' littleFill Ta.L=littleFill Tb.L)
    (hConj:∀z∈littleFill Ta.L,(criticalIter d b)^[n] (H z)=H ((criticalIter d a)^[n] z))
    (hInc:∀i j:Fin n,∀u∈littleFill Ta.L,∀v∈littleFill Ta.L,
      (criticalIter d a)^[i.val] u=(criticalIter d a)^[j.val] v ↔
        (criticalIter d b)^[i.val] (H u)=(criticalIter d b)^[j.val] (H v)):
    ∃Q:ℂ→ℂ,ContinuousOn Q (littleCycle Ta.L)∧
      BijOn Q (littleCycle Ta.L) (littleCycle Tb.L)∧EqOn Q H (littleFill Ta.L)∧
      (∀z∈littleCycle Ta.L,Q (criticalIter d a z)=criticalIter d b (Q z))∧
      ∀j:ℕ,Q (criticalOrbit d a j)=criticalOrbit d b j:=by
  classical
  let f:=criticalIter d a
  let g:=criticalIter d b
  let A(i:Fin n):Set ℂ:=f^[i.val] '' littleFill Ta.L
  let B(i:Fin n):Set ℂ:=g^[i.val] '' littleFill Tb.L
  have hA:littleCycle Ta.L=⋃i:Fin n,A i:=by
    ext z;constructor
    · intro hz
      obtain ⟨i,hi,u,hu,he⟩:=mem_littleCycle.1 hz
      exact mem_iUnion.2 ⟨⟨i,hi⟩,u,hu,he⟩
    · intro hz
      obtain ⟨i,u,hu,he⟩:=mem_iUnion.1 hz
      exact mem_littleCycle.2 ⟨i,i.isLt,u,hu,he⟩
  have hB:littleCycle Tb.L=⋃i:Fin n,B i:=by
    ext z;constructor
    · intro hz
      obtain ⟨i,hi,u,hu,he⟩:=mem_littleCycle.1 hz
      exact mem_iUnion.2 ⟨⟨i,hi⟩,u,hu,he⟩
    · intro hz
      obtain ⟨i,u,hu,he⟩:=mem_iUnion.1 hz
      exact mem_littleCycle.2 ⟨i,i.isLt,u,hu,he⟩
  choose J β hJ hJB hJF using fun i:Fin n=>actual_finite_little_phase_comparison hd hn Ta Tb hH hImg hConj i.isLt
  have hAgree(i j:Fin n)(z:ℂ)(hi:z∈A i)(hj:z∈A j):J i z=J j z:=by
    obtain ⟨u,hu,heu⟩:=hi
    obtain ⟨v,hv,hev⟩:=hj
    rw [←heu,hJF i u hu]
    have h:= (hInc i j u hu v hv).1 (heu.trans hev.symm)
    exact h.trans ((hJF j v hv).symm.trans (congrArg (J j) (hev.trans heu.symm)))
  let Q:ℂ→ℂ:=fun z=>if hz:∃i:Fin n,z∈A i then J (Classical.choose hz) z else 0
  have hQ(i:Fin n)(z:ℂ)(hz:z∈A i):Q z=J i z:=by
    have h:∃j:Fin n,z∈A j:=⟨i,hz⟩
    simp only [Q,dif_pos h]
    exact hAgree _ _ _ (Classical.choose_spec h) hz
  have hTF(i:Fin n)(u:ℂ)(hu:u∈littleFill Ta.L):Q (f^[i.val] u)=g^[i.val] (H u):=by
    rw [hQ i _ (mem_image_of_mem _ hu)]
    exact hJF i u hu
  have hQC:ContinuousOn Q (littleCycle Ta.L):=by
    rw [hA]
    apply (locallyFinite_of_finite A).continuousOn_iUnion
    · intro i
      exact ((littleFill_isCompact Ta.L).image (return_continuous d a i)).isClosed
    · intro i
      exact (hJ i).1.1.continuous.continuousOn.congr (fun z hz=>hQ i z hz)
  have hQB:BijOn Q (littleCycle Ta.L) (littleCycle Tb.L):=by
    refine ⟨?_,?_,?_⟩
    · intro z hz
      obtain ⟨i,hi,u,hu,rfl⟩:=mem_littleCycle.1 hz
      rw [hTF ⟨i,hi⟩ u hu]
      exact mem_littleCycle.2 ⟨i,hi,H u,hImg ▸ mem_image_of_mem H hu,rfl⟩
    · intro z hz w hw he
      obtain ⟨i,hi,u,hu,rfl⟩:=mem_littleCycle.1 hz
      obtain ⟨j,hj,v,hv,rfl⟩:=mem_littleCycle.1 hw
      rw [hTF ⟨i,hi⟩ u hu,hTF ⟨j,hj⟩ v hv] at he
      exact (hInc ⟨i,hi⟩ ⟨j,hj⟩ u hu v hv).2 he
    · intro y hy
      obtain ⟨i,hi,v,hv,rfl⟩:=mem_littleCycle.1 hy
      obtain ⟨u,hu,rfl⟩:v∈H '' littleFill Ta.L:=hImg.symm ▸ hv
      refine ⟨f^[i] u,mem_littleCycle.2 ⟨i,hi,u,hu,rfl⟩,hTF ⟨i,hi⟩ u hu⟩
  have hQH:EqOn Q H (littleFill Ta.L):=by
    intro z hz
    simpa using hTF ⟨0,hn⟩ z hz
  have hD:∀z∈littleCycle Ta.L,Q (f z)=g (Q z):=by
    intro z hz
    obtain ⟨i,hi,u,hu,rfl⟩:=mem_littleCycle.1 hz
    rw [hTF ⟨i,hi⟩ u hu]
    rw [←iterate_succ_apply' f i u,←iterate_succ_apply' g i (H u)]
    by_cases h:i+1<n
    · exact hTF ⟨i+1,h⟩ u hu
    have he:i.succ=n:=by omega
    rw [he,hQH (littleFill_return_invariant Ta.L hu)]
    exact (hConj u hu).symm
  have hQ0:Q 0=0:=(hQH Ta.h0).trans hH0
  have hOrbit(j:ℕ):criticalOrbit d a j∈littleCycle Ta.L:=by
    obtain ⟨u,hu,he⟩:=littleCycle_residue hn Ta.L Ta.h0 j
    exact mem_littleCycle.2 ⟨j%n,Nat.mod_lt _ hn,u,hu,he⟩
  refine ⟨Q,hQC,hQB,hQH,hD,?_⟩
  intro j
  induction j with
  | zero=>simpa only [criticalOrbit_zero] using hQ0
  | succ j ih=>
    rw [criticalOrbit_succ,criticalOrbit_succ]
    change Q (f (criticalOrbit d a j))=g (criticalOrbit d b j)
    rw [hD _ (hOrbit j),ih]

/-- Disjoint phase cycles admit the exact paired topological
comparison (in particular after every true final primitive step). -/
theorem actual_disjoint_little_cycle_comparison {d n:ℕ}(hd:2≤d)(hn:0<n)
    {a b:ℂ}(Ta:TrackedReturn d hd a n)(Tb:TrackedReturn d hd b n)
    {H:ℂ→ℂ}{bH:NoWanderingDomains.BeltramiCoeff}(hH:NoWanderingDomains.IsQCAnalytic H bH)
    (hH0:H 0=0)(hImg:H '' littleFill Ta.L=littleFill Tb.L)
    (hConj:∀z∈littleFill Ta.L,(criticalIter d b)^[n] (H z)=H ((criticalIter d a)^[n] z))
    (hA:∀i < n,∀j < n,i≠j→Disjoint ((criticalIter d a)^[i] '' littleFill Ta.L)
      ((criticalIter d a)^[j] '' littleFill Ta.L))
    (hB:∀i < n,∀j < n,i≠j→Disjoint ((criticalIter d b)^[i] '' littleFill Tb.L)
      ((criticalIter d b)^[j] '' littleFill Tb.L)):
    ∃Q:ℂ→ℂ,ContinuousOn Q (littleCycle Ta.L)∧
      BijOn Q (littleCycle Ta.L) (littleCycle Tb.L)∧EqOn Q H (littleFill Ta.L)∧
      (∀z∈littleCycle Ta.L,Q (criticalIter d a z)=criticalIter d b (Q z))∧
      ∀j:ℕ,Q (criticalOrbit d a j)=criticalOrbit d b j:=by
  apply actual_cycle_comparison_of_phase_incidence hd hn Ta Tb hH hH0 hImg hConj
  intro i j u hu v hv
  have hHu:H u∈littleFill Tb.L:=hImg ▸ mem_image_of_mem H hu
  have hHv:H v∈littleFill Tb.L:=hImg ▸ mem_image_of_mem H hv
  by_cases h:i=j
  · subst j
    obtain ⟨J,β,hJ,_,hF⟩:=actual_finite_little_phase_comparison hd hn Ta Tb hH hImg hConj i.isLt
    rw [←hF u hu,←hF v hv]
    exact ⟨congrArg J,fun he=>hJ.1.1.injective he⟩
  have hne:i.val≠j.val:=fun he=>h (Fin.ext he)
  constructor
  · intro he
    exact False.elim (disjoint_left.1 (hA i i.isLt j j.isLt hne)
      (mem_image_of_mem _ hu) ⟨v,hv,he.symm⟩)
  · intro he
    exact False.elim (disjoint_left.1 (hB i i.isLt j j.isLt hne)
      (mem_image_of_mem _ hHu) ⟨H v,hHv,he.symm⟩)

/-- The actual touching satellite cycle comparison requires only the
correctly aligned immediate divider. Exact physical phase incidence is
the theorem, not an extra transversality or gluing hypothesis. -/
theorem actual_satellite_little_cycle_comparison {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hx:ExactPeriodicPoint d a x p)(hy:ExactPeriodicPoint d b y p)
    (Pa:TrackedReturn d hd a p)(Pb:TrackedReturn d hd b p)
    (Ta:TrackedReturn d hd a (p*q))(Tb:TrackedReturn d hd b (p*q))
    (hNestA:littleFill Ta.L⊆littleFill Pa.L)(hNestB:littleFill Tb.L⊆littleFill Pb.L)
    (hxK:x∈littleFill Ta.L)(hyK:y∈littleFill Tb.L)
    {A:ℝ}(hA:A∈landingAngles d hd a x)(hB:A∈landingAngles d hd b y)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀j:ℕ,0 < j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j)
    {H:ℂ→ℂ}{bH:NoWanderingDomains.BeltramiCoeff}(hH:NoWanderingDomains.IsQCAnalytic H bH)
    (hH0:H 0=0)(hHx:H x=y)(hImg:H '' littleFill Ta.L=littleFill Tb.L)
    (hConj:∀z∈littleFill Ta.L,(criticalIter d b)^[p*q] (H z)=H ((criticalIter d a)^[p*q] z)):
    ∃Q:ℂ→ℂ,ContinuousOn Q (littleCycle Ta.L)∧
      BijOn Q (littleCycle Ta.L) (littleCycle Tb.L)∧EqOn Q H (littleFill Ta.L)∧
      (∀z∈littleCycle Ta.L,Q (criticalIter d a z)=criticalIter d b (Q z))∧
      ∀j:ℕ,Q (criticalOrbit d a j)=criticalOrbit d b j:=by
  have hn:0<p*q:=Nat.mul_pos hx.1 (by omega)
  let f:=criticalIter d a
  let g:=criticalIter d b
  have hAC:=actual_satellite_all_contacts hd hq ha hx Pa Ta hNestA hxK hA hAP hAM
  have hBC:=actual_satellite_all_contacts hd hq hb hy Pb Tb hNestB hyK hB hAP hAM
  have hPeriod(c z:ℂ)(h:ExactPeriodicPoint d c z p)(i j:ℕ)(hij:i<j)(hDiv:p∣(j-i)):
      (criticalIter d c)^[i] z=(criticalIter d c)^[j] z:=by
    obtain ⟨r,hr⟩:=hDiv
    have he:j=i+p*r:=by omega
    rw [he,iterate_add_apply,iterate_mul,Function.iterate_fixed h.periodic.2]
  choose J β hJ hJB hJF using fun i:Fin (p*q)=>actual_finite_little_phase_comparison hd hn Ta Tb hH hImg hConj i.isLt
  have hIncOrdered(i j:Fin (p*q))(hij:i.val<j.val)(u v:ℂ)(hu:u∈littleFill Ta.L)(hv:v∈littleFill Ta.L):
      f^[i.val] u=f^[j.val] v↔g^[i.val] (H u)=g^[j.val] (H v):=by
    have hHu:H u∈littleFill Tb.L:=hImg ▸ mem_image_of_mem H hu
    have hHv:H v∈littleFill Tb.L:=hImg ▸ mem_image_of_mem H hv
    constructor
    · intro he
      obtain ⟨hdvd,hxI⟩:=hAC i j hij j.isLt (f^[i.val] u)
        ⟨mem_image_of_mem _ hu,⟨v,hv,he.symm⟩⟩
      have hxJ:f^[j.val] v=f^[j.val] x:=he.symm.trans (hxI.trans (hPeriod a x hx i j hij hdvd))
      have hI:=congrArg (J i) hxI
      have hJj:=congrArg (J j) hxJ
      rw [hJF i u hu,hJF i x hxK,hHx] at hI
      rw [hJF j v hv,hJF j x hxK,hHx] at hJj
      exact hI.trans ((hPeriod b y hy i j hij hdvd).trans hJj.symm)
    · intro he
      obtain ⟨hdvd,hyI⟩:=hBC i j hij j.isLt (g^[i.val] (H u))
        ⟨mem_image_of_mem _ hHu,⟨H v,hHv,he.symm⟩⟩
      have hyJ:g^[j.val] (H v)=g^[j.val] y:=he.symm.trans (hyI.trans (hPeriod b y hy i j hij hdvd))
      have hI:f^[i.val] u=f^[i.val] x:=by
        apply (hJ i).1.1.injective
        rw [hJF i u hu,hJF i x hxK,hHx]
        exact hyI
      have hJj:f^[j.val] v=f^[j.val] x:=by
        apply (hJ j).1.1.injective
        rw [hJF j v hv,hJF j x hxK,hHx]
        exact hyJ
      exact hI.trans ((hPeriod a x hx i j hij hdvd).trans hJj.symm)
  apply actual_cycle_comparison_of_phase_incidence hd hn Ta Tb hH hH0 hImg hConj
  intro i j u hu v hv
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact hIncOrdered i j h u v hu hv
  · have he:i=j:=Fin.ext h
    subst j
    rw [←hJF i u hu,←hJF i v hv]
    exact ⟨congrArg (J i),fun he=>(hJ i).1.1.injective he⟩
  · exact eq_comm.trans ((hIncOrdered j i h v u hv hu).trans eq_comm)

end GeneralMultibrot.ActualAKLSWholeLittleCycleComparison




open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualAKLSContactModelAlignment GeneralMultibrot.ActualAKLSModelRotation
open GeneralMultibrot.ActualAKLSWholeLittleCycleComparison GeneralMultibrot.ActualAKLSPhysicalModelEquality
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualRayReturnOrder
namespace GeneralMultibrot.ActualAKLSAlignedSatelliteCycle
set_option maxHeartbeats 3500000

theorem actual_satellite_aligned_whole_cycle {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hx:ExactPeriodicPoint d a x p)(hy:ExactPeriodicPoint d b y p)
    (Pa:TrackedReturn d hd a p)(Pb:TrackedReturn d hd b p)
    {S:StrongPairedReturn d hd a b (p*q)}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hNestA:littleFill S.base.left.L⊆littleFill Pa.L)
    (hNestB:littleFill S.base.right.L⊆littleFill Pb.L)
    (hxK:x∈littleFill S.base.left.L)(hyK:y∈littleFill S.base.right.L)
    {A:ℝ}(hA:A∈landingAngles d hd a x)(hB:A∈landingAngles d hd b y)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀j:ℕ,0 < j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j)
    {bA bB:NoWanderingDomains.BeltramiCoeff}
    (hQA:NoWanderingDomains.IsQCAnalytic C.Ca.J bA)
    (hQB:NoWanderingDomains.IsQCAnalytic C.Cb.J bB)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInf:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hInG:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    {ω:ℂ}(hω:ω^(d-1)=1)(hModel:C.Cb.a=ω*C.Ca.a)
    (hLabels:∀m w,w∈physicalFullPulledPhases S.base.left m C.x→P.Hb m w=ω*P.Ha m w):
    ∃H:ℂ→ℂ,∃bH:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H bH∧H 0=0∧H x=y∧
      H '' littleFill S.base.left.L=littleFill S.base.right.L ∧
      ∃Q:ℂ→ℂ,ContinuousOn Q (littleCycle S.base.left.L)∧
        BijOn Q (littleCycle S.base.left.L) (littleCycle S.base.right.L)∧
        EqOn Q H (littleFill S.base.left.L)∧
        (∀z∈littleCycle S.base.left.L,Q (criticalIter d a z)=criticalIter d b (Q z))∧
        ∀j:ℕ,Q (criticalOrbit d a j)=criticalOrbit d b j:=by
  obtain ⟨H,bH,hH,hH0,hImg,hEq,⟨U,hU,hUK,hConj⟩,hMark⟩:=
    actual_physical_return_comparison_of_model_equality hd ha hb C P hQA hQB hω hModel hLabels
  have hpn:p<p*q:=by have e:=Nat.mul_le_mul_left p hq;have := hx.1;omega
  have hxNe:x≠C.x:=by
    intro he
    rw [he] at hx
    exact hpn.ne (hx.2.symm.trans C.hxP.2)
  have hyNe:y≠C.y:=by
    intro he
    rw [he] at hy
    exact hpn.ne (hy.2.symm.trans C.hyP.2)
  have hxFix:(criticalIter d a)^[p*q] x=x:=by
    rw [iterate_mul]
    exact Function.iterate_fixed hx.periodic.2 q
  have hyFix:(criticalIter d b)^[p*q] y=y:=by
    rw [iterate_mul]
    exact Function.iterate_fixed hy.periodic.2 q
  obtain ⟨v,w,hv,hw,hVW,hVLand,hWLand⟩:=
    actual_contact_model_phase_rotation hd ha hb C P hQA.1.1 hQB.1.1 hα hβ hInf hInG hLabels
      hxK hyK hxFix hyFix hxNe hyNe (norm_phaseAngle A) hAP hA hB
  have hW':Tendsto (rayPt (fun z=>globalChi d hd z.1 z.2) C.Cb.a w) (𝓝[>]0) (𝓝 (ω*C.Ca.J x)):=by
    refine (hVLand.const_mul ω).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht':0<t:=ht
    rw [hModel,hVW,actual_model_ray_rotation hd hω C.Ca.ha.1 hv ht']
  have hXY:C.Cb.J y=ω*C.Ca.J x:=tendsto_nhds_unique hWLand hW'
  have hHx:H x=y:=hQB.1.1.injective ((hEq x).trans hXY.symm)
  obtain ⟨Q,hQC,hQB',hQH,hDynamic,hOrbit⟩:=
    actual_satellite_little_cycle_comparison hd hq ha hb hx hy Pa Pb S.base.left S.base.right
      hNestA hNestB hxK hyK hA hB hAP hAM hH hH0 hHx hImg
      (fun z hz=>hConj z (hUK hz))
  exact ⟨H,bH,hH,hH0,hHx,hImg,Q,hQC,hQB',hQH,hDynamic,hOrbit⟩

end GeneralMultibrot.ActualAKLSAlignedSatelliteCycle




open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualHybridMarkedPreimagePhases
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualPairedRelativePuzzleMarking GeneralMultibrot.ActualCompactRayGraphPairCriterion
open GeneralMultibrot.ActualCompactPairSide GeneralMultibrot.ActualIntrinsicSameSide
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCommonRayPairOrbitTransfer
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualCriticalPairPuzzleItinerary GeneralMultibrot.ActualPairedRelativePuzzleComponents
open GeneralMultibrot.ActualRelativeSlitGraph GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualRelativeFirstKingdom GeneralMultibrot.ActualNoncentralFirstKingdom
namespace GeneralMultibrot.ActualAllPointRelativePuzzleTransfer
set_option maxHeartbeats 3000000

theorem actual_left_pair_all_points_component {d n m:ℕ}(hd:2≤d)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b n}{Ca:ModelChart S.base.left}{Cb:ModelChart S.base.right}
    (M:PairedPuzzleMarking S Ca Cb x y m){i j:M.X}(hij:i≠j)(hStar:M.za i=M.za j)
    {u v:ℂ}(hu:u∈littleFill S.base.left.L)(hv:v∈littleFill S.base.left.L)
    (huN:u≠M.za i)(hvN:v≠M.za i):
    v∈connectedComponentIn (pairCompact hd a (i:ℂ) (j:ℂ) (M.za i))ᶜ u↔
      Ca.J v∈connectedComponentIn (pairCompact hd Ca.a (M.qa i) (M.qa j) (Ca.J (M.za i)))ᶜ (Ca.J u):=by
  obtain ⟨A,B,hAB,hB1,hAi,hBj⟩:=distinct_phases_ordered_angles (M.unit i) (M.unit j)
    (fun he=>hij (Subtype.ext he))
  obtain ⟨P,Q,hPQ,hQ1,hPi,hQj⟩:=distinct_phases_ordered_angles (M.qaUnit i) (M.qaUnit j)
    (fun he=>hij (M.qaInj he))
  have hA:A∈landingAngles d hd a (M.za i):=by
    change Tendsto (rayPt _ a (phaseAngle A)) _ _
    rw [hAi];exact M.zaLand i
  have hB:B∈landingAngles d hd a (M.za i):=by
    change Tendsto (rayPt _ a (phaseAngle B)) _ _
    rw [hBj,hStar];exact M.zaLand j
  have hP:P∈landingAngles d hd Ca.a (Ca.J (M.za i)):=by
    change Tendsto (rayPt _ Ca.a (phaseAngle P)) _ _
    rw [hPi];exact M.qaLand i
  have hQ:Q∈landingAngles d hd Ca.a (Ca.J (M.za i)):=by
    change Tendsto (rayPt _ Ca.a (phaseAngle Q)) _ _
    rw [hQj,hStar];exact M.qaLand j
  have hAP:Tendsto (fun t=>globalPhi d hd Ca.a (Ca.J (physicalStrip hd a (t,A)))) (𝓝[>]0) (𝓝 (phaseAngle P)):=by
    simp only [physicalStrip_eq_angle_ray,hAi,hPi];exact M.qaLim i
  have hBQ:Tendsto (fun t=>globalPhi d hd Ca.a (Ca.J (physicalStrip hd a (t,B)))) (𝓝[>]0) (𝓝 (phaseAngle Q)):=by
    simp only [physicalStrip_eq_angle_ray,hBj,hQj];exact M.qaLim j
  have hSub:littleFill S.base.left.L⊆S.base.left.L.V:=(littleFill_subset_U _).trans (subset_closure.trans S.base.left.L.closureIn)
  have hK:littleFill S.base.left.L⊆filledJuliaSet d a:=fun z hz=>littleCycle_subset_filled S.base.hn _
    (mem_littleCycle.2 ⟨0,S.base.hn,z,hz,rfl⟩)
  have huM:Ca.J u∈filledJuliaSet d Ca.a:=Ca.Img ▸ mem_image_of_mem Ca.J hu
  have hvM:Ca.J v∈filledJuliaSet d Ca.a:=Ca.Img ▸ mem_image_of_mem Ca.J hv
  have huMN:Ca.J u≠Ca.J (M.za i):=fun h=>huN (Ca.Ji (hSub hu) (hSub (M.zaK i)) h)
  have hvMN:Ca.J v≠Ca.J (M.za i):=fun h=>hvN (Ca.Ji (hSub hv) (hSub (M.zaK i)) h)
  have hPhysical:=actual_compact_pair_same_side_iff hd ha.1 hAB hB1 hA hB (hK hu) (hK hv) huN hvN
  have hModel:=actual_compact_pair_same_side_iff hd Ca.ha.1 hPQ hQ1 hP hQ huM hvM huMN hvMN
  have hIntrinsic:=actual_intrinsic_same_side_iff hd S.base.hn ha S.base.left Ca (M.zaK i) hu hv
    huN hvN hAB hB1 hPQ hQ1 hA hB hP hQ hAP hBQ
  rw [hAi,hBj] at hPhysical
  rw [hPi,hQj] at hModel
  exact hPhysical.trans (hIntrinsic.trans hModel.symm)

theorem actual_left_graph_all_points_component {d n m:ℕ}(hd:2≤d)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b n}{Ca:ModelChart S.base.left}{Cb:ModelChart S.base.right}
    (M:PairedPuzzleMarking S Ca Cb x y m)(hX:M.X.Nonempty)
    {u v:ℂ}(hu:u∈littleFill S.base.left.L)(hv:v∈littleFill S.base.left.L)
    (huN:∀i:M.X,u≠M.za i)(hvN:∀i:M.X,v≠M.za i):
    v∈connectedComponentIn (finiteCompactGraph hd a (fun i:M.X=>(i:ℂ)) M.za)ᶜ u↔
      Ca.J v∈connectedComponentIn (finiteCompactGraph hd Ca.a M.qa (Ca.J∘M.za))ᶜ (Ca.J u):=by
  classical
  letI:Fintype M.X:=M.Fin.fintype
  let chooseAt(p:ℂ):M.X:=if h:∃i:M.X,M.za i=p then Classical.choose h else ⟨Classical.choose hX,Classical.choose_spec hX⟩
  let base(i:M.X):M.X:=chooseAt (M.za i)
  have hBase(i:M.X):M.za (base i)=M.za i:=by
    have h:∃j:M.X,M.za j=M.za i:=⟨i,rfl⟩
    simp only [base,chooseAt,dif_pos h]
    exact Classical.choose_spec h
  have hEq(i j:M.X)(h:M.za i=M.za j):base i=base j:=congrArg chooseAt h
  let s:Finset M.X:=Finset.univ.filter (fun i=>i≠base i)
  have hCover(i:M.X):i∈s∨∃j∈s,base j=i:=by
    by_cases he:i=base i
    · obtain ⟨j,hji,hj⟩:=M.two i
      have hB:base j=i:=(hEq j i hj).trans he.symm
      have hjs:j∈s:=by simp only [s,Finset.mem_filter,Finset.mem_univ,true_and,hB];exact hji
      exact Or.inr ⟨j,hjs,hB⟩
    · exact Or.inl (by simp [s,he])
  have hs:s.Nonempty:=by
    obtain ⟨u,hu⟩:=hX
    rcases hCover ⟨u,hu⟩ with h|⟨j,hj,_⟩
    · exact ⟨_,h⟩
    · exact ⟨j,hj⟩
  have hSub:littleFill S.base.left.L⊆S.base.left.L.V:=(littleFill_subset_U _).trans (subset_closure.trans S.base.left.L.closureIn)
  have hGP:=actual_compact_graph_same_component_iff hd ha.1 (fun i:M.X=>(i:ℂ)) M.za M.unit Subtype.val_injective M.zaLand
    base hBase hEq s hs hCover (a:=u) (b:=v)
  have hGM:=actual_compact_graph_same_component_iff hd Ca.ha.1 M.qa (Ca.J∘M.za) M.qaUnit M.qaInj M.qaLand
    base (fun i=>congrArg Ca.J (hBase i))
    (fun i j h=>hEq i j (Ca.Ji (hSub (M.zaK i)) (hSub (M.zaK j)) h)) s hs hCover
    (a:=Ca.J u) (b:=Ca.J v)
  rw [hGP,hGM]
  constructor
  · intro h i hi
    have hNe:i≠base i:=(Finset.mem_filter.1 hi).2
    exact (actual_left_pair_all_points_component hd ha M hNe (hBase i).symm hu hv (huN i) (hvN i)).1 (h i hi)
  · intro h i hi
    have hNe:i≠base i:=(Finset.mem_filter.1 hi).2
    exact (actual_left_pair_all_points_component hd ha M hNe (hBase i).symm hu hv (huN i) (hvN i)).2 (h i hi)


/-- At arbitrary strictly positive heights, physical finite cuts
and the model cuts induce exactly the same component partition on all
unmarked points of the actual entire little filled set. -/
theorem actual_left_slit_all_points_component {d n m:ℕ}(hd:2≤d)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b n}{Ca:ModelChart S.base.left}{Cb:ModelChart S.base.right}
    (M:PairedPuzzleMarking S Ca Cb x y m)(hX:M.X.Nonempty)
    {T R:ℝ}(hT:0<T)(hR:0<R)
    {u v:ℂ}(hu:u∈littleFill S.base.left.L)(hv:v∈littleFill S.base.left.L)
    (huN:∀i:M.X,u≠M.za i)(hvN:∀i:M.X,v≠M.za i):
    v∈connectedComponentIn (puzzleRegion hd a M.X T) u↔
      Ca.J v∈connectedComponentIn (puzzleRegion hd Ca.a
        (pulledPhases d m (actualLandedPhases d hd Ca.a (Ca.J x))) R) (Ca.J u):=by
  have hK:littleFill S.base.left.L⊆filledJuliaSet d a:=fun z hz=>littleCycle_subset_filled S.base.hn _
    (mem_littleCycle.2 ⟨0,S.base.hn,z,hz,rfl⟩)
  have hSub:littleFill S.base.left.L⊆S.base.left.L.V:=(littleFill_subset_U _).trans (subset_closure.trans S.base.left.L.closureIn)
  have huM:Ca.J u∈filledJuliaSet d Ca.a:=Ca.Img ▸ mem_image_of_mem Ca.J hu
  have hvM:Ca.J v∈filledJuliaSet d Ca.a:=Ca.Img ▸ mem_image_of_mem Ca.J hv
  have huMN(i:M.X):Ca.J u≠Ca.J (M.za i):=fun h=>huN i (Ca.Ji (hSub hu) (hSub (M.zaK i)) h)
  have hRange:range (fun i:M.X=>(i:ℂ))=M.X:=by ext v;simp
  -- The finite marked component relation is independent of the
  -- chosen positive cap height on all points of the filled set.
  obtain hDiff:=actual_left_graph_all_points_component hd ha M hX hu hv huN hvN
  -- Use the actual variable-height graph equivalence/height comparison.
  have hP:=actual_compact_graph_component_eq_slit hd ha.1 (fun i:M.X=>(i:ℂ)) M.za M.unit M.zaLand (hK hu) huN
  have hM:=actual_compact_graph_component_eq_slit hd Ca.ha.1 M.qa (Ca.J∘M.za) M.qaUnit M.qaLand huM huMN
  rw [hRange] at hP
  rw [M.qaRange] at hM
  rw [hP,hM] at hDiff
  have hAF:∀z∈M.X,‖z‖=1:=fun z hz=>M.unit ⟨z,hz⟩
  have hAL:∀z∈M.X,∃v:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a z) (𝓝[>]0) (𝓝 v):=
    fun z hz=>⟨M.za ⟨z,hz⟩,M.zaLand ⟨z,hz⟩⟩
  have hMfinite:(range M.qa).Finite:=by
    letI:Fintype M.X:=M.Fin.fintype
    exact finite_range _
  have hMF:∀z∈range M.qa,‖z‖=1:=by rintro _ ⟨i,rfl⟩;exact M.qaUnit i
  have hML:∀z∈range M.qa,∃v:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) Ca.a z) (𝓝[>]0) (𝓝 v):=by
    rintro _ ⟨i,rfl⟩;exact ⟨Ca.J (M.za i),M.qaLand i⟩
  have hAheight:=actual_puzzle_phase_family_any_height hd ha.1 M.Fin hAF hAL
    (hK hu) (hK hv) hT one_pos
  have hMheight:=actual_puzzle_phase_family_any_height hd Ca.ha.1 hMfinite hMF hML huM hvM one_pos hR
  rw [M.qaRange] at hMheight
  exact hAheight.trans (hDiff.trans hMheight)

end GeneralMultibrot.ActualAllPointRelativePuzzleTransfer
