/- Actual nontrivial physical source segment class quotient and its unique projected support. Original unbuilt drafts SHA archived. All namespace declarations preserved. -/
module
public import GeneralMultibrot.PrimitiveProperHomotopyTails
public import GeneralMultibrot.PrimitiveActualLowSystem
public import GeneralMultibrot.ActualPrimitiveCanonicalHomotopyIff
public import GeneralMultibrot.ActualPrimitiveProjectedNontrivial
public import GeneralMultibrot.ActualPrimitivePhysicalGapPaths
@[expose] public section
/- Preserved original source: ActualPrimitiveProperClassEquiv.lean -/
section
noncomputable section
open Set Filter Topology Function
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveProperHomotopyTails
open scoped Classical
namespace GeneralMultibrot.ActualPrimitiveProperClassEquiv
set_option maxHeartbeats 2500000
local notation "I"=>unitInterval

variable {Y:Type}[TopologicalSpace Y][T2Space Y][CompactlyCoherentSpace Y]

theorem phom_refl {α:J→Y}(hp:IsProperMap α):PHom α α:=by
  let F:I×J→Y:=α∘Prod.snd
  have hF:IsProperMap F:=by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hp.continuous.comp continuous_snd,fun K hK=>?_⟩
    have he:F ⁻¹' K=(univ:Set I)×ˢ(α ⁻¹' K):=by ext q;simp [F]
    rw [he]
    exact isCompact_univ.prod (hp.isCompact_preimage hK)
  exact ⟨F,hF,fun _=>rfl,fun _=>rfl⟩

theorem phom_symm {α β:J→Y}(h:PHom α β):PHom β α:=by
  obtain ⟨F,hF,h0,h1⟩:=h
  let R:I×J≃ₜI×J:=unitInterval.symmHomeomorph.prodCongr (Homeomorph.refl J)
  refine ⟨F∘R,hF.comp R.isProperMap,?_,?_⟩
  · intro t;change F (unitInterval.symm 0,t)=β t;simpa using h1 t
  · intro t;change F (unitInterval.symm 1,t)=α t;simpa using h0 t

theorem phom_trans {α β γ:J→Y}(hα:PHom α β)(hβ:PHom β γ):PHom α γ:=by
  obtain ⟨F,hF,hF0,hF1⟩:=hα
  obtain ⟨G,hG,hG0,hG1⟩:=hβ
  let u:I→I:=fun s=>⟨min 1 (2*(s:ℝ)),le_min zero_le_one (mul_nonneg (by norm_num) s.2.1),min_le_left _ _⟩
  let v:I→I:=fun s=>⟨max 0 (2*(s:ℝ)-1),le_max_left _ _,max_le zero_le_one (by linarith [s.2.2])⟩
  have hu:Continuous u:=by unfold u;fun_prop
  have hv:Continuous v:=by unfold v;fun_prop
  let A:Set (I×J):={q|(q.1:ℝ)≤1/2}
  let B:Set (I×J):={q|1/2≤(q.1:ℝ)}
  have hAc:IsClosed A:=isClosed_Iic.preimage (continuous_subtype_val.comp continuous_fst)
  have hBc:IsClosed B:=isClosed_Ici.preimage (continuous_subtype_val.comp continuous_fst)
  let F':I×J→Y:=fun q=>F (u q.1,q.2)
  let G':I×J→Y:=fun q=>G (v q.1,q.2)
  have hFc:Continuous F':=hF.continuous.comp ((hu.comp continuous_fst).prodMk continuous_snd)
  have hGc:Continuous G':=hG.continuous.comp ((hv.comp continuous_fst).prodMk continuous_snd)
  let H:=A.piecewise F' G'
  have hH_A:EqOn H F' A:=fun q hq=>piecewise_eq_of_mem _ _ _ hq
  have hH_B:EqOn H G' B:=by
    intro q hq
    by_cases ha:q∈A
    · rw [hH_A ha]
      have he:(q.1:ℝ)=1/2:=le_antisymm ha hq
      have hU:u q.1=1:=Subtype.ext (by simp [u,he])
      have hV:v q.1=0:=Subtype.ext (by simp [v,he])
      change F (u q.1,q.2)=G (v q.1,q.2)
      rw [hU,hV,hF1,hG0]
    · exact piecewise_eq_of_notMem _ _ _ ha
  have hCover:A∪B=univ:=by
    ext q;change ((q.1:ℝ)≤1/2∨1/2≤(q.1:ℝ))↔True
    exact ⟨fun _=>trivial,fun _=>le_total _ _⟩
  have hHc:Continuous H:=by
    apply continuousOn_univ.1
    rw [←hCover]
    exact ContinuousOn.union_of_isClosed (hFc.continuousOn.congr hH_A) (hGc.continuousOn.congr hH_B) hAc hBc
  let m:I×J→I×J:=fun q=>(⟨(q.1:ℝ)/2,by linarith [q.1.2.1],by linarith [q.1.2.2]⟩,q.2)
  let n:I×J→I×J:=fun q=>(⟨((q.1:ℝ)+1)/2,by linarith [q.1.2.1],by linarith [q.1.2.2]⟩,q.2)
  have hm:Continuous m:=by unfold m;fun_prop
  have hn:Continuous n:=by unfold n;fun_prop
  have hHm(q:I×J):H (m q)=F q:=by
    have hqm:m q∈A:=by change (q.1:ℝ)/2≤1/2;linarith [q.1.2.2]
    rw [hH_A hqm]
    have he:u (m q).1=q.1:=Subtype.ext (by change min 1 (2*((q.1:ℝ)/2))=(q.1:ℝ);rw [show 2*((q.1:ℝ)/2)=(q.1:ℝ) by ring,min_eq_right q.1.2.2])
    change F (u (m q).1,q.2)=F q
    rw [he]
  have hHn(q:I×J):H (n q)=G q:=by
    have hqn:n q∈B:=by change 1/2≤((q.1:ℝ)+1)/2;linarith [q.1.2.1]
    rw [hH_B hqn]
    have he:v (n q).1=q.1:=Subtype.ext (by change max 0 (2*(((q.1:ℝ)+1)/2)-1)=(q.1:ℝ);rw [show 2*(((q.1:ℝ)+1)/2)-1=(q.1:ℝ) by ring,max_eq_right q.1.2.1])
    change G (v (n q).1,q.2)=G q
    rw [he]
  have hHp:IsProperMap H:=by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hHc,fun K hK=>?_⟩
    have hEq:H ⁻¹' K=m '' (F ⁻¹' K)∪n '' (G ⁻¹' K):=by
      ext q
      constructor
      · intro hq
        by_cases hA:q∈A
        · left
          let t: I×J:=(u q.1,q.2)
          have ht:F t∈K:=by change H q∈K at hq;rw [hH_A hA] at hq;exact hq
          have hM:m t=q:=by
            apply Prod.ext
            · apply Subtype.ext
              change (min 1 (2*(q.1:ℝ)))/2=(q.1:ℝ)
              rw [min_eq_right (by change (q.1:ℝ)≤1/2 at hA;linarith)]
              ring
            · rfl
          exact ⟨t,ht,hM⟩
        · right
          have hB:q∈B:=by change ¬(q.1:ℝ)≤1/2 at hA;exact (lt_of_not_ge hA).le
          let t:I×J:=(v q.1,q.2)
          have ht:G t∈K:=by change H q∈K at hq;rw [hH_B hB] at hq;exact hq
          have hN:n t=q:=by
            apply Prod.ext
            · apply Subtype.ext
              change (max 0 (2*(q.1:ℝ)-1)+1)/2=(q.1:ℝ)
              rw [max_eq_right (by change 1/2≤(q.1:ℝ) at hB;linarith)]
              ring
            · rfl
          exact ⟨t,ht,hN⟩
      · rintro (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
        · change H (m t)∈K;rw [hHm];exact ht
        · change H (n t)∈K;rw [hHn];exact ht
    rw [hEq]
    exact ((hF.isCompact_preimage hK).image hm).union ((hG.isCompact_preimage hK).image hn)
  refine ⟨H,hHp,?_,?_⟩
  · intro t
    have he:m (0,t)=(0,t):=by apply Prod.ext;exact Subtype.ext (by norm_num [m]);rfl
    rw [←he,hHm,hF0]
  · intro t
    have he:n (1,t)=(1,t):=by apply Prod.ext;exact Subtype.ext (by norm_num [n]);rfl
    rw [←he,hHn,hG1]

end GeneralMultibrot.ActualPrimitiveProperClassEquiv

end
/- Preserved original source: ActualPrimitiveSourceSegmentClasses.lean -/
section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveProperClassEquiv GeneralMultibrot.PrimitiveCanonicalProperClass
namespace GeneralMultibrot.ActualPrimitiveSourceSegmentClasses
set_option maxHeartbeats 2500000

variable {D:Type}{Y:Set ℂ}{N:Option D→Filter ℂ}{P:Option D→ℂ→ℂ}{h:Option D→ℝ}
    (H:Sys Y N P h)(L:LowSystem H)

structure GenuineSegment (H:Sys Y N P h)(L:LowSystem H) where
  path:J→Y
  proper:IsProperMap path
  nontriv:¬PTriv path
  src:D
  tgt:Option D
  start:∀ε>0,∃r>0,∀t:J,(t:ℝ)<r→(path t:ℂ)∈P (some src) '' S ε
  finish:∀ε>0,∃r>0,∀t:J,1-r<(t:ℝ)→(path t:ℂ)∈P tgt '' S ε

/-- Homotopy preserves both actual physical collar ends. -/
theorem actual_segment_ends_preserved (s t:GenuineSegment H L)(he:PHom s.path t.path):
    s.src=t.src∧s.tgt=t.tgt:=by
  obtain ⟨G,hG,hG0,hG1⟩:=he
  have hCov:(K H L)ᶜ⊆⋃i,O H L i:=by rw [K,compl_compl]
  obtain ⟨δ,hδ,hD⟩:=proper_uniform_low (O H L) (Oopen H L) (Odisj H L) (Kcompact H L) hCov hG (some s.src)
    (by obtain ⟨r,hr,hR⟩ :=s.start (L.k (some s.src)) (L.pos _);exact ⟨r,hr,fun u hu=>by rw [hG0];exact hR u hu⟩)
  obtain ⟨ε,hε,hE⟩:=proper_uniform_high (O H L) (Oopen H L) (Odisj H L) (Kcompact H L) hCov hG s.tgt
    (by obtain ⟨r,hr,hR⟩:=s.finish (L.k s.tgt) (L.pos _);exact ⟨r,hr,fun u hu=>by rw [hG0];exact hR u hu⟩)
  obtain ⟨r,hr,hR⟩:=t.start (L.k (some t.src)) (L.pos _)
  obtain ⟨q,hq,hQ⟩:=t.finish (L.k t.tgt) (L.pos _)
  obtain ⟨u,hu,hu'⟩:=choose_low_time hδ hr
  obtain ⟨v,hv,hv'⟩:=choose_high_time hε hq
  have hs₀:t.path u∈O H L (some s.src):=hG1 u ▸ hD 1 u hu
  have hs₁:t.path v∈O H L s.tgt:=hG1 v ▸ hE 1 v hv
  have hSame₀:some s.src=some t.src:=by
    by_contra hn;exact disjoint_left.1 (Odisj H L hn) hs₀ (hR u hu')
  have hSame₁:s.tgt=t.tgt:=by
    by_contra hn;exact disjoint_left.1 (Odisj H L hn) hs₁ (hQ v hv')
  exact ⟨Option.some.inj hSame₀,hSame₁⟩

def segmentSetoid:Setoid (GenuineSegment H L) where
  r s t:=PHom s.path t.path
  iseqv:=⟨fun s=>phom_refl s.proper,fun h=>phom_symm h,fun h k=>phom_trans h k⟩

def Seg:=Quotient (segmentSetoid H L)

def src:Seg H L→D:=Quotient.lift GenuineSegment.src (fun s t he=>(actual_segment_ends_preserved H L s t he).1)
def tgt:Seg H L→Option D:=Quotient.lift GenuineSegment.tgt (fun s t he=>(actual_segment_ends_preserved H L s t he).2)

def mk (s:GenuineSegment H L):Seg H L:=Quotient.mk _ s

@[simp] theorem mk_src(s:GenuineSegment H L):src H L (mk H L s)=s.src:=rfl
@[simp] theorem mk_tgt(s:GenuineSegment H L):tgt H L (mk H L s)=s.tgt:=rfl

/-- Exact distinctness criterion against any common genuine proper
path; this is the hypothesis in physical lift-degree counting. -/
theorem segment_distinct_no_common (s t:GenuineSegment H L)(hDistinct:mk H L s≠mk H L t):
    ¬∃γ:J→Y,PHom s.path γ∧PHom t.path γ:=by
  rintro ⟨γ,hS,hT⟩
  exact hDistinct (Quotient.sound (phom_trans hS (phom_symm hT)))

end GeneralMultibrot.ActualPrimitiveSourceSegmentClasses

end

/- Preserved original source: ActualPrimitiveProjectedSegmentClasses.lean -/
section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveProperClassEquiv
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.ActualPrimitiveCanonicalHomotopyIff GeneralMultibrot.ActualPrimitiveProjectedNontrivial
namespace GeneralMultibrot.ActualPrimitiveProjectedSegmentClasses
set_option maxHeartbeats 3000000

variable {D:Type}{X:Set ℂ}{N:Option D→Filter ℂ}{P:Option D→ℂ→ℂ}{h:Option D→ℝ}
    (H:Sys X N P h)(L:LowSystem H)
variable {ι A:Type}{Y:Set ℂ}{V:ι→Filter ℂ}{Q:ι→ℂ→ℂ}{k:ι→ℝ}
    (G:Sys Y V Q k)(R:LowSystem G)(q:X→Y)(hq:IsProperMap q)
    (b:A→Arc Q k)(hneq:∀α β,α≠β→¬(b α).Eqv (b β))

/-- A true source segment projects to an orientation iff its
actual projected path is properly homotopic to an actual canonical
path with that orientation. -/
def projects (s:GenuineSegment H L)(α:A):Prop:=
  ∃B:MarkedPath (Y:=Y) (b α),PHom (q∘s.path) B.path

include hq in
/-- Genuine candidate class is invariant under source proper homotopy. -/
theorem projects_invariant {s t:GenuineSegment H L}(hST:PHom s.path t.path)(α:A):
    projects H L q b s α↔projects H L q b t α:=by
  have hP:=proper_map_phom hq hST
  constructor
  · rintro ⟨B,hB⟩
    exact ⟨B,phom_trans (phom_symm hP) hB⟩
  · rintro ⟨B,hB⟩
    exact ⟨B,phom_trans hP hB⟩

include G R hneq in
/-- The true oriented support representatives are inequivalent;
therefore at most one can occur as the projected class. -/
theorem projects_unique (hYo:IsOpen Y)(s:GenuineSegment H L){α β:A}
    (hα:projects H L q b s α)(hβ:projects H L q b s β):α=β:=by
  obtain ⟨B,hB⟩:=hα
  obtain ⟨C,hC⟩:=hβ
  by_contra hn
  exact hneq α β hn (actual_homotopy_eqv G R hYo B C (phom_trans (phom_symm hB) hC))

/-- Literal selected support class, none iff no candidate class. -/
def rawProj (s:GenuineSegment H L):Option A:=by
  classical
  exact if h:∃α,projects H L q b s α then some (Classical.choose h) else none

include G R hneq in
theorem rawProj_some_iff (hYo:IsOpen Y)(s:GenuineSegment H L)(α:A):
    rawProj H L q b s=some α↔projects H L q b s α:=by
  classical
  by_cases hA:∃α,projects H L q b s α
  · rw [rawProj,dif_pos hA]
    constructor
    · intro he
      exact Option.some.inj he ▸ Classical.choose_spec hA
    · intro he
      exact congrArg some (projects_unique H L G R q b hneq hYo s (Classical.choose_spec hA) he)
  · rw [rawProj,dif_neg hA]
    constructor
    · intro he;cases he
    · intro he;exact False.elim (hA ⟨α,he⟩)

include G R hq hneq in
theorem rawProj_invariant (hYo:IsOpen Y){s t:GenuineSegment H L}(hST:PHom s.path t.path):
    rawProj H L q b s=rawProj H L q b t:=by
  cases hs:rawProj H L q b s with
  |none=>
    cases ht:rawProj H L q b t with
    |none=>rfl
    |some α=>
      have hT:projects H L q b t α:=(rawProj_some_iff H L G R q b hneq hYo t α).1 ht
      have hS:projects H L q b s α:=(projects_invariant H L q hq b hST α).2 hT
      have he:rawProj H L q b s=some α:=(rawProj_some_iff H L G R q b hneq hYo s α).2 hS
      rw [hs] at he;cases he
  |some α=>
    have hS:projects H L q b s α:=(rawProj_some_iff H L G R q b hneq hYo s α).1 hs
    have hT:projects H L q b t α:=(projects_invariant H L q hq b hST α).1 hS
    exact ((rawProj_some_iff H L G R q b hneq hYo t α).2 hT).symm

include G R hq hneq in
def proj (hYo:IsOpen Y):Seg H L→Option A:=
  Quotient.lift (rawProj H L q b) (fun _ _ he=>rawProj_invariant H L G R q hq b hneq hYo he)

/-- A literal marked physical path cannot be in a forbidden selected
class unless the actual source quotient projects to that class. -/
theorem actual_marked_projected_path_selects (hYo:IsOpen Y)(s:GenuineSegment H L)(α:A)
    (B:MarkedPath (Y:=Y) (b α))(hB:B.path=q∘s.path):
    proj H L G R q hq b hneq hYo (mk H L s)=some α:=by
  change rawProj H L q b s=some α
  apply (rawProj_some_iff H L G R q b hneq hYo s α).2
  exact ⟨B,hB.symm ▸ phom_refl (hq.comp s.proper)⟩

/-- Proper target class equality keeps any actual initial and
terminal collar labels, including its exterior end. -/
theorem actual_projected_end_labels {α β:J→Y}{e f:ι}
    (hST:PHom α β)
    (hS:∃r>0,∀t:J,(t:ℝ)<r→α t∈O G R e)
    (hT:∃r>0,∀t:J,(t:ℝ)<r→β t∈O G R f):e=f:=by
  obtain ⟨F,hF,hF0,hF1⟩:=hST
  have hCov:(K G R)ᶜ⊆⋃i,O G R i:=by rw [K,compl_compl]
  obtain ⟨δ,hδ,hD⟩:=proper_uniform_low (O G R) (Oopen G R) (Odisj G R) (Kcompact G R) hCov hF e
    (by obtain ⟨r,hr,hR⟩:=hS;exact ⟨r,hr,fun t ht=>by rw [hF0];exact hR t ht⟩)
  obtain ⟨r,hr,hR⟩:=hT
  obtain ⟨t,ht,ht'⟩:=choose_low_time hδ hr
  by_contra hn
  exact disjoint_left.1 (Odisj G R hn) (hF1 t ▸ hD 1 t ht) (hR t ht')

theorem actual_projected_finish_labels {α β:J→Y}{e f:ι}
    (hST:PHom α β)
    (hS:∃r>0,∀t:J,1-r<(t:ℝ)→α t∈O G R e)
    (hT:∃r>0,∀t:J,1-r<(t:ℝ)→β t∈O G R f):e=f:=by
  obtain ⟨F,hF,hF0,hF1⟩:=hST
  have hCov:(K G R)ᶜ⊆⋃i,O G R i:=by rw [K,compl_compl]
  obtain ⟨δ,hδ,hD⟩:=proper_uniform_high (O G R) (Oopen G R) (Odisj G R) (Kcompact G R) hCov hF e
    (by obtain ⟨r,hr,hR⟩:=hS;exact ⟨r,hr,fun t ht=>by rw [hF0];exact hR t ht⟩)
  obtain ⟨r,hr,hR⟩:=hT
  obtain ⟨t,ht,ht'⟩:=choose_high_time hδ hr
  by_contra hn
  exact disjoint_left.1 (Odisj G R hn) (hF1 t ▸ hD 1 t ht) (hR t ht')

include G R hq hneq in
/-- The selected class endpoints agree with the true projected
physical endpoints. This is exactly the source and target mark
identity used by Base.proj_src and Base.proj_tgt. -/
theorem actual_segment_projection_marks (hYo:IsOpen Y)(s:GenuineSegment H L)(α:A)
    (hSel:proj H L G R q hq b hneq hYo (mk H L s)=some α)
    (e f:ι)
    (hStart:∃r>0,∀t:J,(t:ℝ)<r→q (s.path t)∈O G R e)
    (hFinish:∃r>0,∀t:J,1-r<(t:ℝ)→q (s.path t)∈O G R f):
    (b α).e=e∧(b α).f=f:=by
  change rawProj H L q b s=some α at hSel
  obtain ⟨B,hB⟩:=(rawProj_some_iff H L G R q b hneq hYo s α).1 hSel
  exact ⟨(actual_projected_end_labels G R hB hStart (start_collar G R B)).symm,
    (actual_projected_finish_labels G R hB hFinish (finish_collar G R B)).symm⟩

end GeneralMultibrot.ActualPrimitiveProjectedSegmentClasses

end

/- Preserved original source: ActualPrimitiveCompleteSourceSegment.lean -/
section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveSourceSegmentClasses
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths
namespace GeneralMultibrot.ActualPrimitiveCompleteSourceSegment
set_option maxHeartbeats 1800000

variable {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys (physicalDomain U K) (physicalF U K) P h)(L:LowSystem H)
    (E:EndExhaustion (U:=U) (K:=K) P h)

def actual_completed_source_segment (γ:C(unitInterval,ℂ))
    (hγ:∀t:unitInterval,t≠0→t≠1→γ t∈physicalDomain U K)
    (e:Fin p)(f:Option (Fin p))(hE:γ 0∈endBoundary U K (some e))(hF:γ 1∈endBoundary U K f)
    (hNon:¬PTriv (gapPath γ hγ)):GenuineSegment H L:=by
  obtain ⟨hS,hT⟩:=actual_gap_low_tails E γ hγ (some e) f hE hF
  exact {
    path:=gapPath γ hγ
    proper:=actual_complete_gap_proper γ hγ (endBoundary_outside (some e) hE) (endBoundary_outside f hF)
    nontriv:=hNon
    src:=e
    tgt:=f
    start:=hS
    finish:=hT }

@[simp] theorem actual_completed_source_segment_path (γ:C(unitInterval,ℂ))
    (hγ:∀t:unitInterval,t≠0→t≠1→γ t∈physicalDomain U K)
    (e:Fin p)(f:Option (Fin p))(hE:γ 0∈endBoundary U K (some e))(hF:γ 1∈endBoundary U K f)
    (hNon:¬PTriv (gapPath γ hγ)):
    (actual_completed_source_segment H L E γ hγ e f hE hF hNon).path=gapPath γ hγ:=rfl

end GeneralMultibrot.ActualPrimitiveCompleteSourceSegment

end
