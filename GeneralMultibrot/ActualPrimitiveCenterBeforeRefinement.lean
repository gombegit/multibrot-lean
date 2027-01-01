/- RECONSTRUCTED AFTER CLOUD RECOVERY, unverified. The actual
defining center marking and finitely many broad physical collar
buffers are selected before one common true source smoothing. -/
module
public import GeneralMultibrot.ActualPrimitiveCoarseUpperCore
public import GeneralMultibrot.ActualPrimitiveCenterBufferPreselectionRecovery
public import GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
public import GeneralMultibrot.CenterPrimitiveLevelExterior
@[expose] public section
noncomputable section
open Set Topology Filter Metric Function
open GeneralMultibrot GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPrimitiveCoarseCoreLabels
open GeneralMultibrot.ActualPrimitiveCoreNesting GeneralMultibrot.ActualPrimitiveOriginalCoreComponents
open GeneralMultibrot.ActualPrimitiveUniformCoreCutoff GeneralMultibrot.ActualPrimitiveRefinedDiskEquivalence
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualCycleDiagram
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap GeneralMultibrot.ActualPrimitiveMarkedCollapse
open GeneralMultibrot.ActualPrimitiveCenterBufferPreselectionRecovery
namespace GeneralMultibrot.ActualPrimitiveCenterBeforeRefinement
set_option Elab.async false
set_option maxHeartbeats 3400000
variable {d p τ:ℕ}[NeZero p]{a c:ℂ}{Tm:ℕ→Marked d p c}
def Ktarget (R:MarkedReturnData d p c):Set ℂ:=un p (fun i:ℕ=>(criticalIter d c)^[i] ''littleFill R.L)
def Kcenter (d p:ℕ)(a:ℂ):Set ℂ:=un p (fun i:ℕ=>closure (GeneralMultibrot.CenterPrimitiveHull.U d a i))
lemma target_union_eq(R:MarkedReturnData d p c):Ktarget R=⋃i:Fin p,phaseCore R i:=by
  ext z
  constructor
  · rintro ⟨i,hi,hz⟩
    exact mem_iUnion.2 ⟨⟨i,hi⟩,hz⟩
  · intro hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    exact ⟨i.val,i.isLt,hi⟩
lemma target_core_eq(R:MarkedReturnData d p c)(t:ℕ):
    core (criticalIter d c) (Ktarget R) t=coreLevel (d:=d) (c:=c) (K:=phaseCore R) t:=by
  simp only [core,target_union_eq,coreLevel]
abbrev TopLabel (R:MarkedReturnData d p c)(t:ℕ):=↥(oldLabels (d:=d) (c:=c) (K:=phaseCore R)
  (fun Y:↥(Marked.level (Tm 0) (τ*p))=>originalCore (M:=Tm) (τ:=τ) Y) t)

variable (R:MarkedReturnData d p c) (Rf:RefiningMarks Tm)
structure CenterBuffers (P:PartTower (criticalIter d a) (Kcenter d p a))
    (Q:PartTower (criticalIter d c) (Ktarget R))
    (marks:MarkedParts (criticalIter d a) (criticalIter d c) (Kcenter d p a) (Ktarget R) P Q) where
  E:∀t:Fin (τ*p+1),Fin (P.P t).n→(ℂ≃ₜℂ)
  r:∀t:Fin (τ*p+1),Fin (P.P t).n→ℝ
  rpos : ∀ t : Fin (τ*p+1), ∀ i : Fin (P.P t).n, 1 < r t i
  coreEq : ∀ t : Fin (τ*p+1), ∀ i : Fin (P.P t).n, E t i '' closedBall 0 1 = (P.P t).E i
  disjoint : ∀ t : Fin (τ*p+1),
    Pairwise (Disjoint on fun i : Fin (P.P t).n => E t i '' closedBall 0 (r t i))
  V : ∀ t : Fin (τ*p+1), Fin (Q.P t).n → Set ℂ
  Vopen : ∀ t : Fin (τ*p+1), ∀ i : Fin (Q.P t).n, IsOpen (V t i)
  Vcore : ∀ t : Fin (τ*p+1), ∀ i : Fin (Q.P t).n, (Q.P t).E i ⊆ V t i
  inverseV : ∀ t : Fin (τ*p+1), ∀ i : Fin (Q.P t).n, ∀ z ∈ V t i \ (Q.P t).E i,
    marks.k t z ∈ E t ((marks.e t).symm i) '' ball 0 (r t ((marks.e t).symm i))

structure Data (k:ℕ) where
  P:PartTower (criticalIter d a) (Kcenter d p a)
  Q:PartTower (criticalIter d c) (Ktarget R)
  marks:MarkedParts (criticalIter d a) (criticalIter d c) (Kcenter d p a) (Ktarget R) P Q
  label:∀t:Fin (τ*p+1),TopLabel (Tm:=Tm) (τ:=τ) R t≃Fin (Q.P t).n
  labelEq : ∀ t : Fin (τ*p+1), ∀ i : TopLabel (Tm:=Tm) (τ:=τ) R t,
    (Q.P t).E (label t i) = originalCore (M:=Tm) (τ:=τ) i.val
  buffer:CenterBuffers (τ:=τ) R P Q marks
  cutoff:∀t:Fin (τ*p+1),∀i:TopLabel (Tm:=Tm) (τ:=τ) R t,∀x (hx:x∈originalCore (M:=Tm) (τ:=τ) i.val),
    closure (refinedDisk (τ:=τ) Rf i.val x hx k).val⊆buffer.V t (label t i)

include Rf in
/-- Generic exact same original component label at every old level,
by actual relative-clopen preservation and actual finite partitions. -/
theorem actual_old_part_equiv (hd:2≤d)(M:PolynomialPhaseNeighborhoods d p c (outerCap d c) (phaseCore R))
    (hK:∀i,IsClosed (phaseCore R i))
    [Finite (↥(Marked.level (Tm 0) (τ*p)))]
    (hTop:coreLevel (d:=d) (c:=c) (K:=phaseCore R) (τ*p)=⋃Y:↥(Marked.level (Tm 0) (τ*p)),originalCore (M:=Tm) (τ:=τ) Y)
    (Q:PartTower (criticalIter d c) (Ktarget R))(t:Fin (τ*p+1)):
    ∃L:TopLabel (Tm:=Tm) (τ:=τ) R t≃Fin (Q.P t).n,
      ∀i,(Q.P t).E (L i)=originalCore (M:=Tm) (τ:=τ) i.val:=by
  classical
  let G:↥(Marked.level (Tm 0) (τ*p))→Set ℂ:=originalCore (M:=Tm) (τ:=τ)
  let J:=Q.P t
  let D:=coreLevel (d:=d) (c:=c) (K:=phaseCore R)
  have hJ:D t=⋃i,J.E i:=(target_core_eq R t).symm.trans J.actual_whole_union
  have hGc(Y:↥(Marked.level (Tm 0) (τ*p))):IsClosed (G Y):=(actual_original_inverse_core (τ:=τ) Rf hd Y).1.isClosed
  have hGcon(Y:↥(Marked.level (Tm 0) (τ*p))):IsPreconnected (G Y):=(actual_original_inverse_core (τ:=τ) Rf hd Y).2.1
  have hGne(Y:↥(Marked.level (Tm 0) (τ*p))):(G Y).Nonempty:=(actual_original_inverse_core (τ:=τ) Rf hd Y).2.2.2.1.nonempty
  have hGd:Pairwise (Disjoint on G):=fun i j h=>
    (actual_level_disjoint (τ:=τ) (T:=Tm 0) h).mono inter_subset_left inter_subset_left
  have hChosen(i:TopLabel (Tm:=Tm) (τ:=τ) R t):∃j:Fin J.n,J.E j=G i.val:=by
    obtain ⟨x,hx⟩:=hGne i.val
    have hxD:x∈D t:=i.property hx
    obtain ⟨j,hj⟩:=mem_iUnion.1 (hJ ▸ hxD)
    have hOld:=actual_core_component_to_level M hK (show (t:ℕ)≤τ*p by omega) hxD
    have hTop':connectedComponentIn (D (τ*p)) x=G i.val:=
      actual_top_core_component G hGc hGcon hGd hTop i.val hx
    have hQ':connectedComponentIn (D t) x=J.E j:=
      actual_top_core_component J.E (fun k=>(J.compact k).isClosed) J.connected J.disj hJ j hj
    exact ⟨j,hQ'.symm.trans (hOld.trans hTop')⟩
  choose j hj using hChosen
  have hInj:Injective j:=by
    intro i i' he
    apply Subtype.ext
    by_contra hn
    obtain ⟨x,hx⟩:=hGne i.val
    have hEq:G i.val=G i'.val:=(hj i).symm.trans (he ▸ hj i')
    exact disjoint_left.1 (hGd hn) hx (hEq ▸ hx)
  have hSurj:Surjective j:=by
    intro u
    obtain ⟨x,hx⟩:=J.nonempty u
    have hxD:x∈D t:=hJ.symm ▸ mem_iUnion.2 ⟨u,hx⟩
    obtain ⟨Y,hY⟩:=mem_iUnion.1 (hTop ▸ actual_coreLevel_mono M (show (t:ℕ)≤τ*p by omega) hxD)
    have hOld:=actual_old_label_dichotomy M G hGc hGcon hGd hTop hK (show (t:ℕ)≤τ*p by omega) Y
    have hYold:G Y⊆D t:=hOld.resolve_right (fun h=>disjoint_left.1 h hY hxD)
    let i:TopLabel (Tm:=Tm) (τ:=τ) R t:=⟨Y,hYold⟩
    refine ⟨i,?_⟩
    by_contra hn
    exact disjoint_left.1 (J.disj hn) ((hj i).symm ▸ hY) hx
  exact ⟨Equiv.ofBijective j ⟨hInj,hSurj⟩,hj⟩

/-- Source refinement is chosen only after the physical center
complement has been marked and all true disk collars preselected.
The still-missing actual marked map/cycle existence is explicit. -/
theorem actual_center_before_refinement (hd:2≤d)
    (M:PolynomialPhaseNeighborhoods d p c (outerCap d c) (phaseCore R))
    (hK:∀i,IsClosed (phaseCore R i))
    [Fintype (↥(Marked.level (Tm 0) (τ*p)))]
    (hTop:coreLevel (d:=d) (c:=c) (K:=phaseCore R) (τ*p)=⋃Y:↥(Marked.level (Tm 0) (τ*p)),originalCore (M:=Tm) (τ:=τ) Y)
    (P:PartTower (criticalIter d a) (Kcenter d p a))
    (Q:PartTower (criticalIter d c) (Ktarget R))
    (MH:MarkedParts (criticalIter d a) (criticalIter d c) (Kcenter d p a) (Ktarget R) P Q)
    (hChart:∀t:Fin (τ*p+1),∀j:Fin (P.P t).n,∃E:ℂ≃ₜℂ,E ''closedBall 0 1=(P.P t).E j):
    ∃m₀:ℕ,∀k≥m₀,Nonempty (Data (τ:=τ) (a:=a) R Rf k):=by
  classical
  choose L hL using fun t:Fin (τ*p+1)=>actual_old_part_equiv (τ:=τ) R Rf hd M hK hTop Q t
  have hBuf(t:Fin (τ*p+1)):Nonempty (Buffer (fun j:Fin (Q.P t).n=>(P.P t).E ((MH.e t).symm j))
      ((Q.P t).E) (MH.k t)):=by
    apply actual_center_buffer
    · exact fun j=>(P.P t).compact _
    · exact fun i j hij=>(P.P t).disj (fun h=>hij ((MH.e t).symm.injective h))
    · exact fun j=>hChart t _
    · intro j O hO hDO
      obtain ⟨V,hV,hKV,hMap⟩:=MH.endB t j O hO hDO
      exact ⟨V,hV,hKV,hMap⟩
  let B(t:Fin (τ*p+1)):=Classical.choice (hBuf t)
  let BC:CenterBuffers (τ:=τ) R P Q MH:={
    E:=fun t i=>(B t).E (MH.e t i)
    r:=fun t i=>(B t).r (MH.e t i)
    rpos:=fun t i=>(B t).rpos (MH.e t i)
    coreEq:=fun t i=>by simpa using (B t).coreEq (MH.e t i)
    disjoint:=fun t i j hij=>(B t).disjoint (fun he=>hij ((MH.e t).injective he))
    V:=fun t=>(B t).V
    Vopen:=fun t=>(B t).Vopen
    Vcore:=fun t=>(B t).Vcore
    inverseV:=fun t i z hz=>by simpa using (B t).inverseV i z hz }
  let Old(t:Fin (τ*p+1)):=oldLabels (d:=d) (c:=c) (K:=phaseCore R) (fun Y:↥(Marked.level (Tm 0) (τ*p))=>originalCore (M:=Tm) (τ:=τ) Y) t
  let O(t:Fin (τ*p+1))(i:↥(Old t)):Set ℂ:=(B t).V (L t i)
  have hO(t:Fin (τ*p+1))(i:↥(Old t)):IsOpen (O t i):=(B t).Vopen _
  have hCore(t:Fin (τ*p+1))(i:↥(Old t)):originalCore (M:=Tm) (τ:=τ) i.val⊆O t i:=hL t i ▸ (B t).Vcore _
  obtain ⟨m₀,hm₀⟩:=actual_all_center_buffers_before_refinement (τ:=τ) Rf hd Old O hO hCore
    (fun _=>univ) (fun _=>isOpen_univ) (fun _=>subset_univ _)
  refine ⟨m₀,fun k hk=>⟨⟨P,Q,MH,L,hL,BC,?_⟩⟩⟩
  intro t i x hx
  exact (hm₀ k hk i.val x hx).2 t i.property
end GeneralMultibrot.ActualPrimitiveCenterBeforeRefinement
