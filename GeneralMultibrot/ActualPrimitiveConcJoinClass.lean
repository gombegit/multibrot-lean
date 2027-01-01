/- RECONSTRUCTED AFTER CLOUD RECOVERY (unverified).
The true fixed-endpoint class of a finite Conc is independent of its
physical connectors when each lies in the same actual closed disk. -/
module
public import GeneralMultibrot.PrimitivePhysicalSegmentDecomposition
public import GeneralMultibrot.PrimitiveFiniteCollars
@[expose] public section
noncomputable section
open Set Topology Metric Complex Function AffineMap
open GeneralMultibrot.PrimitiveKahnSource
namespace GeneralMultibrot.ActualPrimitiveConcJoinClass
set_option Elab.async false
set_option maxHeartbeats 3000000
local notation "I₀"=>unitInterval

section
variable {X:Type*}[TopologicalSpace X] {J:Set X}

theorem concat_start {L:List C(I₀,X)} {b:C(I₀,X)}(h:Conc J L b):
    ∀a,L.head?=some a→b 0=a 0:=by
  cases h <;> intro q hq
  · simp at hq
    simpa [hq]
  · simp at hq
    simp [glue_zero,hq]

theorem concat_finish {L:List C(I₀,X)} {b:C(I₀,X)}(h:Conc J L b):
    ∀a,L.getLast?=some a→b 1=a 1:=by
  induction h with
  | single a=>intro q hq;simp at hq;simpa [hq]
  | cons a e b L h1 h2 he hb ih=>
    intro q hq
    rw [glue_one]
    exact ih q (by
      cases L with
      | nil=>exact False.elim (hb.ne_nil rfl)
      | cons x L=>simpa only [List.getLast?_cons_cons] using hq)

theorem concat_ends_equal {L:List C(I₀,X)} {b b':C(I₀,X)}(h:Conc J L b)(h':Conc J L b'):
    b 0=b' 0∧b 1=b' 1:=by
  obtain ⟨a,he⟩:∃a,L.head?=some a:=by
    cases L with
    | nil=>exact False.elim (h.ne_nil rfl)
    | cons a L=>exact ⟨a,rfl⟩
  obtain ⟨q,hq⟩:∃q,L.getLast?=some q:=by
    have hh:L.getLast?.isSome:=by simpa using h.ne_nil
    exact Option.isSome_iff_exists.1 hh
  exact ⟨(concat_start h a he).trans (concat_start h' a he).symm,
    (concat_finish h q hq).trans (concat_finish h' q hq).symm⟩

/-- This is a concrete moving join, with the endpoints fixed and all
its values inside the literal newly filled disks. -/
def JoinFact (J:Set X):Prop:=∀e e':C(I₀,X),
  (∀t,e t∈J)→(∀t,e' t∈J)→e 0=e' 0→e 1=e' 1→
  ∃H:C(I₀×I₀,X),(∀t,H (0,t)=e t)∧(∀t,H (1,t)=e' t)∧
    (∀s,H (s,0)=e 0)∧(∀s,H (s,1)=e 1)∧∀z,H z∈J

theorem actual_same_list_family(hJoin:JoinFact J)
    {L:List C(I₀,X)}{b b':C(I₀,X)}(hb:Conc J L b)(hb':Conc J L b'):
    ∃K:C(I₀×I₀,X),K.curry 0=b∧K.curry 1=b'∧∀s,Conc J L (K.curry s):=by
  induction hb generalizing b' with
  | single a=>
    cases hb' with
    | single=>exact ⟨⟨fun z=>a z.2,a.continuous.comp continuous_snd⟩,rfl,rfl,fun _=>Conc.single _⟩
    | cons _ _ _ _ _ _ _ h=>exact False.elim (h.ne_nil rfl)
  | cons a e b L h1 h2 he hb ih=>
    cases hb' with
    | single=>exact False.elim (hb.ne_nil rfl)
    | cons _ e' b' _ h1' h2' he' hb'=>
      obtain ⟨K,hK0,hK1,hKs⟩:=ih hb'
      have hEnds:=concat_ends_equal hb hb'
      have hE0:e 0=e' 0:=h1.symm.trans h1'
      have hE1:e 1=e' 1:=h2.trans (hEnds.1.trans h2'.symm)
      obtain ⟨E,hE0',hE1',hElo,hEhi,hEm⟩:=hJoin e e' he he' hE0 hE1
      have e₁:∀s,a 1=E.curry s 0:=fun s=>h1.trans (hElo s).symm
      have e₂:∀s,E.curry s 1=K.curry s 0:=fun s=>
        (hEhi s).trans (h2.trans (concat_ends_equal hb (hKs s)).1)
      let A:C(I₀×I₀,X):=⟨fun z=>a z.2,a.continuous.comp continuous_snd⟩
      have hc:=g3_cont (Y:=I₀) A.continuous E.continuous K.continuous e₁ e₂
      let G:C(I₀×I₀,X):=⟨fun z=>g3 (A.curry z.1) (E.curry z.1) (K.curry z.1) (3*(z.2:ℝ)-1),
        hc.comp (f:=fun z:I₀×I₀=>(z.1,3*(z.2:ℝ)-1)) (by fun_prop)⟩
      have hG(s:I₀):G.curry s=glue a (E.curry s) (K.curry s) (e₁ s) (e₂ s):=rfl
      refine ⟨G,?_,?_,fun s=>?_⟩
      · ext t
        change g3 a (E.curry 0) (K.curry 0) (3*(t:ℝ)-1)=g3 a e b (3*(t:ℝ)-1)
        rw [show E.curry 0=e from ContinuousMap.ext hE0',hK0]
      · ext t
        change g3 a (E.curry 1) (K.curry 1) (3*(t:ℝ)-1)=g3 a e' b' (3*(t:ℝ)-1)
        rw [show E.curry 1=e' from ContinuousMap.ext hE1',hK1]
      · rw [hG]
        exact Conc.cons _ _ _ _ (e₁ s) (e₂ s) (fun t=>hEm (s,t)) (hKs s)

theorem actual_concat_same_list_hom {F F₁:Set X}(hDis:Disjoint J F)(hFF:F⊆F₁)
    (hJoin:JoinFact J){L:List C(I₀,X)}{b b':C(I₀,X)}
    (hb:Conc J L b)(hb':Conc J L b')(hPr:Proper F b)(hP:∀a∈L,Proper F₁ a):
    Hom F b b':=by
  obtain ⟨K,hK0,hK1,hKs⟩:=actual_same_list_family hJoin hb hb'
  refine hom_iff.2 ⟨K,fun t=>congrFun (congrArg DFunLike.coe hK0) t,
    fun t=>congrFun (congrArg DFunLike.coe hK1) t,fun s=>?_⟩
  have hh:=concat_ends_equal (hKs s) hb
  exact ⟨hh.1.symm ▸ hPr.1,hh.2.symm ▸ hPr.2.1,(hKs s).interior hDis hFF hP⟩
end

variable {ι:Type*}[Finite ι](B:ι→Set ℂ)
variable (hBc:∀i,IsClosed (B i))(hBd:Pairwise (Disjoint on B))
variable (E:∀i,↥(closedBall (0:ℂ) 1)≃ₜ B i)

include hBc hBd in
/-- Any continuous join in the finite disjoint closed disk union stays
in exactly the disk in which it starts. -/
theorem actual_connected_join_in_disk(e:C(I₀,ℂ))(hE:∀t,e t∈⋃i,B i)
    (i:ι)(h0:e 0∈B i):∀t,e t∈B i:=by
  let V:=⋃j:{j:ι//j≠i},B j.val
  have hV:IsClosed V:=isClosed_iUnion_of_finite fun j=>hBc j.val
  have hDis:Disjoint (B i) V:=disjoint_left.2 (by
    intro z hz hV'
    obtain ⟨j,hj⟩:=mem_iUnion.1 hV'
    exact disjoint_left.1 (hBd (Ne.symm j.property)) hz hj)
  have hCover:range e⊆B i∪V:=by
    rintro z ⟨t,rfl⟩
    obtain ⟨j,hj⟩:=mem_iUnion.1 (hE t)
    by_cases h:j=i
    · exact Or.inl (h ▸ hj)
    · exact Or.inr (mem_iUnion.2 ⟨⟨j,h⟩,hj⟩)
  intro t
  exact stay (hBc i) hV hDis (isPreconnected_range e.continuous) hCover
    ⟨e 0,mem_range_self _,h0⟩ (mem_range_self t)

include hBc hBd E in
/-- Actual convex homotopy in the real closed disk chart gives exactly
the needed fixed-endpoint join family. -/
theorem actual_closed_disk_join_homotopy:JoinFact (⋃i,B i):=by
  intro e e' he he' h0 h1
  obtain ⟨i,hi⟩:=mem_iUnion.1 (he 0)
  have hI:=actual_connected_join_in_disk B hBc hBd e he i hi
  have hI':∀t,e' t∈B i:=actual_connected_join_in_disk B hBc hBd e' he' i (h0 ▸ hi)
  let l:C(I₀,↥(closedBall (0:ℂ) 1)):=⟨fun t=>(E i).symm ⟨e t,hI t⟩,
    (E i).symm.continuous.comp (e.continuous.subtype_mk _)⟩
  let r:C(I₀,↥(closedBall (0:ℂ) 1)):=⟨fun t=>(E i).symm ⟨e' t,hI' t⟩,
    (E i).symm.continuous.comp (e'.continuous.subtype_mk _)⟩
  let A:I₀×I₀→↥(closedBall (0:ℂ) 1):=fun z=>
    ⟨lineMap (l z.2:ℂ) (r z.2:ℂ) (z.1:ℝ),
      (convex_closedBall (0:ℂ) 1).segment_subset (l z.2).property (r z.2).property
        (lineMap_mem_segment ℝ _ _ z.1.2)⟩
  have hAc:Continuous A:=by apply Continuous.subtype_mk;fun_prop
  let H:C(I₀×I₀,ℂ):=⟨fun z=>E i (A z),
    continuous_subtype_val.comp ((E i).continuous.comp hAc)⟩
  have hlr0:l 0=r 0:=congrArg (E i).symm (Subtype.ext h0)
  have hlr1:l 1=r 1:=congrArg (E i).symm (Subtype.ext h1)
  refine ⟨H,?_,?_,?_,?_,fun z=>mem_iUnion.2 ⟨i,(E i (A z)).property⟩⟩
  · intro t
    change ((E i (A (0,t))):ℂ)=e t
    rw [show A (0,t)=l t from Subtype.ext (by simp [A])]
    simp [l]
  · intro t
    change ((E i (A (1,t))):ℂ)=e' t
    rw [show A (1,t)=r t from Subtype.ext (by simp [A])]
    simp [r]
  · intro s
    change ((E i (A (s,0))):ℂ)=e 0
    rw [show A (s,0)=l 0 from Subtype.ext (by simp [A,hlr0])]
    simp [l]
  · intro s
    change ((E i (A (s,1))):ℂ)=e 1
    rw [show A (s,1)=l 1 from Subtype.ext (by simp [A,hlr1])]
    simp [l]
end GeneralMultibrot.ActualPrimitiveConcJoinClass
