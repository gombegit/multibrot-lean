/- Simultaneous finite relative compact-hole collapse. Each protected
host is a genuine closed Jordan disk, pairwise disjoint from every
other host. The homotopy preserves all marked-point exclusions.
Source reconstructed; fresh kernel validation pending. -/
module
public import GeneralMultibrot.ActualPrimitiveLocalCollapseHomotopy
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open scoped Classical
open GeneralMultibrot.ActualPrimitiveLocalCollapse
open GeneralMultibrot.ActualPrimitiveLocalCollapseMap
open GeneralMultibrot.ActualPrimitiveLocalCollapseHomotopy
open GeneralMultibrot.ActualPrimitiveFiniteCollapse
namespace GeneralMultibrot.ActualPrimitiveRelativeFiniteCollapse
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 4300000

/-- Genuine finite closed gluing, including empty index sets. -/
theorem actual_continuousOn_finite_closed_union {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]
    {ι:Type*}[Fintype ι](D:ι→Set X)(hD:∀i,IsClosed (D i)){f:X→Y}
    (hF:∀i,ContinuousOn f (D i)):ContinuousOn f (⋃i,D i):=by
  classical
  have hI:∀s:Finset ι,ContinuousOn f (⋃i∈s,D i):=by
    intro s
    induction s using Finset.induction_on with
    | empty=>simp
    | @insert i s hi ih=>
      rw[Finset.set_biUnion_insert]
      exact (continuousOn_union_iff_of_isClosed (hD i)
        (isClosed_biUnion_finset fun j hj=>hD j)).2 ⟨hF i,ih⟩
  simpa using hI Finset.univ

structure Family {n:ℕ}(U K:Fin n→Set ℂ) where
  D:∀i,Data (U i) (K i)
  separated:Pairwise (fun i j=>Disjoint (closure (U i)) (closure (U j)))

namespace Family
variable {n:ℕ}{U K:Fin n→Set ℂ}(F:Family U K)
def mark(i:Fin n):ℂ:=(F.D i).x
def host (_F:Family U K):Set ℂ:=⋃i,U i
def core (_F:Family U K):Set ℂ:=⋃i,K i
def chosen(z:ℂ)(hz:z∈F.host):Fin n:=(mem_iUnion.1 hz).choose
theorem chosen_mem(z:ℂ)(hz:z∈F.host):z∈U (F.chosen z hz):=(mem_iUnion.1 hz).choose_spec

include F in
theorem host_disjoint {i j:Fin n}(h:i≠j):Disjoint (U i) (U j):=
  (F.separated h).mono subset_closure subset_closure

def map(z:ℂ):ℂ:=if hz:z∈F.host then (F.D (F.chosen z hz)).map z else z

theorem map_on(i:Fin n){z:ℂ}(hz:z∈U i):F.map z=(F.D i).map z:=by
  have he:z∈F.host:=mem_iUnion.2 ⟨i,hz⟩
  rw[map,dif_pos he]
  have h:F.chosen z he=i:=by
    by_contra hn
    exact disjoint_left.1 (F.host_disjoint hn) (F.chosen_mem z he) hz
  rw[h]

theorem map_on_closure (i:Fin n){z:ℂ}(hz:z∈closure (U i)):F.map z=(F.D i).map z:=by
  by_cases he:z∈U i
  · exact F.map_on i he
  · have hOut:z∉F.host:=by
      intro h
      obtain ⟨j,hj⟩:=mem_iUnion.1 h
      by_cases hji:j=i
      · exact he (hji▸hj)
      · exact disjoint_left.1 (F.separated hji) (subset_closure hj) hz
    rw[map,dif_neg hOut,(F.D i).map_outer z he]

theorem map_off(z:ℂ)(hz:z∉F.host):F.map z=z:=dif_neg hz

theorem map_continuous:Continuous F.map:=by
  have hO:IsOpen F.host:=isOpen_iUnion fun i=>(F.D i).open_disk
  have hA:ContinuousOn F.map (⋃i,closure (U i)):=
    actual_continuousOn_finite_closed_union _ (fun _=>isClosed_closure)
    (fun i=>(F.D i).map_continuous.continuousOn.congr (fun z hz=>F.map_on_closure i hz))
  have hB:ContinuousOn F.map F.hostᶜ:=continuousOn_id.congr F.map_off
  have he:((⋃i,closure (U i))∪F.hostᶜ)=univ:=by
    ext z
    simp only[mem_union,mem_compl_iff,mem_univ,iff_true]
    by_cases hz:z∈F.host
    · left;obtain ⟨i,hi⟩:=mem_iUnion.1 hz;exact mem_iUnion.2 ⟨i,subset_closure hi⟩
    · exact Or.inr hz
  exact continuousOn_univ.1 (he▸(continuousOn_union_iff_of_isClosed
      (isClosed_iUnion_of_finite fun _=>isClosed_closure) hO.isClosed_compl).2 ⟨hA,hB⟩)

theorem map_mem(i:Fin n)(z:ℂ):F.map z∈U i↔z∈U i:=by
  by_cases hz:z∈F.host
  · let j:=F.chosen z hz
    have hj:z∈U j:=F.chosen_mem z hz
    have hJ:F.map z∈U j:=by rw[F.map_on j hj];exact actual_map_in (F.D j) hj
    rcases eq_or_ne j i with he|he
    · exact iff_of_true (he▸hJ) (he▸hj)
    · exact iff_of_false (fun h=>disjoint_left.1 (F.host_disjoint he) hJ h)
        (fun h=>disjoint_left.1 (F.host_disjoint he) hj h)
  · rw[F.map_off z hz]

theorem map_surj:Surjective F.map:=by
  intro w
  by_cases hw:w∈F.host
  · obtain ⟨i,hi⟩:=mem_iUnion.1 hw
    obtain ⟨z,hz⟩:=actual_map_surj (F.D i) w
    have hU:z∈U i:=(actual_map_mem_iff (F.D i) z).1 (hz.symm▸hi)
    exact ⟨z,(F.map_on i hU).trans hz⟩
  · exact ⟨w,F.map_off w hw⟩

theorem map_fiber(z w:ℂ):F.map z=F.map w↔z=w∨∃i,z∈K i∧w∈K i:=by
  constructor
  · intro h
    by_cases hz:z∈F.host
    · obtain ⟨i,hi⟩:=mem_iUnion.1 hz
      have hw:w∈U i:=(F.map_mem i w).1 (h▸((F.map_mem i z).2 hi))
      rw[F.map_on i hi,F.map_on i hw] at h
      rcases (actual_map_fiber (F.D i) z w).1 h with he|he
      · exact Or.inl he
      · exact Or.inr ⟨i,he⟩
    · have hw:w∉F.host:=by
        intro hw
        obtain ⟨i,hi⟩:=mem_iUnion.1 hw
        exact hz (mem_iUnion.2 ⟨i,(F.map_mem i z).1 (h.symm▸(F.map_mem i w).2 hi)⟩)
      exact Or.inl ((F.map_off z hz).symm.trans (h.trans (F.map_off w hw)))
  · rintro (rfl|⟨i,hz,hw⟩)
    · rfl
    · rw[F.map_on i ((F.D i).sub hz),F.map_on i ((F.D i).sub hw),
        (F.D i).map_core z hz,(F.D i).map_core w hw]

theorem map_proper:IsProperMap F.map:=by
  refine isProperMap_iff_isCompact_preimage.2 ⟨F.map_continuous,fun A hA=>?_⟩
  have hComp:IsCompact (A∪⋃i,closure (U i)):=hA.union (isCompact_iUnion fun i=>(F.D i).compact_closed)
  refine hComp.of_isClosed_subset (hA.isClosed.preimage F.map_continuous) ?_
  intro z hz
  by_cases he:z∈F.host
  · right;obtain ⟨i,hi⟩:=mem_iUnion.1 he;exact mem_iUnion.2 ⟨i,subset_closure hi⟩
  · left;simpa only[mem_preimage,F.map_off z he] using hz

def collapseData:CollapseData K:=⟨F.map,F.map_proper,F.map_surj,F.map_fiber⟩

local notation "I" => ↥(Icc (0:ℝ) 1)
local notation "X" => ↥(F.coreᶜ)

def hom(t:I)(z:X):ℂ:=if hz:(z:ℂ)∈F.host then
  (F.D (F.chosen z hz)).localH t ⟨z,subset_closure (F.chosen_mem z hz),
    fun h=>z.2 (mem_iUnion.2 ⟨F.chosen z hz,h⟩)⟩
  else z

theorem hom_local(i:Fin n)(t:I)(z:X)(hz:(z:ℂ)∈closure (U i)):
    F.hom t z=(F.D i).localH t ⟨z,hz,fun h=>z.2 (mem_iUnion.2 ⟨i,h⟩)⟩:=by
  by_cases he:(z:ℂ)∈U i
  · have h:(z:ℂ)∈F.host:=mem_iUnion.2 ⟨i,he⟩
    rw[hom,dif_pos h]
    have hI:F.chosen z h=i:=by
      by_contra hn;exact disjoint_left.1 (F.host_disjoint hn) (F.chosen_mem z h) he
    subst i
    rfl
  · have hOut:(z:ℂ)∉F.host:=by
      intro h
      obtain ⟨j,hj⟩:=mem_iUnion.1 h
      by_cases hji:j=i
      · exact he (hji▸hj)
      · exact disjoint_left.1 (F.separated hji) (subset_closure hj) hz
    rw[hom,dif_neg hOut]
    exact ((F.D i).local_boundary t ⟨z,hz,fun h=>he (interior_subset h)⟩).symm

theorem hom_continuous:Continuous (fun q:I×X=>F.hom q.1 q.2):=by
  let A(i:Fin n):Set (I×X):={q|(q.2:ℂ)∈closure (U i)}
  let B:Set (I×X):={q|(q.2:ℂ)∉F.host}
  have hA:∀i,IsClosed (A i):=fun _=>isClosed_closure.preimage (continuous_subtype_val.comp continuous_snd)
  have hB:IsClosed B:=(isOpen_iUnion fun i=>(F.D i).open_disk).isClosed_compl.preimage (continuous_subtype_val.comp continuous_snd)
  have h1:∀i,ContinuousOn (fun q:I×X=>F.hom q.1 q.2) (A i):=by
    intro i
    apply continuousOn_iff_continuous_restrict.2
    let q:A i→I×↥(closure (U i)\K i):=fun z=>(z.val.1,⟨z.val.2,z.2,fun h=>z.val.2.2 (mem_iUnion.2 ⟨i,h⟩)⟩)
    have hq:Continuous q:=(continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
    exact ((F.D i).local_cont.comp hq).congr (fun z=>(F.hom_local i z.val.1 z.val.2 z.2).symm)
  have h2:ContinuousOn (fun q:I×X=>F.hom q.1 q.2) B:=
    (continuous_subtype_val.comp continuous_snd).continuousOn.congr (fun q h=>dif_neg h)
  have hUnion:(⋃i,A i)∪B=univ:=by
    ext q
    simp only[mem_union,mem_univ,iff_true]
    by_cases h:(q.2:ℂ)∈F.host
    · left;obtain ⟨i,hi⟩:=mem_iUnion.1 h;exact mem_iUnion.2 ⟨i,subset_closure hi⟩
    · exact Or.inr h
  exact continuousOn_univ.1 (hUnion▸(continuousOn_union_iff_of_isClosed
    (isClosed_iUnion_of_finite hA) hB).2 ⟨actual_continuousOn_finite_closed_union A hA h1,h2⟩)

theorem hom_zero(z:X):F.hom ⟨0,by simp⟩ z=z:=by
  by_cases h:(z:ℂ)∈F.host
  · obtain ⟨i,hi⟩:=mem_iUnion.1 h
    rw[F.hom_local i _ z (subset_closure hi)]
    exact (F.D i).local_end_zero _
  · exact dif_neg h

theorem hom_one(z:X):F.hom ⟨1,by simp⟩ z=F.map z:=by
  by_cases h:(z:ℂ)∈F.host
  · obtain ⟨i,hi⟩:=mem_iUnion.1 h
    rw[F.hom_local i _ z (subset_closure hi),(F.D i).local_end_one,F.map_on i hi]
  · rw[F.map_off z h];exact dif_neg h

theorem hom_avoids(t:I)(z:X):F.hom t z∉range F.mark:=by
  rintro ⟨i,hi⟩
  by_cases hz:(z:ℂ)∈F.host
  · obtain ⟨j,hj⟩:=mem_iUnion.1 hz
    rw[F.hom_local j t z (subset_closure hj)] at hi
    have hG:=(F.D j).local_avoids t ⟨z,subset_closure hj,fun h=>z.2 (mem_iUnion.2 ⟨j,h⟩)⟩
    by_cases he:i=j
    · subst i;exact hG.2 hi.symm
    · have hI:F.mark i∈closure (U i):=subset_closure ((F.D i).sub (F.D i).root)
      have hJ:F.mark i∈closure (U j):=by rw[hi];exact hG.1
      exact disjoint_left.1 (F.separated he) hI hJ
  · have he:F.hom t z=z:=dif_neg hz
    rw[he] at hi
    exact hz (mem_iUnion.2 ⟨i,hi▸(F.D i).sub (F.D i).root⟩)

end Family
end GeneralMultibrot.ActualPrimitiveRelativeFiniteCollapse
