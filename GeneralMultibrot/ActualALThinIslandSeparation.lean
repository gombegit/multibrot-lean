/- Recovery reconstruction. True finite compact inverse islands can
be simultaneously buffered by prescribed open sets using properness
of the sewn return on the actual filled domains. -/
module
public import GeneralMultibrot.ActualALSewnRegularCover
public import GeneralMultibrot.PrimitiveFiniteCollars
public import GeneralMultibrot.TauCeti.Topology.Connected.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover
namespace GeneralMultibrot.ActualALThinIslandSeparation
set_option maxHeartbeats 2600000

theorem actual_disjoint_prescribed_compact_buffers {ι:Type*}[Finite ι]
    {U:Set ℂ}(hU:IsOpen U)(C O:ι→Set ℂ)(hC:∀j,IsCompact (C j))
    (hCU:∀j,C j⊆U)(hDis:Pairwise (Disjoint on C))
    (hO:∀j,IsOpen (O j))(hCO:∀j,C j⊆O j):
    ∃O':ι→Set ℂ,(∀j,IsOpen (O' j))∧(∀j,C j⊆O' j)∧
      (∀j,O' j⊆O j)∧(∀j,O' j⊆U)∧Pairwise (Disjoint on O'):=by
  have hSep(i j:ι):∃V W:Set ℂ,IsOpen V∧IsOpen W∧C i⊆V∧C j⊆W∧(i≠j→Disjoint V W):=by
    by_cases h:i=j
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,subset_univ _,subset_univ _,fun hn=>False.elim (hn h)⟩
    · obtain ⟨V,W,hV,hW,hCV,hCW,hVW⟩:=normal_separation (hC i).isClosed (hC j).isClosed (hDis h)
      exact ⟨V,W,hV,hW,hCV,hCW,fun _=>hVW⟩
  choose V W hV hW hCV hCW hVW using hSep
  let O' := fun i:ι=>(U∩O i)∩((⋂j,V i j)∩(⋂j,W j i))
  refine ⟨O',?_,?_,fun _=>inter_subset_left.trans inter_subset_right,
    fun _=>inter_subset_left.trans inter_subset_left,?_⟩
  · exact fun i=>(hU.inter (hO i)).inter ((isOpen_iInter_of_finite (hV i)).inter (isOpen_iInter_of_finite (fun j=>hW j i)))
  · exact fun i z hz=>⟨⟨hCU i hz,hCO i hz⟩,mem_iInter.2 fun j=>hCV i j hz,mem_iInter.2 fun j=>hCW j i hz⟩
  · intro i j hne
    exact (hVW i j hne).mono (fun z hz=>mem_iInter.1 hz.2.1 j) (fun z hz=>mem_iInter.1 hz.2.2 i)

/-- Actual complete compact inverse sets are kept in the selected
buffers. Connected regular or branched preimage pieces lie in one
true buffer and can meet only its own compact core. -/
theorem actual_sewn_prescribed_buffers {d t e:ℕ}{c:ℂ}
    {Y Y' K K':Set ℂ}{A:FilledEnd Y K}{B:FilledEnd Y' K'}
    (R:MarkedReturn A B ((criticalIter d c)^[t]) e){Q:Set ℂ}(hQD:Q⊆B.D)
    {ι:Type*}[Finite ι](C O:ι→Set ℂ)(hCD:∀j,C j⊆A.D)
    (hCc:∀j,IsCompact (C j))(hDis:Pairwise (Disjoint on C))
    (hAll:A.D∩R.G⁻¹'Q=⋃j,C j)
    (hOo:∀j,IsOpen (O j))(hCO:∀j,C j⊆O j):
    ∃O':ι→Set ℂ,(∀j,IsOpen (O' j))∧(∀j,C j⊆O' j)∧(∀j,O' j⊆O j)∧
      Pairwise (Disjoint on O')∧∃W:Set ℂ,IsOpen W∧Q⊆W∧W⊆B.D∧
      A.D∩R.G⁻¹'W⊆⋃j,O' j∧
      ∀S:Set ℂ,IsPreconnected S→S.Nonempty→S⊆A.D∩R.G⁻¹'W→
        ∃j,S⊆O' j∧S∩R.G⁻¹'Q⊆C j:=by
  obtain ⟨O',hO',hCO',hSub,hO'D,hSep⟩:=
    actual_disjoint_prescribed_compact_buffers A.Dopen C O hCc hCD hDis hOo hCO
  let Z:Set A.D:=((↑):A.D→ℂ)⁻¹'(⋃j,O' j)ᶜ
  have hZ:IsClosed Z:=((isOpen_iUnion hO').isClosed_compl).preimage continuous_subtype_val
  let H:Set B.D:=R.maps.restrict '' Z
  have hH:IsClosed H:=R.proper.isClosedMap _ hZ
  let W:Set ℂ:=((↑):B.D→ℂ) '' Hᶜ
  have hW:IsOpen W:=B.Dopen.isOpenMap_subtype_val _ hH.isOpen_compl
  have hQW:Q⊆W:=by
    intro y hy
    refine ⟨⟨y,hQD hy⟩,?_,rfl⟩
    rintro ⟨z,hz,he⟩
    have he':R.G z.val=y:=congrArg Subtype.val he
    have hzQ:z.val∈R.G⁻¹'Q:=by change R.G z.val∈Q;rw[he'];exact hy
    have hzAll:z.val∈A.D∩R.G⁻¹'Q:=⟨z.property,hzQ⟩
    have hzC:z.val∈⋃j,C j:=by rw[←hAll];exact hzAll
    obtain ⟨j,hj⟩:=mem_iUnion.1 hzC
    exact hz (mem_iUnion.2 ⟨j,hCO' j hj⟩)
  have hPre:A.D∩R.G⁻¹'W⊆⋃j,O' j:=by
    intro z hz
    by_contra hn
    obtain ⟨y,hy,he⟩:=hz.2
    apply hy
    exact ⟨⟨z,hz.1⟩,hn,Subtype.ext he.symm⟩
  refine ⟨O',hO',hCO',hSub,hSep,W,hW,hQW,fun _ hz=>by obtain ⟨y,hy,rfl⟩:=hz;exact y.property,hPre,?_⟩
  intro S hSc hSn hS
  obtain ⟨z,hz⟩:=hSn
  obtain ⟨j,hj⟩:=mem_iUnion.1 (hPre (hS hz))
  have hSO:S⊆O' j:=hSc.subset_of_subset_iUnion hO' hSep (hS.trans hPre) ⟨z,hz,hj⟩
  refine ⟨j,hSO,?_⟩
  intro v hv
  have hvAll:v∈A.D∩R.G⁻¹'Q:=⟨(hS hv.1).1,hv.2⟩
  rw[hAll] at hvAll
  obtain ⟨k,hk⟩:=mem_iUnion.1 hvAll
  by_cases he:k=j
  · exact he ▸ hk
  · exact False.elim (disjoint_left.1 (hSep he) (hCO' k hk) (hSO hv.1))
end GeneralMultibrot.ActualALThinIslandSeparation
