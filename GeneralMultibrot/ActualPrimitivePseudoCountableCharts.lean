/- Exact existing generic numbered covering proof, isolated under a
nonconflicting namespace to instantiate the corrected physical finite
frame before the wider baseline cone is restored. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoFrameDeck
public import Mathlib.Topology.Compactness.Lindelof
@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped Classical
namespace GeneralMultibrot.ActualPrimitivePseudoCountableCharts
set_option maxHeartbeats 2600000
set_option Elab.async false
variable {X S:Type*}[TopologicalSpace X][TopologicalSpace S]
variable (P:S→X)(n:ℕ)

structure Chart where
  U:Set X
  openU:IsOpen U
  sections : U→Fin n→S
  section_cont : ∀i,Continuous (fun x=>sections x i)
  section_proj : ∀x i,P (sections x i)=x.val
  every_fiber : ∀x:U,Function.Bijective (fun i:Fin n=>(⟨sections x i,section_proj x i⟩:↥(P ⁻¹' {x.val})))

variable (hP:IsCoveringMap P)(hFin:∀x:X,(P ⁻¹' {x}).Finite)(hCard:∀x:X,Nat.card ↥(P ⁻¹' {x})=n)

include hP hFin hCard in
/-- Real covering trivializations, numbered by the fixed actual
physical fiber cardinal. -/
theorem local_numbered_chart (x:X):∃T:Chart P n,x∈T.U:=by
  obtain ⟨hDisc,U,hxU,hU,hPU,H,hH⟩:=hP x
  letI:Finite ↥(P ⁻¹' {x}):=(hFin x).to_subtype
  letI:Fintype ↥(P ⁻¹' {x}):=Fintype.ofFinite _
  let e:Fin n≃↥(P ⁻¹' {x}):=(Fintype.equivFinOfCardEq ((Nat.card_eq_fintype_card).symm.trans (hCard x))).symm
  let f:U→Fin n→S:=fun z i=>(H.symm (z,e i)).val
  have hProj(z:U)(i:Fin n):P (f z i)=z.val:=by
    have hv:=hH (H.symm (z,e i))
    rw [H.apply_symm_apply] at hv
    exact hv.symm
  refine ⟨⟨U,hU,f,fun i=>continuous_subtype_val.comp (H.symm.continuous.comp (continuous_id.prodMk continuous_const)),hProj,?_⟩,hxU⟩
  intro z
  constructor
  · intro i j he
    have hF:f z i=f z j:=congrArg (fun q:↥(P ⁻¹' {z.val})=>q.val) he
    have hH':H.symm (z,e i)=H.symm (z,e j):=Subtype.ext hF
    exact e.injective (congrArg Prod.snd (H.symm.injective hH'))
  · intro v
    let w:P ⁻¹' U:=⟨v.val,by change P v.val∈U;rw [v.property];exact z.property⟩
    obtain ⟨i,hi⟩:=e.surjective (H w).2
    have hz:(H w).1=z:=Subtype.ext ((hH w).trans v.property)
    have he:(z,e i)=H w:=Prod.ext hz.symm hi
    refine ⟨i,Subtype.ext ?_⟩
    change (H.symm (z,e i)).val=v.val
    rw [he,H.symm_apply_apply]

include hP hFin hCard in
/-- Actual numbered covering charts admit a countable cover in the
physical second countable base. -/
theorem countable_numbered_chart_cover [SecondCountableTopology X][Nonempty X]:
    ∃T:ℕ→Chart P n,∀x:X,∃k,x∈(T k).U:=by
  choose T hT using local_numbered_chart P n hP hFin hCard
  have hCov:(univ:Set X)⊆⋃x,(T x).U:=fun x _=>mem_iUnion.2 ⟨x,hT x⟩
  obtain ⟨k,hk⟩:=isLindelof_univ.indexed_countable_subcover (fun x=>(T x).U) (fun x=>(T x).openU) hCov
  refine ⟨fun j=>T (k j),fun x=>mem_iUnion.1 (hk trivial)⟩
end GeneralMultibrot.ActualPrimitivePseudoCountableCharts
