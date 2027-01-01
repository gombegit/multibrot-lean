/- Finite and arbitrary retained real parameter-cut sides preserve the
continuum, including the case where the common retained point is a
landing point of a cut. The actual dynamical cut-separation hypothesis
is kept explicit. -/
module
public import GeneralMultibrot.ActualSatelliteClosedLimb
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualNarrowCopyCutConnectivity
open CutTopology
variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]

/-- The anchor of a complementary side need not itself belong to K. -/
theorem cut_conn_any_anchor {M K L : Set X} {v a : X}
    (hKM : K ⊆ M) (hK : IsPreconnected K) (hKc : IsClosed K)
    (hL : Line M L v) : IsPreconnected (K ∩ side L a) := by
  by_cases h : (K ∩ connectedComponentIn Lᶜ a).Nonempty
  · obtain ⟨b,hbK,hba⟩ := h
    have he : side L a=side L b := by
      unfold side
      rw [connectedComponentIn_eq hba]
    rw [he]
    exact cut_conn hKM hK hKc hL hbK
  · apply Set.Subsingleton.isPreconnected
    intro x hx y hy
    have hxL : x∈L := by
      rcases hx.2 with hxC|hxL
      · exact (h ⟨x,hx.1,hxC⟩).elim
      · exact hxL
    have hyL : y∈L := by
      rcases hy.2 with hyC|hyL
      · exact (h ⟨y,hy.1,hyC⟩).elim
      · exact hyL
    have hxv : x=v := by
      have : x∈M∩L := ⟨hKM hx.1,hxL⟩
      rw [hL.2] at this
      exact this
    have hyv : y=v := by
      have : y∈M∩L := ⟨hKM hy.1,hyL⟩
      rw [hL.2] at this
      exact this
    exact hxv.trans hyv.symm

/-- Finite retention by arbitrary true one-point cuts, with arbitrary anchors. -/
theorem finite_retained_sides {M K : Set X} (hKM : K⊆M)
    (hK : IsPreconnected K) (hKc : IsClosed K)
    {ι : Type*} (s:Finset ι) (L:ι→Set X) (v a:ι→X)
    (hL : ∀ i ∈ s, Line M (L i) (v i)) :
    IsPreconnected (K∩⋂ i∈s,side (L i) (a i)) ∧
      IsClosed (K∩⋂ i∈s,side (L i) (a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ⟨hK,hKc⟩
  | insert i s hi ih =>
    obtain ⟨h1,h2⟩ := ih (fun j hj=>hL j (Finset.mem_insert_of_mem hj))
    have h3 := hL i (Finset.mem_insert_self _ _)
    have e : K∩⋂ j∈insert i s,side (L j) (a j) =
        (K∩⋂ j∈s,side (L j) (a j))∩side (L i) (a i) := by
      rw [Finset.set_biInter_insert]; ext x; simp only [mem_inter_iff]; tauto
    rw [e]
    exact ⟨cut_conn_any_anchor (inter_subset_left.trans hKM) h1 h2 h3,
      h2.inter (isClosed_side h3.1 _)⟩

variable [T2Space X]

/-- Arbitrary intersection of retained sides inside a compact continuum.
No assumption that the retained root avoids all cuts is needed. -/
theorem retained_sides_preconnected {M K : Set X} (hKM : K⊆M)
    (hK : IsPreconnected K) (hKcomp : IsCompact K)
    {ι : Type*} (L:ι→Set X) (v a:ι→X) (hL : ∀ i,Line M (L i) (v i)) :
    IsPreconnected (K∩⋂ i,side (L i) (a i)) := by
  classical
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro t t' ht ht' hs hd
  set F := K∩⋂ i,side (L i) (a i) with hF
  have hFc : IsCompact F := hKcomp.of_isClosed_subset
    (hKcomp.isClosed.inter (isClosed_iInter fun i=>isClosed_side (hL i).1 _))
    inter_subset_left
  have hdis : Disjoint (F∩t) (F∩t') := by
    rw [Set.disjoint_iff_inter_eq_empty,←hd]
    ext x; simp only [mem_inter_iff]; tauto
  obtain ⟨O,O',hO,hO',h1,h2,h3⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hFc.inter_right ht) (hFc.inter_right ht') hdis
  have h4 : (K\(O∪O'))∩⋂ i,side (L i) (a i)=∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨⟨hx1,hx2⟩,hx3⟩
    have hxF : x∈F := ⟨hx1,hx3⟩
    rcases hs hxF with h|h
    · exact hx2 (Or.inl (h1 ⟨hxF,h⟩))
    · exact hx2 (Or.inr (h2 ⟨hxF,h⟩))
  obtain ⟨s,hs'⟩ := (hKcomp.diff (hO.union hO')).elim_finite_subfamily_closed
    (fun i=>side (L i) (a i)) (fun i=>isClosed_side (hL i).1 _)
    (Set.disjoint_iff_inter_eq_empty.2 h4)
  have hss : K∩⋂ i∈s,side (L i) (a i) ⊆ O∪O' := by
    intro x hx
    by_contra h6
    exact Set.disjoint_left.1 hs' ⟨hx.1,h6⟩ hx.2
  obtain ⟨k1,-⟩ := finite_retained_sides hKM hK hKcomp.isClosed s L v a (fun i _=>hL i)
  have hFs : F⊆K∩⋂ i∈s,side (L i) (a i) :=
    fun x hx=>⟨hx.1,mem_iInter₂.2 fun i _=>mem_iInter.1 hx.2 i⟩
  have hOO : K∩(⋂ i∈s,side (L i) (a i))∩(O∩O')=∅ := by
    rw [Set.disjoint_iff_inter_eq_empty.1 h3,inter_empty]
  rcases (isPreconnected_iff_subset_of_disjoint.1 k1) O O' hO hO' hss hOO with h|h
  · left; intro x hx
    rcases hs hx with h6|h6
    · exact h6
    · exact absurd (h2 ⟨hx,h6⟩) fun h7=>Set.disjoint_left.1 h3 (h (hFs hx)) h7
  · right; intro x hx
    rcases hs hx with h6|h6
    · exact absurd (h1 ⟨hx,h6⟩) fun h7=>Set.disjoint_left.1 h3 h7 (h (hFs hx))
    · exact h6

/-- One true retained-side cut per excluded parameter suffices, including
cuts landing on the common retained root. -/
theorem connected_of_retained_cut_separation {M K N : Set X}
    (hKM:K⊆M)(hK:IsConnected K)(hKcomp:IsCompact K)
    (hNK:N⊆K)(hN:N.Nonempty)
    (hSep:∀ x∈K,x∉N→∃ (L:Set X) (v a:X),Line M L v ∧ N⊆side L a ∧ x∉side L a) :
    IsCompact N ∧ IsConnected N := by
  classical
  let I := {x:X // x∈K∧x∉N}
  choose L v a hL hRet hEx using (fun i:I=>hSep i i.2.1 i.2.2)
  have hEq : N=K∩⋂ i:I,side (L i) (a i) := by
    ext x
    constructor
    · intro hx
      exact ⟨hNK hx,mem_iInter.2 fun i=>hRet i hx⟩
    · intro hx
      by_contra hn
      exact hEx ⟨x,hx.1,hn⟩ (mem_iInter.1 hx.2 ⟨x,hx.1,hn⟩)
  refine ⟨?_,⟨hN,?_⟩⟩
  · rw [hEq]
    exact hKcomp.inter_right (isClosed_iInter fun i=>isClosed_side (hL i).1 _)
  · rw [hEq]
    exact retained_sides_preconnected hKM hK.isPreconnected hKcomp L v a hL

end GeneralMultibrot.ActualNarrowCopyCutConnectivity
