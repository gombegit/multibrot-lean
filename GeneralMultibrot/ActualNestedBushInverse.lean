/-
Private general-degree Multibrot AL1.1. The actual coarse inverse
component inside the genuine marked local polynomial-like return is
an iterated relative preimage, compact connected and globally exact.
At later times it intersects earlier full deleted unions in exactly
the distinguished earlier component, with no other old hole silently
filled. This is the physical inclusion-domain prerequisite.
-/
module
public import GeneralMultibrot.ActualLittleConnected
public import GeneralMultibrot.ActualReturnDegree

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualReturnDegree GeneralMultibrot.FatouComponentCover GeneralMultibrot.ActualMarkedPreimageIsolation
noncomputable section
namespace GeneralMultibrot.ActualNestedBushInverse
set_option maxHeartbeats 1600000

def relativeBush {d n:ℕ}{c:ℂ}(L:LittleReturn d c n)(B:Set ℂ):ℕ→Set ℂ
  | 0=>B
  | t+1=>L.U∩((criticalIter d c)^[n]) ⁻¹' relativeBush L B t

def openReturnPrefix {d n:ℕ}{c:ℂ}(L:LittleReturn d c n):ℕ→Set ℂ
  | 0=>univ
  | t+1=>L.U∩((criticalIter d c)^[n]) ⁻¹' openReturnPrefix L t

/-- The actual physical relative inverse is exactly the genuine open
prefix intersected with the full polynomial preimage. -/
theorem relativeBush_eq_prefix {d n:ℕ}{c:ℂ}(L:LittleReturn d c n)(B:Set ℂ)(t:ℕ):
    relativeBush L B t=openReturnPrefix L t∩(((criticalIter d c)^[n])^[t]) ⁻¹'B:=by
  induction t with
  | zero=>simp [relativeBush,openReturnPrefix]
  | succ t ih=>
    rw [relativeBush,openReturnPrefix,ih,preimage_inter,←preimage_comp,iterate_succ]
    rw [inter_assoc]

theorem open_return_prefix_open {d n:ℕ}{c:ℂ}(L:LittleReturn d c n)(t:ℕ):IsOpen (openReturnPrefix L t):=by
  induction t with
  | zero=>exact isOpen_univ
  | succ t ih=>exact L.Uopen.inter (ih.preimage (return_continuous d c n))

/-- Actual coarse distinguished inverse pieces, with their full compact
preimage component property and nested physical local dynamics. -/
theorem actual_relative_bush_family {d n:ℕ}(hd:2≤d){c:ℂ}(L:LittleReturn d c n)
    {B:Set ℂ}(hB:IsCompact B)(hBc:IsPreconnected B)(hBK:B⊆littleFill L)
    (h0:(0:ℂ)∈B)(hFB:MapsTo ((criticalIter d c)^[n]) B B)
    (hUnique:∀w∈L.U,((criticalIter d c)^[n]) w=((criticalIter d c)^[n]) 0→w=0):
    (∀t,IsCompact (relativeBush L B t)∧IsPreconnected (relativeBush L B t)∧
      B⊆relativeBush L B t∧relativeBush L B t⊆littleFill L)∧
    (∀s t,s≤t→ relativeBush L B s⊆relativeBush L B t)∧
    (∀t x,x∈B→ relativeBush L B t=connectedComponentIn ((((criticalIter d c)^[n])^[t]) ⁻¹'B) x):=by
  let F:=((criticalIter d c)^[n])
  let A:=relativeBush L B
  have hF:Continuous F:=return_continuous d c n
  have hFO:IsOpenMap F:=iterate_isOpenMap hd c n
  have hFam(t:ℕ):IsCompact (A t)∧IsPreconnected (A t)∧B⊆A t∧A t⊆littleFill L:=by
    induction t with
    | zero=>exact ⟨hB,hBc,subset_rfl,hBK⟩
    | succ t ih=>
      change IsCompact (L.U∩F ⁻¹'A t)∧IsPreconnected (L.U∩F ⁻¹'A t)∧B⊆L.U∩F ⁻¹'A t∧L.U∩F ⁻¹'A t⊆littleFill L
      have hCmp:=return_preimage_compact L ih.1 (ih.2.2.2.trans ((littleFill_subset_U L).trans (subset_closure.trans L.closureIn)))
      have h0U:=littleFill_subset_U L (hBK h0)
      have h0F:F 0∈A t:=ih.2.2.1 (hFB h0)
      refine ⟨hCmp,compact_preimage_connected_of_one_fiber hF hFO L.Uopen ih.2.1 hCmp h0U h0F hUnique,
        fun z hz=>⟨littleFill_subset_U L (hBK hz),ih.2.2.1 (hFB hz)⟩,?_⟩
      intro z hz j
      cases j with
      | zero=>simpa using hz.1
      | succ j=>rw [iterate_succ_apply];exact ih.2.2.2 hz.2 j
  have hStep:∀t,A t⊆A (t+1):=by
    intro t;induction t with
    | zero=>exact (hFam 1).2.2.1
    | succ t ih=>exact inter_subset_inter_right _ (preimage_mono ih)
  have hNest:Monotone A:=monotone_nat_of_le_succ hStep
  refine ⟨hFam,fun s t hst=>hNest hst,?_⟩
  intro t x hx
  let S:=((F^[t]) ⁻¹'B)
  let O:=openReturnPrefix L t
  have he:A t=O∩S:=relativeBush_eq_prefix L B t
  have hAS:A t⊆S:=he.symm ▸ inter_subset_right
  have hxA:= (hFam t).2.2.1 hx
  have hxS:=hAS hxA
  apply subset_antisymm ((hFam t).2.1.subset_connectedComponentIn hxA hAS)
  rw [connectedComponentIn_eq_image hxS]
  let P:Set S:=Subtype.val ⁻¹' A t
  have hPc:IsClosed P:=(hFam t).1.isClosed.preimage continuous_subtype_val
  have hPo:IsOpen P:=by
    have hP:P=Subtype.val ⁻¹' O:=by ext z;simp [P,he,z.2]
    rw [hP];exact (open_return_prefix_open L t).preimage continuous_subtype_val
  rintro y ⟨z,hz,rfl⟩
  exact (show IsClopen P from ⟨hPc,hPo⟩).connectedComponent_subset (show (⟨x,hxS⟩:S)∈P from hxA) hz

/-- Exact no-extra earlier coarse holes. All true other old marked
bushes are disjoint and invariant under the same physical return. -/
theorem actual_later_bush_meets_earlier_union_exact {d n:ℕ}(hd:2≤d){c:ℂ}(L:LittleReturn d c n)
    {B Z:Set ℂ}(hB:IsCompact B)(hBc:IsPreconnected B)(hBK:B⊆littleFill L)
    (h0:(0:ℂ)∈B)(hFB:MapsTo ((criticalIter d c)^[n]) B B)
    (hUnique:∀w∈L.U,((criticalIter d c)^[n]) w=((criticalIter d c)^[n]) 0→w=0)
    (hBZ:B⊆Z)(hNo:∀z∈Z\B,((criticalIter d c)^[n]) z∈Z\B)(s t:ℕ):
    relativeBush L B (s+t)∩(((criticalIter d c)^[n])^[s]) ⁻¹'Z=relativeBush L B s:=by
  let F:=((criticalIter d c)^[n]);let A:=relativeBush L B
  obtain ⟨hFam,hNest,_⟩:=actual_relative_bush_family hd L hB hBc hBK h0 hFB hUnique
  have hPref:Antitone (openReturnPrefix L):=antitone_nat_of_succ_le (by
    intro j;induction j with
    | zero=>exact subset_univ _
    | succ i ih=>exact inter_subset_inter_right _ (preimage_mono ih))
  apply subset_antisymm ?_ ?_
  · rintro w ⟨hw,hwZ⟩
    have hsT:s≤s+t:=Nat.le_add_right _ _
    have hwP:w∈openReturnPrefix L s:=hPref hsT ((relativeBush_eq_prefix L B (s+t) ▸ hw).1)
    have hLater:(F^[s+t]) w∈B:=(relativeBush_eq_prefix L B (s+t) ▸ hw).2
    have hSmall:(F^[s]) w∈B:=by
      by_contra hnb
      have hZ':(F^[s]) w∈Z\B:=⟨hwZ,hnb⟩
      have hStep' : MapsTo (F^[t]) (Z\B) (Z\B):=(show MapsTo F (Z\B) (Z\B) from hNo).iterate t
      have hOut:=hStep' hZ'
      have he:(F^[t]) ((F^[s]) w)=(F^[s+t]) w:=by rw [←iterate_add_apply,Nat.add_comm]
      exact hOut.2 (he.symm ▸ hLater)
    rw [relativeBush_eq_prefix]
    exact ⟨hwP,hSmall⟩
  · intro w hw
    exact ⟨hNest s (s+t) (Nat.le_add_right _ _) hw,hBZ ((relativeBush_eq_prefix L B s ▸ hw).2)⟩

end GeneralMultibrot.ActualNestedBushInverse
