/- Recovery reconstruction: actual same upper frame ring bands,
and outer-trim physical Arch. The full regular covering is retained;
the open outer support W is genuine and all enlarged true islands
lie inside it. This avoids silently losing the positive outer cut. -/
module
public import GeneralMultibrot.ActualALSewnUpperRim
public import GeneralMultibrot.PrimitiveRingPositivePush
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnUpperCollarGeometry GeneralMultibrot.ActualALSewnUpperArch
open GeneralMultibrot.ActualALSewnUpperRim GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.PrimitiveActualCircleAtlas GeneralMultibrot.PrimitiveRingCompression
open GeneralMultibrot.RouteOrder GeneralMultibrot.PrimitiveRingPositivePush
namespace GeneralMultibrot.ActualALSewnOuterArch
set_option maxHeartbeats 3200000
variable {d t₀ e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t₀]) e}{D:RegularData R}{w:target R}
variable {M:LocalMarks (p:=p) (τ:=τ) D w}
variable (Q:UpperCollars D w M)
variable {S:Type}[TopologicalSpace S][T2Space S]
variable (G:S→target R)(hG:IsCoveringMap G)
variable (hFin:∀x:target R,(G⁻¹'{x}).Finite)
variable [Finite (Isl Q G)]
abbrev AllRing:=ΣI:Isl Q G,Circle Q G I
def rings (j:AllRing Q G):GeneralMultibrot.RouteOrder.Ring S:=ring Q G hG hFin j.1 j.2

theorem actual_bands_disjoint:Pairwise (Disjoint on fun i:AllRing Q G=>band (rings Q G hG hFin i)):=by
  intro u v huv
  apply disjoint_left.2
  rintro x ⟨z,hz,rfl⟩ ⟨z',hz',he⟩
  obtain ⟨ho,p,hp,hL⟩:=ring_lift_point Q G hG hFin u.1 u.2 z.1 z.2 hz.2
  obtain ⟨ho',p',hp',hL'⟩:=ring_lift_point Q G hG hFin v.1 v.2 z'.1 z'.2 hz'.2
  have hI:u.1=v.1:=actual_component_mark_unique Q G u.1 v.1 ho (he ▸ ho')
  rcases u with ⟨I,u⟩
  rcases v with ⟨J,v⟩
  change I=J at hI
  subst J
  apply huv
  congr 1
  apply Subtype.ext
  rw [←chosen_line (pr Q I.1) (t_pos Q I.1) (t_lt Q I.1) I.2.val u,
    ←chosen_line (pr Q I.1) (t_pos Q I.1) (t_lt Q I.1) I.2.val v]
  exact same_line_of_meet hG (pr Q I.1) (t_pos Q I.1) (t_lt Q I.1) I.2.val
    (pr_period Q I.1) (pr_exact Q I.1) _ _ (hL.symm.trans (he.symm.trans hL'))

variable (W:Set S)(hWo:IsOpen W)
variable (hLargeW:∀I:Isl Q G,I.2.val⊆W)

def archOn:Arch S (Isl Q G):=
  {arch Q G hG with W:=W}

theorem actual_archOn_mem {T:Set (Isl Q G)} {z:S}:
    z∈(archOn Q G hG W).S T↔z∈W∧∀I∉T,z∉fineOpen Q G I:=
  Arch.mem_S _

theorem actual_archOn_sub {T:Set (Isl Q G)}:
    (archOn Q G hG W).S T⊆(arch Q G hG).S T:=by
  intro x hx
  exact ⟨trivial,hx.2⟩

include hLargeW in
theorem actual_ring_below_outer(I:Isl Q G)(j:Circle Q G I)(T:Set (Isl Q G))(hIT:I∉T):
    Side ((archOn Q G hG W).S T) (ring Q G hG hFin I j):=by
  intro s r hr
  let x:=(ring Q G hG hFin I j).E (s,r)
  have hX:x∈W:=hLargeW I (ring_point Q G hG hFin I j s r hr).1
  have hS:=ring_side Q G hG hFin I j T hIT s r hr
  constructor
  · exact fun hx=>hS.1 (actual_archOn_sub Q G hG W hx)
  · intro hr0
    exact ⟨hX,(hS.2 hr0).2⟩

/-- Same genuine lifted circle family, with the actual bounded
outer domain in the arch. -/
def rimOn:Rim (archOn Q G hG W) where
  opn:=hWo
  Cir:=Circle Q G
  ring:=ring Q G hG hFin
  side:=actual_ring_below_outer Q G hG hFin W hLargeW
  sub:=ring_on_fine Q G hG hFin
  cover:=fun I x hx hOut=>ring_cover Q G hG hFin I x hx (actual_archOn_sub Q G hG W hOut)
  uniq:=(rim Q G hG hFin).uniq

def thinOn:Set S:=W\⋃I:Isl Q G,fineClosed Q G I

/-- Literal physical deletion of all fine closed islands equals
the true ring-bounded surface interior. The actual outer trim is
preserved on both sides of the identity. -/
theorem actual_thin_on_closed_minus_rings:
    thinOn Q G W=(archOn Q G hG W).S ∅\⋃I:AllRing Q G,range (rings Q G hG hFin I).c:=by
  ext z
  constructor
  · rintro ⟨hzW,hz⟩
    refine ⟨(actual_archOn_mem Q G hG W).2 ⟨hzW,fun I _ hi=>hz (mem_iUnion.2 ⟨I,fine_open_sub Q G I hi⟩)⟩,?_⟩
    intro h
    obtain ⟨I,s,hs⟩:=mem_iUnion.1 h
    exact hz (mem_iUnion.2 ⟨I.1,hs ▸ ring_on_fine Q G hG hFin I.1 I.2 s⟩)
  · rintro ⟨hz,hr⟩
    refine ⟨hz.1,?_⟩
    intro h
    obtain ⟨I,hI⟩:=mem_iUnion.1 h
    obtain ⟨j,s,hs,he⟩:=ring_cover Q G hG hFin I z hI (actual_archOn_sub Q G hG W hz)
    exact hr (mem_iUnion.2 ⟨⟨I,j⟩,s,he.symm⟩)

include hLargeW hFin in
/-- True push away from the actual closed fine marks, within the
fixed outer domain. -/
theorem actual_outer_arch_positive_push:
    ∃T:unitInterval×S→S,Continuous T∧(∀x,T (0,x)=x)∧
      (∀s x,x∈thinOn Q G W→T (s,x)∈thinOn Q G W)∧
      ∀s:unitInterval,0<(s:ℝ)→∀x∈(archOn Q G hG W).S ∅,T (s,x)∈thinOn Q G W:=by
  letI:∀I:Isl Q G,Finite (Circle Q G I):=circle_finite Q G hG hFin
  letI:Finite (AllRing Q G):=inferInstance
  letI:Fintype (AllRing Q G):=Fintype.ofFinite _
  letI:DecidableEq (AllRing Q G):=Classical.decEq _
  let R₀:=rings Q G hG hFin
  have hSide(I:AllRing Q G):Side ((archOn Q G hG W).S ∅) (R₀ I):=
    actual_ring_below_outer Q G hG hFin W hLargeW I.1 I.2 ∅ (by simp)
  have hh:=actual_full_positive_push R₀ hSide (actual_bands_disjoint Q G hG hFin)
    (actual_thin_on_closed_minus_rings Q G hG hFin W)
  exact ⟨fullPush R₀,hh⟩
end GeneralMultibrot.ActualALSewnOuterArch
