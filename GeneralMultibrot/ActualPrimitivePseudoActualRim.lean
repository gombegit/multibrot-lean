/- Genuine finite-cover two-sided rings for the *same* physical
fine-component Arch. The boundary circle index is the literal
range of a strip lift in its actual enlarged component. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoActualArch
public import GeneralMultibrot.ActualPrimitivePseudoActualCircleAtlas
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open GeneralMultibrot.ActualPrimitivePseudoActualArch
open GeneralMultibrot.ActualPrimitivePseudoFiniteStripPeriod
open GeneralMultibrot.ActualPrimitivePseudoActualCircleAtlas
open GeneralMultibrot.RouteOrder
namespace GeneralMultibrot.ActualPrimitivePseudoActualRim
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {ι X S:Type}[TopologicalSpace X][LocallyPathConnectedSpace X][TopologicalSpace S]
variable {G:S→X}(hG:IsCoveringMap G)
variable (D B:ι→Set X)(hSmall:∀i,IsOpen (D i))(hLarge:∀i,IsOpen (B i))
variable (hCl:∀i,closure (D i)⊆B i)
variable (hReflect:∀i u v,G u∈D i→G v∈D i→v∈connectedComponentIn (G⁻¹'B i) u→
  v∈connectedComponentIn (G⁻¹'D i) u)
variable (hDisj:Pairwise (Disjoint on B))(hFin:Finite (Island (G:=G) D))

/-- Actual target collar charts. The half-strip orientation and
physical boundary incidence are included literally, not as a
chosen topological circle ordering. -/
structure Atlas where
  R:ι→ℝ
  t:ι→ℝ
  δ:ι→ℝ
  tp:∀i,0<t i
  tr:∀i,t i<R i
  dp:∀i,0<δ i
  dt:∀i,δ i<t i
  dr:∀i,t i+δ i<R i
  pr:∀i,C(Strip (R i),X)
  opened:∀i,IsOpenMap (pr i)
  period:∀i n z,pr i (shift n z)=pr i z
  exactFiber:∀i z w,pr i z=pr i w→∃n:ℤ,w=shift n z
  inside:∀i,range (pr i)⊆B i
  fine:∀i z,pr i z∈D i↔z.val.im<t i
  boundary:∀i x,x∈closure (D i)\D i↔∃s:ℝ,x=pr i (linePoint (tp i) (tr i) s)
variable (P:Atlas D B)
variable (hFiber:∀y:X,(G⁻¹'{y}).Finite)
local notation "A₀"=>arch hG D B hSmall hLarge hCl hReflect hDisj hFin
local notation "J₀"=>Island (G:=G) D
local notation "bigI"=>fun I:J₀=>bigIsland D B I

abbrev Circle (I:J₀):Type:=
  ↥(Cir (G:=G) (P.pr I.1) (P.tp I.1) (P.tr I.1) (bigI I))

include hG hFiber in
theorem circle_count (I:J₀):
    ENat.card (Circle D B P I)≤
      (bigI I∩G⁻¹'{P.pr I.1 (linePoint (P.tp I.1) (P.tr I.1) 0)}).encard:=
  actual_circle_count hG (P.pr I.1) (P.tp I.1) (P.tr I.1) (bigI I)
    (P.period I.1) (P.exactFiber I.1) ((hFiber _).subset inter_subset_right)

include hG hFiber in
theorem ring_exists (I:J₀)(j:Circle D B P I):
    ∃R:GeneralMultibrot.RouteOrder.Ring S,range R.c=j.val∧
      ∀s r,r∈Ioo (-1:ℝ) 1→R.E (s,r)∈bigI I∧
        ∃z:Strip (P.R I.1),z.val.im=P.t I.1+P.δ I.1*r∧G (R.E (s,r))=P.pr I.1 z:=by
  obtain ⟨R,hRc,hRp,_⟩:=actual_ring_of_circle hG (P.pr I.1) (P.tp I.1) (P.tr I.1)
    (bigI I) (P.period I.1) (P.exactFiber I.1) (P.opened I.1) hFiber
    (P.dp I.1) (P.dt I.1) (P.dr I.1) j
  exact ⟨R,hRc,fun s r hr=>by obtain ⟨hI,z,hz,hPr,_⟩:=hRp s r hr;exact ⟨hI,z,hz,hPr⟩⟩

def ring (I:J₀)(j:Circle D B P I):GeneralMultibrot.RouteOrder.Ring S:=(ring_exists hG D B P hFiber I j).choose
theorem ring_range (I:J₀)(j:Circle D B P I):range (ring hG D B P hFiber I j).c=j.val:=
  (ring_exists hG D B P hFiber I j).choose_spec.1
theorem ring_point (I:J₀)(j:Circle D B P I)(s r:ℝ)(hr:r∈Ioo (-1:ℝ) 1):
    (ring hG D B P hFiber I j).E (s,r)∈bigI I∧
      ∃z:Strip (P.R I.1),z.val.im=P.t I.1+P.δ I.1*r∧G ((ring hG D B P hFiber I j).E (s,r))=P.pr I.1 z:=
  (ring_exists hG D B P hFiber I j).choose_spec.2 s r hr

include hLarge hCl hReflect in
theorem ring_on_fine (I:J₀)(j:Circle D B P I)(s:ℝ):
    (ring hG D B P hFiber I j).c s∈closure I.2.val:=by
  obtain ⟨hI,z,hz,hPr⟩:=ring_point hG D B P hFiber I j s 0 (by norm_num)
  rw[actual_isle_closed_relation hG D B I hLarge hCl hReflect]
  refine ⟨hI,?_⟩
  change G ((ring hG D B P hFiber I j).E (s,0))∈closure (D I.1)
  rw[hPr]
  refine ((P.boundary _ _).2 ⟨z.val.re,?_⟩).1
  congr 1
  apply Subtype.ext
  apply Complex.ext
  · rfl
  · change z.val.im=P.t I.1
    simpa using hz

include hG hSmall hLarge hCl hReflect hDisj hFin in
theorem ring_side (I:J₀)(j:Circle D B P I)(T:Set J₀)(hIT:I∉T):
    Side ((A₀).S T) (ring hG D B P hFiber I j):=by
  intro s r hr
  let x:=(ring hG D B P hFiber I j).E (s,r)
  obtain ⟨hI,z,hz,hPr⟩:=ring_point hG D B P hFiber I j s r hr
  have hB:G x∈D I.1↔r<0:=by
    rw [hPr,P.fine,hz]
    have hδ:=P.dp I.1
    constructor <;> intro he <;> nlinarith
  have hC: x∈I.2.val↔r<0:=by
    rw [actual_isle_open_relation D B I hCl hReflect]
    exact ⟨fun hx=>hB.1 hx.2,fun h=>⟨hI,hB.2 h⟩⟩
  constructor
  · intro hS
    by_contra! h
    exact ((A₀).mem_S.1 hS).2 I hIT (hC.2 h)
  · intro h
    apply (A₀).mem_S.2
    refine ⟨trivial,fun I' hI' hx=>?_⟩
    have hx':x∈bigI I':=by
      have hx₀:x∈bigI I'∩G⁻¹'D I'.1:=by
        rw[←actual_isle_open_relation D B I' hCl hReflect]
        exact hx
      exact hx₀.1
    have he:=actual_big_isl_disj D B hCl hReflect hDisj I' I hx' hI
    subst I'
    exact (not_lt_of_ge h) (hC.1 hx)

lemma ring_fract (R:GeneralMultibrot.RouteOrder.Ring S){x:S}(hx:x∈range R.c):∃s∈Ico (0:ℝ) 1,x=R.c s:=by
  obtain ⟨t,rfl⟩:=hx
  let j:ℤ:=⌊t⌋
  let s:ℝ:=t-(j:ℝ)
  have hS:s∈Ico (0:ℝ) 1:=⟨sub_nonneg.2 (Int.floor_le _),(Int.fract_lt_one _ )⟩
  have hStep(u:ℝ):R.c (u+1)=R.c u:=R.per _ 0 (by norm_num)
  have hPer:Function.Periodic R.c 1:=hStep
  refine ⟨s,hS,?_⟩
  rw[show t=s+(j:ℤ)•(1:ℝ) by simp[s]]
  exact (hPer.zsmul j) s

include hG hSmall hLarge hCl hReflect hDisj hFin in
theorem ring_cover (I:J₀)(x:S)(hx:x∈(A₀).isle I)(hOut:x∈(A₀).S ∅):
    ∃j:Circle D B P I,∃s∈Ico (0:ℝ) 1,x=(ring hG D B P hFiber I j).c s:=by
  have hI:x∈bigI I∧G x∈closure (D I.1):=by
    change x∈bigI I∩G⁻¹' closure (D I.1)
    rw[←actual_isle_closed_relation hG D B I hLarge hCl hReflect]
    exact hx
  have hNot:G x∉D I.1:=by
    intro hB
    apply ((A₀).mem_S.1 hOut).2 I (by simp)
    change x∈I.2.val
    rw[actual_isle_open_relation D B I hCl hReflect]
    exact ⟨hI.1,hB⟩
  obtain ⟨s,hs⟩:=(P.boundary _ _).1 ⟨hI.2,hNot⟩
  obtain ⟨j,hj⟩:=actual_cover_circle hG (P.pr I.1) (P.tp I.1) (P.tr I.1) (bigI I)
    rfl (P.inside I.1) hI.1 hs
  have hMem:x∈range (ring hG D B P hFiber I j).c:=by rw[ring_range];exact hj
  exact ⟨j,ring_fract _ hMem⟩

/-- Genuine actual fine-boundary circle system. -/
def rim:Rim A₀ where
  opn:=isOpen_univ
  Cir:=Circle D B P
  ring:=ring hG D B P hFiber
  side:=ring_side hG D B hSmall hLarge hCl hReflect hDisj hFin P hFiber
  sub:=ring_on_fine hG D B hLarge hCl hReflect P hFiber
  cover:=ring_cover hG D B hSmall hLarge hCl hReflect hDisj hFin P hFiber
  uniq:=fun I j j' s s' he=>by
    apply Subtype.ext
    have hx:(ring hG D B P hFiber I j).c s∈j.val:=by rw[←ring_range];exact mem_range_self _
    have hy:(ring hG D B P hFiber I j').c s'∈j'.val:=by rw[←ring_range];exact mem_range_self _
    rw[he] at hx
    rw[←chosen_line (P.pr I.1) (P.tp I.1) (P.tr I.1) (bigI I) j] at hx
    rw[←chosen_line (P.pr I.1) (P.tp I.1) (P.tr I.1) (bigI I) j'] at hy
    obtain ⟨t,ht⟩:=hx
    obtain ⟨t',ht'⟩:=hy
    rw[←chosen_line (P.pr I.1) (P.tp I.1) (P.tr I.1) (bigI I) j,←chosen_line (P.pr I.1) (P.tp I.1) (P.tr I.1) (bigI I) j']
    exact same_line_of_meet hG (P.pr I.1) (P.tp I.1) (P.tr I.1) (bigI I)
      (P.period I.1) (P.exactFiber I.1) _ _ (ht.trans ht'.symm)
end GeneralMultibrot.ActualPrimitivePseudoActualRim
