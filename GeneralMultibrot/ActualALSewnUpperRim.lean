/- Recovery rederivation of genuine circle/ring collars for the
actual enlarged sewn upper islands, by the same generic checked
finite-cover circle atlas. -/
module
public import GeneralMultibrot.ActualALSewnUpperArch
public import GeneralMultibrot.PrimitiveActualCircleAtlas
public import GeneralMultibrot.RouteOrderG
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnUpperCollarGeometry GeneralMultibrot.ActualALSewnUpperArch
open GeneralMultibrot.ActualALSewnEnlargedIslandRank GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveFiniteStripLiftPeriod GeneralMultibrot.PrimitiveActualCircleAtlas
namespace GeneralMultibrot.ActualALSewnUpperRim
set_option maxHeartbeats 3200000
set_option Elab.async false
variable {d t₀ e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t₀]) e}{D:RegularData R}{w:target R}
variable {M:LocalMarks (p:=p) (τ:=τ) D w}
variable (Q:UpperCollars D w M)
variable {S:Type}[TopologicalSpace S]
variable (G:S→target R)(hG:IsCoveringMap G)
variable (hFin:∀x:target R,(G⁻¹'{x}).Finite)
local notation "X₀"=>target R
def t(i:ZMod p):ℝ:=Q.r i
def Rbig(i:ZMod p):ℝ:=Q.big i
def delta(i:ZMod p):ℝ:=min (t Q i) (Rbig Q i-t Q i)/2
theorem t_pos(i:ZMod p):0<t Q i:=Q.pos i
theorem t_lt(i:ZMod p):t Q i<Rbig Q i:=Q.lt i
theorem delta_bounds (i:ZMod p):0<delta Q i∧delta Q i<t Q i∧t Q i+delta Q i<Rbig Q i:=by
  have h1:=t_pos Q i
  have h2:=t_lt Q i
  have hp:0<Rbig Q i-t Q i:=sub_pos.2 h2
  refine ⟨half_pos (lt_min h1 hp),?_,?_⟩
  · exact (half_lt_self (lt_min h1 hp)).trans_le (min_le_left _ _)
  · have he:delta Q i<Rbig Q i-t Q i:=(half_lt_self (lt_min h1 hp)).trans_le (min_le_right _ _)
    linarith
def pr(i:ZMod p):C(Strip (Rbig Q i),target R):=Q.pr i
theorem pr_open(i:ZMod p):IsOpenMap (pr Q i):=Q.prOpen i
theorem pr_period(i:ZMod p)(n:ℤ)(z:Strip (Rbig Q i)):pr Q i (shift n z)=pr Q i z:=Q.period i n z
theorem pr_exact(i:ZMod p)(v z:Strip (Rbig Q i))(he:pr Q i v=pr Q i z):∃n:ℤ,z=shift n v:=Q.fibers i v z he
theorem pr_inside(i:ZMod p):range (pr Q i)⊆Q.large i:=by
  rintro _ ⟨z,rfl⟩;exact Q.prMaps i z

def Circle (I:Isl Q G):Type:=
  ↥(Cir (G:=G) (pr Q I.1) (t_pos Q I.1) (t_lt Q I.1) I.2.val)

include hG hFin in
theorem circle_finite (I:Isl Q G):Finite (Circle Q G I):=
  actual_circle_finite hG (pr Q I.1) (t_pos Q I.1) (t_lt Q I.1) I.2.val (pr_period Q I.1) (pr_exact Q I.1)
    ((hFin _).subset inter_subset_right)

include hG hFin in
theorem ring_exists (I:Isl Q G)(j:Circle Q G I):
    ∃R:GeneralMultibrot.RouteOrder.Ring S,
      range R.c=j.val∧(∀s r,r∈Ioo (-1:ℝ) 1→R.E (s,r)∈I.2.val∧
        ∃z:Strip (Rbig Q I.1),z.val.im=t Q I.1+delta Q I.1*r∧G (R.E (s,r))=pr Q I.1 z∧
          R.E (s,r)=(chosen (pr Q I.1) (t_pos Q I.1) (t_lt Q I.1) I.2.val j).path z)∧
      ∀r∈Ioo (-1:ℝ) 1,∀z:Strip (Rbig Q I.1),z.val.im=t Q I.1+delta Q I.1*r→
        ∃s:ℝ,R.E (s,r)=(chosen (pr Q I.1) (t_pos Q I.1) (t_lt Q I.1) I.2.val j).path z:=by
  have hδ:=delta_bounds Q I.1
  exact actual_ring_of_circle hG (pr Q I.1) (t_pos Q I.1) (t_lt Q I.1) I.2.val (pr_period Q I.1)
    (pr_exact Q I.1) (pr_open Q I.1) hFin hδ.1 hδ.2.1 hδ.2.2 j

def ring (I:Isl Q G)(j:Circle Q G I):GeneralMultibrot.RouteOrder.Ring S:=(ring_exists Q G hG hFin I j).choose
theorem ring_range (I:Isl Q G)(j:Circle Q G I):range (ring Q G hG hFin I j).c=j.val:=
  (ring_exists Q G hG hFin I j).choose_spec.1
theorem ring_point (I:Isl Q G)(j:Circle Q G I)(s r:ℝ)(hr:r∈Ioo (-1:ℝ) 1):
    (ring Q G hG hFin I j).E (s,r)∈I.2.val∧
    ∃z:Strip (Rbig Q I.1),z.val.im=t Q I.1+delta Q I.1*r∧G ((ring Q G hG hFin I j).E (s,r))=pr Q I.1 z:=
  by
    obtain ⟨hJ,z,hz,hPr,hL⟩:=(ring_exists Q G hG hFin I j).choose_spec.2.1 _ _ hr
    exact ⟨hJ,z,hz,hPr⟩

theorem ring_lift_point (I:Isl Q G)(j:Circle Q G I)(s r:ℝ)(hr:r∈Ioo (-1:ℝ) 1):
    (ring Q G hG hFin I j).E (s,r)∈I.2.val∧
      ∃z:Strip (Rbig Q I.1),z.val.im=t Q I.1+delta Q I.1*r∧
        (ring Q G hG hFin I j).E (s,r)=(chosen (pr Q I.1) (t_pos Q I.1) (t_lt Q I.1) I.2.val j).path z:=by
  obtain ⟨hJ,z,hz,hPr,hL⟩:=(ring_exists Q G hG hFin I j).choose_spec.2.1 _ _ hr
  exact ⟨hJ,z,hz,hL⟩

theorem ring_all_height (I:Isl Q G)(j:Circle Q G I)(r:ℝ)(hr:r∈Ioo (-1:ℝ) 1)
    (z:Strip (Rbig Q I.1))(hz:z.val.im=t Q I.1+delta Q I.1*r):
    ∃s:ℝ,(ring Q G hG hFin I j).E (s,r)=(chosen (pr Q I.1) (t_pos Q I.1) (t_lt Q I.1) I.2.val j).path z:=
  (ring_exists Q G hG hFin I j).choose_spec.2.2 _ hr z hz

/-- Every actual regular point in an enlarged island lying over any
given physical collar height in its marked band belongs to the
corresponding true lifted ring at exactly that height. -/
theorem actual_ring_height_exhaust (I:Isl Q G){y:S}(hy:y∈I.2.val)
    (z:Strip (Rbig Q I.1))(hY:G y=pr Q I.1 z)
    (r:ℝ)(hr:r∈Ioo (-1:ℝ) 1)(hZ:z.val.im=t Q I.1+delta Q I.1*r):
    ∃j:Circle Q G I,∃s:ℝ,y=(ring Q G hG hFin I j).E (s,r):=by
  obtain ⟨x,hx,hI⟩:=I.2.property
  obtain ⟨L,hL⟩:=actual_lift_through hG (pr Q I.1) I.2.val hI (pr_inside Q I.1) hy z hY
  let j:Circle Q G I:=⟨line (pr Q I.1) (t_pos Q I.1) (t_lt Q I.1) I.2.val L,⟨L,rfl⟩⟩
  let M:=chosen (pr Q I.1) (t_pos Q I.1) (t_lt Q I.1) I.2.val j
  have hEq:line (pr Q I.1) (t_pos Q I.1) (t_lt Q I.1) I.2.val L=line (pr Q I.1) (t_pos Q I.1) (t_lt Q I.1) I.2.val M:=
    (chosen_line (pr Q I.1) (t_pos Q I.1) (t_lt Q I.1) I.2.val j).symm
  obtain ⟨n,hN⟩:=actual_lift_translate_of_line hG (pr Q I.1) (t_pos Q I.1) (t_lt Q I.1) I.2.val
    (pr_period Q I.1) (pr_exact Q I.1) L M hEq
  have hz:(shift n z).val.im=t Q I.1+delta Q I.1*r:=by simpa [shift] using hZ
  obtain ⟨s,hs⟩:=ring_all_height Q G hG hFin I j r hr (shift n z) hz
  exact ⟨j,s,(hs.trans ((hN z).trans hL)).symm⟩

theorem collar_fine_iff (i:ZMod p)(z:Strip (Rbig Q i)):
    (pr Q i z:X₀).val∈M.V i↔z.val.im<t Q i:=Q.fine i z

theorem ring_on_fine (I:Isl Q G)(j:Circle Q G I)(s:ℝ):
    (ring Q G hG hFin I j).c s∈fineClosed Q G I:=by
  obtain ⟨hI,z,hz,hPr⟩:=ring_point Q G hG hFin I j s 0 (by norm_num)
  have hHeight:z.val.im=Q.r I.1:=by simpa [t] using hz
  have hFr: (pr Q I.1 z).val∈frontier (M.V I.1):=(Q.frontier I.1 z).2 hHeight
  refine ⟨hI,?_⟩
  change (G ((ring Q G hG hFin I j).E (s,0))).val∈closure (M.V I.1)
  rw [hPr]
  exact frontier_subset_closure hFr

variable [Finite (Isl Q G)]
theorem ring_side (I:Isl Q G)(j:Circle Q G I)(T:Set (Isl Q G))(hIT:I∉T):
    GeneralMultibrot.RouteOrder.Side ((arch Q G hG).S T) (ring Q G hG hFin I j):=by
  intro s r hr
  let x:=(ring Q G hG hFin I j).E (s,r)
  obtain ⟨hI,z,hz,hPr⟩:=ring_point Q G hG hFin I j s r hr
  have hB:physicalG G x∈M.V I.1↔r<0:=by
    change (G x).val∈M.V I.1↔r<0
    unfold x
    rw [hPr,collar_fine_iff Q I.1 z,hz]
    have hδ:0<delta Q I.1:=(delta_bounds Q I.1).1
    constructor <;> intro he <;> nlinarith
  constructor
  · intro hS
    by_contra! hn
    exact hS.2 (mem_iUnion.2 ⟨I,mem_iUnion.2 ⟨hIT,hI,(hB.2 hn)⟩⟩)
  · intro hr0
    refine ⟨trivial,?_⟩
    intro h
    obtain ⟨I',h'⟩:=mem_iUnion.1 h
    obtain ⟨hT,hF⟩:=mem_iUnion.1 h'
    have he:I'=I:=actual_component_mark_unique Q G I' I hF.1 hI
    subst I'
    exact (not_lt_of_ge hr0) (hB.1 hF.2)

theorem ring_cover (I:Isl Q G)(x:S)(hx:x∈fineClosed Q G I)
    (hOut:x∈(arch Q G hG).S ∅):
    ∃j:Circle Q G I,∃s∈Ico (0:ℝ) 1,x=(ring Q G hG hFin I j).c s:=by
  have hNot:physicalG G x∉M.V I.1:=
    fun hB=>hOut.2 (mem_iUnion.2 ⟨I,mem_iUnion.2 ⟨by simp,hx.1,hB⟩⟩)
  have hFr:physicalG G x∈frontier (M.V I.1):=by
    rw[frontier,(M.openV I.1).interior_eq]
    exact ⟨hx.2,hNot⟩
  obtain ⟨z,hz,hPr⟩:=Q.contourSurj I.1 (G x) hFr
  have hLine:z=linePoint (t_pos Q I.1) (t_lt Q I.1) z.val.re:=by
    apply Subtype.ext
    apply Complex.ext <;> simp[linePoint,t,hz]
  have hY:G x=pr Q I.1 (linePoint (t_pos Q I.1) (t_lt Q I.1) z.val.re):=by
    rw[←hLine];exact hPr.symm
  obtain ⟨y,hy,hI⟩:=I.2.property
  obtain ⟨j,hj⟩:=actual_cover_circle hG (pr Q I.1) (t_pos Q I.1) (t_lt Q I.1) I.2.val hI
    (pr_inside Q I.1) hx.1 hY
  have hMem:x∈range (ring Q G hG hFin I j).c:=(ring_range Q G hG hFin I j).ge hj
  obtain ⟨s,hs,he⟩:=GeneralMultibrot.RouteOrder.Ring.fract _ hMem
  exact ⟨j,s,hs,he⟩

def rim:GeneralMultibrot.RouteOrder.Rim (arch Q G hG) where
  opn:=isOpen_univ
  Cir:=Circle Q G
  ring:=ring Q G hG hFin
  side:=ring_side Q G hG hFin
  sub:=ring_on_fine Q G hG hFin
  cover:=ring_cover Q G hG hFin
  uniq:=fun I j j' s s' h=>by
    apply Subtype.ext
    have hx:(ring Q G hG hFin I j).c s∈j.val:=by rw [←ring_range];exact mem_range_self _
    have hy:(ring Q G hG hFin I j').c s'∈j'.val:=by rw [←ring_range];exact mem_range_self _
    rw [h] at hx
    rw [←chosen_line (pr Q I.1) (t_pos Q I.1) (t_lt Q I.1) I.2.val j] at hx
    rw [←chosen_line (pr Q I.1) (t_pos Q I.1) (t_lt Q I.1) I.2.val j'] at hy
    obtain ⟨a,ha⟩:=hx
    obtain ⟨b,hb⟩:=hy
    rw [←chosen_line (pr Q I.1) (t_pos Q I.1) (t_lt Q I.1) I.2.val j,
      ←chosen_line (pr Q I.1) (t_pos Q I.1) (t_lt Q I.1) I.2.val j']
    exact same_line_of_meet hG (pr Q I.1) (t_pos Q I.1) (t_lt Q I.1) I.2.val
      (pr_period Q I.1) (pr_exact Q I.1) _ _ (ha.trans hb.symm)

include hG hFin in
/-- Every lifted genuine contour circle contains a distinct point
of the actual chosen contour parameter's covering fiber. -/
theorem actual_ring_count (I:Isl Q G):
    ENat.card (Circle Q G I)≤
      (I.2.val∩G⁻¹'{pr Q I.1 (linePoint (t_pos Q I.1) (t_lt Q I.1) 0)}).encard:=
  actual_circle_count hG (pr Q I.1) (t_pos Q I.1) (t_lt Q I.1) I.2.val (pr_period Q I.1) (pr_exact Q I.1)
    ((hFin _).subset inter_subset_right)

end GeneralMultibrot.ActualALSewnUpperRim
