/- Source-only corrected-map integration; not a post-recovery kernel lock. -/
/- Actual fine-island contour circle atlas and its two-sided
ring collars, on the regular Galois surface of the prepared
physical iterate. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoUpperArch
public import GeneralMultibrot.PrimitiveActualCircleAtlas
public import GeneralMultibrot.RouteOrderG
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoRawUpperChain
open GeneralMultibrot.ActualPrimitivePseudoTargetEndAtlas
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoUpperMarkedEnds
open GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp GeneralMultibrot.ActualPrimitivePhysicalCollarClamp
open GeneralMultibrot.ActualPrimitivePseudoUpperArch GeneralMultibrot.ActualPrimitivePseudoPreparedFineFill
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.PrimitiveActualRegularCover GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.PrimitiveFiniteStripLiftPeriod GeneralMultibrot.PrimitiveActualCircleAtlas
namespace GeneralMultibrot.ActualPrimitivePseudoRim
set_option maxHeartbeats 2900000
set_option Elab.async false
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer
variable {S:Type}[TopologicalSpace S]
variable (G:S→↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer))(hG:IsCoveringMap G)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable (hFin:∀x:↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer),(G ⁻¹' {x}).Finite)

def t (i:ZMod p):ℝ:=Q.r (some (phase i))
def delta (i:ZMod p):ℝ:=min (t Q i) (Rbig Q i-t Q i)/2
theorem t_pos (i:ZMod p):0<t Q i:=Q.hrPos _
theorem t_lt (i:ZMod p):t Q i<Rbig Q i:=(Rbig_bounds Q i).1
theorem delta_bounds (i:ZMod p):0<delta Q i∧delta Q i<t Q i∧t Q i+delta Q i<Rbig Q i:=by
  have h1:=t_pos Q i
  have h2:=t_lt Q i
  have hp:0<Rbig Q i-t Q i:=sub_pos.2 h2
  refine ⟨half_pos (lt_min h1 hp),?_,?_⟩
  · exact (half_lt_self (lt_min h1 hp)).trans_le (min_le_left _ _)
  · have he:delta Q i<Rbig Q i-t Q i:=(half_lt_self (lt_min h1 hp)).trans_le (min_le_right _ _)
    linarith
theorem strip_hi (i:ZMod p):Rbig Q i≤h (some (phase i)):=
  (((Rbig_bounds Q i).2.le.trans (Q.L.half _))).trans (half_le_self (H.pos _).le)

theorem physical_collar_regular (i:ZMod p)(z:Strip (Rbig Q i)):P (some (phase i)) z.val∈X₀:=by
  have hMap: P (some (phase i)) z.val∈physicalDomain U K:=
    (H.af _).maps (S_mono (strip_hi Q i) z.property)
  exact ⟨hMap.1,fun he=>hMap.2 (actual_values_in_cores Q he)⟩

def pr (i:ZMod p):C(Strip (Rbig Q i),X₀):=
  ⟨fun z=>⟨P (some (phase i)) z.val,physical_collar_regular Q i z⟩,
    (continuousOn_iff_continuous_domRestrict.1 ((H.af _).diff.continuousOn.mono (S_mono (strip_hi Q i)))).subtype_mk _⟩

theorem pr_open (i:ZMod p):IsOpenMap (pr Q i):=by
  intro O hO
  let V:Set ℂ:=Subtype.val '' O
  have hVo:IsOpen V:=(isOpen_S _).isOpenMap_subtype_val _ hO
  have hv:V⊆CanonicalQuadCore.S (h (some (phase i))):=
    (image_subset_iff.2 (fun z hz=>S_mono (strip_hi Q i) z.property))
  have he:pr Q i '' O=Subtype.val ⁻¹' (P (some (phase i)) '' V):=by
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩;exact ⟨v.val,⟨v,hv,rfl⟩,rfl⟩
    · rintro ⟨v,⟨u,hu,rfl⟩,he⟩;exact ⟨u,hu,Subtype.ext he⟩
  rw [he]
  exact (image_open (H.af _) hVo hv).preimage continuous_subtype_val

theorem pr_period (i:ZMod p)(n:ℤ)(z:Strip (Rbig Q i)):
    pr Q i (shift n z)=pr Q i z:=Subtype.ext ((H.af _).per (S_mono (strip_hi Q i) z.property) n)
theorem pr_exact (i:ZMod p)(v z:Strip (Rbig Q i))(he:pr Q i v=pr Q i z):
    ∃n:ℤ,z=shift n v:=by
  obtain ⟨n,hn⟩:=Q.L.fibers (some (phase i)) v.val (S_mono (Rbig_bounds Q i).2.le v.property)
      z.val (S_mono (Rbig_bounds Q i).2.le z.property) (congrArg Subtype.val he)
  exact ⟨n,Subtype.ext hn⟩
theorem pr_inside (i:ZMod p):range (pr Q i)⊆large Q i (Rbig Q i):=by
  rintro _ ⟨z,rfl⟩
  exact Or.inr ⟨z.val,z.property,rfl⟩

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

/-- The physical target point is inside the fine open phase
precisely below its actual marked height. -/
theorem collar_fine_iff (i:ZMod p)(z:Strip (Rbig Q i)):
    (pr Q i z:X₀).val∈Q.M.B i↔z.val.im<t Q i:=by
  constructor
  · intro hz
    rw [actual_prepared_fine_fill Q i] at hz
    rcases hz with hK|⟨v,hv,he⟩
    · exact False.elim (((H.af _).maps (S_mono (strip_hi Q i) z.property)).2 (mem_iUnion.2 ⟨phase i,hK⟩))
    · have hL: v∈CanonicalQuadCore.S (Q.L.k (some (phase i))):=S_mono ((Rbig_bounds Q i).1.le.trans (Rbig_bounds Q i).2.le) hv
      obtain ⟨n,hn⟩:=Q.L.fibers _ v hL z.val (S_mono (Rbig_bounds Q i).2.le z.property) he
      have hIm:z.val.im=v.im:=by simpa using congrArg Complex.im hn
      exact hIm ▸ hv.2
  · intro hz
    exact actual_prepared_low_inside Q i ⟨z.val,⟨z.property.1,hz⟩,rfl⟩

theorem ring_on_fine (I:Isl Q G)(j:Circle Q G I)(s:ℝ):
    (ring Q G hG hFin I j).c s∈fineClosed Q G I:=by
  obtain ⟨hI,z,hz,hPr⟩:=ring_point Q G hG hFin I j s 0 (by norm_num)
  have hHeight:z.val.im=Q.r (some (phase I.1)):=by simpa [t] using hz
  have hFr:=actual_prepared_height_line Q I.1 hHeight
  refine ⟨hI,?_⟩
  change (G ((ring Q G hG hFin I j).E (s,0))).val∈closure (Q.M.B I.1)
  rw [hPr]
  exact frontier_subset_closure hFr

variable [Finite (Isl Q G)]
theorem ring_side (I:Isl Q G)(j:Circle Q G I)(T:Set (Isl Q G))(hIT:I∉T):
    GeneralMultibrot.RouteOrder.Side ((arch Q G hG Ex).S T) (ring Q G hG hFin I j):=by
  intro s r hr
  let x:=(ring Q G hG hFin I j).E (s,r)
  obtain ⟨hI,z,hz,hPr⟩:=ring_point Q G hG hFin I j s r hr
  have hB:physicalG G x∈Q.M.B I.1↔r<0:=by
    change (G x).val∈Q.M.B I.1↔r<0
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
    (hOut:x∈(arch Q G hG Ex).S ∅):
    ∃j:Circle Q G I,∃s∈Ico (0:ℝ) 1,x=(ring Q G hG hFin I j).c s:=by
  have hNot:physicalG G x∉Q.M.B I.1:=
    fun hB=>hOut.2 (mem_iUnion.2 ⟨I,mem_iUnion.2 ⟨by simp,hx.1,hB⟩⟩)
  have hFr:physicalG G x∈frontier (Q.M.B I.1):=by
    rw [frontier,(Q.M.Bopen I.1).interior_eq]
    exact ⟨hx.2,hNot⟩
  rw [Q.hFr I.1] at hFr
  obtain ⟨s,hs,hEq⟩:=hFr
  have hY:G x=pr Q I.1 (linePoint (t_pos Q I.1) (t_lt Q I.1) s):=by
    apply Subtype.ext
    change physicalG G x=P (some (phase I.1)) ⟨s,t Q I.1⟩
    rw [←hEq]
    apply congrArg (P (some (phase I.1)))
    apply Complex.ext <;> simp [t]
    rfl
  obtain ⟨y,hy,hI⟩:=I.2.property
  obtain ⟨j,hj⟩:=actual_cover_circle hG (pr Q I.1) (t_pos Q I.1) (t_lt Q I.1) I.2.val hI
    (pr_inside Q I.1) hx.1 hY
  have hMem:x∈range (ring Q G hG hFin I j).c:=by rw [ring_range Q G hG hFin I j];exact hj
  obtain ⟨s,hs,he⟩:=GeneralMultibrot.RouteOrder.Ring.fract _ hMem
  exact ⟨j,s,hs,he⟩

def rim:GeneralMultibrot.RouteOrder.Rim (arch Q G hG Ex) where
  opn:=isOpen_univ
  Cir:=Circle Q G
  ring:=ring Q G hG hFin
  side:=ring_side Q G hG Ex hFin
  sub:=ring_on_fine Q G hG hFin
  cover:=ring_cover Q G hG Ex hFin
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

end GeneralMultibrot.ActualPrimitivePseudoRim
