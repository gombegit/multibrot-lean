/- Independent degree-neutral narrow reconstruction with genuinely available prerequisites; does not verify original deeper prepared chain. -/
/- All literal boundary-circle components of a finite covering of
one true annular collar.  A circle is its actual set of physical
points, not a synthetic cyclic label.  The count is the actual local
fiber cardinality, and the normalized collar has exact lifted deck
period. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoActualRing
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualPrimitivePseudoFiniteStripPeriod
open GeneralMultibrot.ActualPrimitivePseudoActualRing
namespace GeneralMultibrot.ActualPrimitivePseudoActualCircleAtlas
set_option maxHeartbeats 1900000
variable {R t δ:ℝ}
variable {X Y:Type}[TopologicalSpace X][TopologicalSpace Y]
variable {G:Y→X}(hG:IsCoveringMap G)
variable (pr:C(Strip R,X))
variable (ht:0<t)(htR:t<R)

def linePoint (ht:0<t)(htR:t<R)(s:ℝ):Strip R:=⟨⟨s,t⟩,⟨ht,htR⟩⟩
variable (J:Set Y)

structure Lift where
  path:C(Strip R,Y)
  proj:∀z,G (path z)=pr z
  sub:range path⊆J

def line {pr:C(Strip R,X)} {J:Set Y} (hlo:0<t)(hhi:t<R)(L:Lift pr (G:=G) J):Set Y:=range fun s:ℝ=>L.path (linePoint hlo hhi s)
def Cir:Set (Set Y):={I|∃L:Lift pr (G:=G) J,line ht htR L=I}
def chosen (I:Cir (G:=G) pr ht htR J):Lift pr (G:=G) J:=I.property.choose
theorem chosen_line (I:Cir (G:=G) pr ht htR J):line ht htR (chosen pr ht htR J I)=I.val:=I.property.choose_spec

variable (hPer:∀n:ℤ,∀z,pr (shift n z)=pr z)
variable (hExact:∀z w:Strip R,pr z=pr w→∃n:ℤ,w=shift n z)

include hG hPer hExact in
theorem actual_lift_translate_of_meet (L M:Lift pr (G:=G) J){z w:Strip R}(he:L.path z=M.path w):
    ∃n:ℤ,∀a:Strip R,M.path (shift n a)=L.path a:=by
  obtain ⟨n,hn⟩:=hExact z w ((L.proj z).symm.trans ((congrArg G he).trans (M.proj w)))
  letI:PreconnectedSpace (Strip R):=isPreconnected_iff_preconnectedSpace.1
    ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt R)).isPreconnected
  have hEq:(fun a=>M.path (shift n a))=L.path:=
    hG.eq_of_comp_eq (M.path.continuous.comp (shift_continuous n)) L.path.continuous
      (funext fun a=>(M.proj _).trans ((hPer n a).trans (L.proj a).symm)) z
      (by rw [←hn];exact he.symm)
  exact ⟨n,congrFun hEq⟩

include hG hPer hExact in
theorem actual_lift_translate_of_line (L M:Lift pr (G:=G) J)(he:line ht htR L=line ht htR M):
    ∃n:ℤ,∀a:Strip R,M.path (shift n a)=L.path a:=by
  have hM:L.path (linePoint ht htR 0)∈line ht htR M:=by rw [←he];exact mem_range_self 0
  obtain ⟨s,hs⟩:=hM
  exact actual_lift_translate_of_meet hG pr J hPer hExact L M hs.symm

include hG hPer hExact in
/-- If two genuine physical lifted annuli meet at any height,
their actual contour circles are the same: integer translation and
actual covering uniqueness identify the entire lifts. -/
theorem same_line_of_meet (L M:Lift pr (G:=G) J){z w:Strip R}(he:L.path z=M.path w):
    line ht htR L=line ht htR M:=by
  obtain ⟨n,hn⟩:=hExact z w ((L.proj z).symm.trans ((congrArg G he).trans (M.proj w)))
  letI:PreconnectedSpace (Strip R):=isPreconnected_iff_preconnectedSpace.1
    ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt R)).isPreconnected
  have hEq: (fun a=>M.path (shift n a))=L.path:=
    hG.eq_of_comp_eq (M.path.continuous.comp (shift_continuous n)) L.path.continuous
      (funext fun a=>(M.proj _).trans ((hPer n a).trans (L.proj a).symm)) z
      (by rw [←hn];exact he.symm)
  have hl(s:ℝ):shift n (linePoint ht htR s)=linePoint ht htR (s+(n:ℝ)):=by
    apply Subtype.ext
    apply Complex.ext <;> simp [linePoint,shift]
  ext y
  constructor
  · rintro ⟨s,rfl⟩
    refine ⟨s+(n:ℝ),?_⟩
    change M.path (linePoint ht htR (s+(n:ℝ)))=L.path (linePoint ht htR s)
    rw[←hl]
    exact congrFun hEq _
  · rintro ⟨s,rfl⟩
    refine ⟨s-(n:ℝ),?_⟩
    change L.path (linePoint ht htR (s-(n:ℝ)))=M.path (linePoint ht htR s)
    rw [←congrFun hEq (linePoint ht htR (s-(n:ℝ))),hl]
    simp

include hG hPer hExact in
/-- There are at most as many genuine circles as the fiber at one
fixed actual marked collar point in this island. -/
theorem actual_circle_count (hFin:(J∩G ⁻¹' {pr (linePoint ht htR 0)}).Finite):
    ENat.card ↥(Cir (G:=G) pr ht htR J)≤(J∩G ⁻¹'{pr (linePoint ht htR 0)}).encard:=by
  let f:Cir (G:=G) pr ht htR J→↥(J∩G ⁻¹'{pr (linePoint ht htR 0)}):=fun I=>
    ⟨(chosen pr ht htR J I).path (linePoint ht htR 0),
      (chosen pr ht htR J I).sub (mem_range_self _),(chosen pr ht htR J I).proj _⟩
  have hf:Injective f:=by
    intro I I' he
    apply Subtype.ext
    rw [←chosen_line pr ht htR J I,←chosen_line pr ht htR J I']
    exact same_line_of_meet hG pr ht htR J hPer hExact _ _ (congrArg Subtype.val he)
  exact ENat.card_le_card_of_injective hf

include hG hPer hExact in
theorem actual_circle_finite (hFin:(J∩G ⁻¹' {pr (linePoint ht htR 0)}).Finite):
    Finite ↥(Cir (G:=G) pr ht htR J):=by
  let f:Cir (G:=G) pr ht htR J→↥(J∩G ⁻¹'{pr (linePoint ht htR 0)}):=fun I=>
    ⟨(chosen pr ht htR J I).path (linePoint ht htR 0),
      (chosen pr ht htR J I).sub (mem_range_self _),(chosen pr ht htR J I).proj _⟩
  letI:Finite ↥(J∩G ⁻¹'{pr (linePoint ht htR 0)}):=hFin.to_subtype
  exact Finite.of_injective f (fun I I' he=>Subtype.ext
    (by rw [←chosen_line pr ht htR J I,←chosen_line pr ht htR J I']
        exact same_line_of_meet hG pr ht htR J hPer hExact _ _ (congrArg Subtype.val he)))

include hG in
theorem actual_lift_through {A:Set X}{x:Y}(hJ:J=connectedComponentIn (G⁻¹' A) x)
    (hPr:range pr⊆A){y:Y}(hy:y∈J)(z:Strip R)(hY:G y=pr z):
    ∃L:Lift pr (G:=G) J,L.path z=y:=by
  letI:ContractibleSpace (Strip R):=((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt R)).contractibleSpace ⟨(z:ℂ),z.property⟩
  letI:LocallyPathConnectedSpace (Strip R):=(isOpen_S R).locallyPathConnectedSpace
  obtain ⟨L,⟨hL0,hL⟩,_⟩:=hG.existsUnique_continuousMap_lifts pr z y hY
  have hLp(a:Strip R):G (L a)=pr a:=congrFun hL a
  have hSub:range L⊆G⁻¹' A:=by rintro _ ⟨a,rfl⟩;change G (L a)∈A;rw [hLp];exact hPr (mem_range_self _)
  have hIJ:range L⊆J:=by
    have hy':y∈connectedComponentIn (G⁻¹' A) x:=by rwa [←hJ]
    rw [hJ,connectedComponentIn_eq hy']
    exact (isPreconnected_range L.continuous).subset_connectedComponentIn ⟨z,hL0⟩ hSub
  exact ⟨⟨L,hLp,hIJ⟩,hL0⟩

include hG in
/-- Every actual point above the physical contour in an actual
enlarged island has one of these genuine circle labels. -/
theorem actual_cover_circle {A:Set X}{x:Y}(hJ:J=connectedComponentIn (G⁻¹' A) x)
    (hPr:range pr⊆A){y:Y}(hy:y∈J){s:ℝ}(hY:G y=pr (linePoint ht htR s)):
    ∃I:Cir (G:=G) pr ht htR J,y∈I.val:=by
  let z:=linePoint ht htR s
  obtain ⟨L,hL⟩:=actual_lift_through hG pr J hJ hPr hy z hY
  exact ⟨⟨line ht htR L,⟨L,rfl⟩⟩,⟨s,hL⟩⟩

variable (hOpen:IsOpenMap pr)(hFin:∀x:X,(G ⁻¹' {x}).Finite)
variable (hδ:0<δ)(hδt:δ<t)(hδR:t+δ<R)

include hG hPer hExact hOpen hFin hδ hδt hδR in
/-- A literal circle label carries an actual two-sided ring.
Its image at height zero is exactly the chosen circle. Every ring
point lies in the original actual island. -/
theorem actual_ring_of_circle (I:Cir (G:=G) pr ht htR J):
    ∃C:GeneralMultibrot.RouteOrder.Ring Y,
      range C.c=I.val∧
      (∀s r,r∈Ioo (-1:ℝ) 1→C.E (s,r)∈J∧
        ∃z:Strip R,z.val.im=t+δ*r∧G (C.E (s,r))=pr z∧
          C.E (s,r)=(chosen pr ht htR J I).path z)∧
      ∀r∈Ioo (-1:ℝ) 1,∀z:Strip R,z.val.im=t+δ*r→
        ∃s:ℝ,C.E (s,r)=(chosen pr ht htR J I).path z:=by
  let L:=chosen pr ht htR J I
  let z:=linePoint ht htR 0
  obtain ⟨k,hk,hPerL,hExactL⟩:=actual_exact_lift_period hG pr L.path L.proj hPer z (hFin _) hExact
  let C:=actualRing L.path hk hδ hδt hδR z (actual_lift_open hG pr L.path L.proj hOpen) hPerL hExactL
  have hAt(s r:ℝ)(hr:r∈Ioo (-1:ℝ) 1):
      C.E (s,r)=L.path ⟨ringArg k t δ (s,r),arg_inside hδ hδt hδR _ hr⟩:=
    extended_eq L.path z (arg_inside hδ hδt hδR _ hr)
  have hK:(0:ℝ)<k:=by exact_mod_cast hk
  have hl(s:ℝ):
      (⟨ringArg k t δ (s,0),arg_inside hδ hδt hδR _ (by norm_num)⟩:Strip R)=linePoint ht htR ((k:ℝ)*s):=by
    apply Subtype.ext
    apply Complex.ext <;> simp [ringArg,linePoint]
  refine ⟨C,?_,?_,?_⟩
  · rw [←chosen_line pr ht htR J I]
    ext y
    constructor
    · rintro ⟨s,rfl⟩
      refine ⟨(k:ℝ)*s,?_⟩
      change L.path (linePoint ht htR ((k:ℝ)*s))=C.E (s,0)
      rw [hAt _ _ (by norm_num),hl]
    · rintro ⟨s,rfl⟩
      refine ⟨s/k,?_⟩
      change C.E (s/k,0)=L.path (linePoint ht htR s)
      rw [hAt _ _ (by norm_num),hl]
      have he:(k:ℝ)*(s/k)=s:=by field_simp
      rw [he]
  · intro s r hr
    rw [hAt _ _ hr]
    exact ⟨L.sub (mem_range_self _),⟨_,rfl,L.proj _,rfl⟩⟩
  · intro r hr z hz
    refine ⟨z.val.re/k,?_⟩
    rw [hAt _ _ hr]
    apply congrArg L.path
    apply Subtype.ext
    apply Complex.ext
    · change (k:ℝ)*(z.val.re/k)=z.val.re
      field_simp
    · change t+δ*r=z.val.im
      exact hz.symm

end GeneralMultibrot.ActualPrimitivePseudoActualCircleAtlas
