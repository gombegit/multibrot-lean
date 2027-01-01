/- Recovery reconstruction: genuine common upper enlarged collars
of a finite regular sewn return, retaining the original canonical AF
coordinates and actual thin contour radius. -/
module
public import GeneralMultibrot.ActualALEnlargedCollarClamp
public import GeneralMultibrot.ActualALSewnEscapeArch
public import GeneralMultibrot.PrimitiveFiniteStripLiftPeriod
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnEnlargedIslandRank GeneralMultibrot.ActualALEnlargedCollarClamp
open GeneralMultibrot.ActualPrimitivePhysicalCollarClamp GeneralMultibrot.ActualALSewnEscapeArch
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.RouteOrder
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.PrimitiveFiniteStripLiftPeriod
namespace GeneralMultibrot.ActualALSewnUpperCollarGeometry
set_option maxHeartbeats 3500000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R)(w:target R)
variable (M:LocalMarks (p:=p) (τ:=τ) D w)

structure UpperCollars where
  r:ZMod p→ℝ
  big:ZMod p→ℝ
  large:ZMod p→Set (target R)
  pr:∀i,C(Strip (big i),↥(target R))
  pos:∀i,0<r i
  lt:∀i,r i<big i
  largeOpen:∀i,IsOpen (large i)
  disj:Pairwise (Disjoint on large)
  smallSub:∀i,small D w M i⊆large i
  closedSub:∀i (x:target R),x.val∈closure (M.V i)→x∈large i
  prMaps:∀i z,pr i z∈large i
  prOpen:∀i,IsOpenMap (pr i)
  period:∀i n z,pr i (shift n z)=pr i z
  fibers:∀i z v,pr i z=pr i v→∃n:ℤ,v=shift n z
  fine:∀i z,(pr i z).val∈M.V i↔z.val.im<r i
  fineClosed:∀i z,(pr i z).val∈closure (M.V i)↔z.val.im≤r i
  frontier:∀i z,(pr i z).val∈frontier (M.V i)↔z.val.im=r i
  contourSurj:∀i (x:target R),x.val∈_root_.frontier (M.V i)→
    ∃z:Strip (big i),z.val.im=r i∧pr i z=x
  smallRank:∀i,Gen τ (small D w M i)
  largeRank:∀i,Gen τ (large i)
  clamp:∀i,∃T:C(unitInterval×large i,↥(target R)),
    (∀x,T (0,x)=x.val)∧(∀s x,T (s,x)∈large i)∧
    (∀x,T (1,x)∈small D w M i)∧
    ∀s (x:large i),x.val∈small D w M i→T (s,x)∈small D w M i

variable {Q:Fin p→Set ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (C:PhysicalHoles B.D Q)(H:Sys (physicalDomain B.D Q) (physicalF B.D Q) P h)
variable (L:LowSystem H)(Ex:EndExhaustion (U:=B.D) (K:=Q) P h)
variable (a:Option (Fin p)→ℝ)

include C Ex in
theorem actual_upper_collars_chosen_core
    (hA:∀i:ZMod p,0<a (some (phase i))∧a (some (phase i))<L.k (some (phase i)))
    (hV:∀i,M.V i=Q (phase i)∪P (some (phase i)) '' S (a (some (phase i))))
    (hFr:∀i,frontier (M.V i)=(fun s:ℝ=>P (some (phase i)) ((s:ℂ)+(a (some (phase i)):ℂ)*Complex.I)) '' Icc 0 1)
    (hPunc:punctures R⊆⋃j,Q j)
    (hRank:∀i,Gen τ (small D w M i)):
    ∃G:UpperCollars D w M,
      (∀i,G.r i=a (some (phase i)))∧
      (∀i,G.big i=(a (some (phase i))+L.k (some (phase i)))/2)∧
      (∀i,G.large i=sewnLarge (R:=R) H L a i)∧
      (∀i (z:Strip (G.big i)),(G.pr i z:ℂ)=P (some (phase i)) z.val):=by
  let r:ZMod p→ℝ:=fun i=>a (some (phase i))
  let big:=Rbig H L a
  let large:=sewnLarge (R:=R) H L a
  have hPos(i:ZMod p):0<r i:=(hA i).1
  have hlt(i:ZMod p):r i<big i:=by dsimp[r,big,Rbig];linarith[(hA i).2]
  have hBK(i:ZMod p):big i<L.k (some (phase i)):=by dsimp[big,Rbig];linarith[(hA i).2]
  have hKL(i:ZMod p):L.k (some (phase i))<h (some (phase i)):=
    (L.half _).trans_lt (half_lt_self (H.pos _))
  have hBH(i:ZMod p):big i<h (some (phase i)):=(hBK i).trans (hKL i)
  have hRH(i:ZMod p):r i<h (some (phase i)):=(hlt i).trans (hBH i)
  have hMap(i:ZMod p)(z:Strip (big i)):P (some (phase i)) z.val∈physicalDomain B.D Q:=
    (H.af _).maps (S_mono (hBH i).le z.property)
  let pr:∀i,C(Strip (big i),↥(target R)):=fun i=>
    ⟨fun z=>⟨P (some (phase i)) z.val,(hMap i z).1,fun h=> (hMap i z).2 (hPunc h)⟩,
      (continuousOn_iff_continuous_restrict.1 ((H.af (some (phase i))).diff.continuousOn.mono (S_mono (hBH i).le))).subtype_mk _⟩
  have hOpen(i:ZMod p):IsOpen (large i):=
    (actual_fill_open C H Ex (phase i) ((hPos i).trans (hlt i)) (hBH i).le).preimage continuous_subtypeVal
  have hDis:Pairwise (Disjoint on large):=by
    intro i j hij
    have hp:phase i≠phase j:=fun he=>hij ((ZMod.finEquiv p).symm.injective he)
    refine disjoint_left.2 ?_
    rintro x (hx|hx) (hy|hy)
    · exact disjoint_left.1 (C.disj _ _ hp) hx hy
    · obtain ⟨z,hz,he⟩:=hy
      exact (hMap j ⟨z,hz⟩).2 (mem_iUnion.2 ⟨phase i,he.symm ▸ hx⟩)
    · obtain ⟨z,hz,he⟩:=hx
      exact (hMap i ⟨z,hz⟩).2 (mem_iUnion.2 ⟨phase j,he.symm ▸ hy⟩)
    · obtain ⟨z,hz,hze⟩:=hx
      obtain ⟨v,hv,hve⟩:=hy
      let x':physicalDomain B.D Q:=⟨x.val,hze ▸ hMap i ⟨z,hz⟩⟩
      exact disjoint_left.1 (Odisj H L (show some (phase i)≠some (phase j) from fun he=>hp (Option.some.inj he)))
        (show x'∈O H L (some (phase i)) from ⟨z,S_mono (hBK i).le hz,hze⟩)
        (show x'∈O H L (some (phase j)) from ⟨v,S_mono (hBK j).le hv,hve⟩)
  have hClamp(i:ZMod p):small D w M i⊆large i∧
      ∃T:C(I×large i,↥(target R)),
        (∀x,T (0,x)=x.val)∧(∀s x,T (s,x)∈large i)∧
        (∀x,T (1,x)∈small D w M i)∧
        ∀s (x:large i),x.val∈small D w M i→T (s,x)∈small D w M i:=
    actual_sewn_enlarged_clamp D w M C H L a Ex hA hV hPunc i
  have hCl(i:ZMod p)(x:target R)(hx:x.val∈closure (M.V i)):x∈large i:=
    actual_closed_contour_subset_fill (Q:=Q) (P:=P) (hPos i) (hlt i) (hV i) (hFr i) hx
  have hPrM(i:ZMod p)(z:Strip (big i)):pr i z∈large i:=Or.inr ⟨z.val,z.property,rfl⟩
  have hPrOpen(i:ZMod p):IsOpenMap (pr i):=by
    intro O₀ hO
    let O':Set ℂ:=((↑):Strip (big i)→ℂ) '' O₀
    have hO':IsOpen O':=(isOpen_S _).isOpenMap_subtype_val _ hO
    have hOs:O'⊆S (h (some (phase i))):=by rintro _ ⟨z,hz,rfl⟩;exact S_mono (hBH i).le z.property
    have he:pr i '' O₀=Subtype.val ⁻¹'(P (some (phase i)) '' O'):=by
      ext x;constructor
      · rintro ⟨z,hz,rfl⟩;exact ⟨z.val,mem_image_of_mem _ hz,rfl⟩
      · rintro ⟨_,⟨z,hz,rfl⟩,he⟩
        exact ⟨z,hz,Subtype.ext he⟩
    rw[he]
    exact (image_open (H.af _) hO' hOs).preimage continuous_subtypeVal
  have hPer(i:ZMod p)(n:ℤ)(z:Strip (big i)):pr i (shift n z)=pr i z:=by
    apply Subtype.ext
    exact (H.af _).per (S_mono (hBH i).le z.property) n
  have hFib(i:ZMod p)(z v:Strip (big i))(he:pr i z=pr i v):∃n:ℤ,v=shift n z:=by
    obtain ⟨n,hn⟩:=L.fibers (some (phase i)) z.val (S_mono (hBK i).le z.property)
      v.val (S_mono (hBK i).le v.property) (congrArg Subtype.val he)
    exact ⟨n,Subtype.ext hn⟩
  have hFine(i:ZMod p)(z:Strip (big i)):(pr i z).val∈M.V i↔z.val.im<r i:=by
    rw[hV i]
    constructor
    · rintro (hz|⟨v,hv,he⟩)
      · exact False.elim ((hMap i z).2 (mem_iUnion.2 ⟨phase i,hz⟩))
      · have hvK:v∈S (L.k (some (phase i))):=S_mono ((hA i).2.le) hv
        obtain ⟨n,hn⟩:=L.fibers (some (phase i)) z.val (S_mono (hBK i).le z.property) v hvK he.symm
        have hIm:v.im=z.val.im:=by simpa using congrArg Complex.im hn
        exact hIm ▸ hv.2
    · intro hz;exact Or.inr ⟨z.val,⟨z.property.1,hz⟩,rfl⟩
  have hFront(i:ZMod p)(z:Strip (big i)):(pr i z).val∈frontier (M.V i)↔z.val.im=r i:=by
    constructor
    · intro hz
      rw[hFr i] at hz
      obtain ⟨s,hs,he⟩:=hz
      let v:ℂ:=(s:ℂ)+(r i:ℂ)*Complex.I
      have hv:v∈S (L.k (some (phase i))):=by simp [v, S, hPos, (hlt i).trans (hBK i)]
      obtain ⟨n,hn⟩:=L.fibers _ z.val (S_mono (hBK i).le z.property) v hv he.symm
      have hm:=congrArg Complex.im hn
      simpa[v] using hm.symm
    · intro hz
      have he:z.val=(z.val.re:ℂ)+(r i:ℂ)*Complex.I:=by rw[←hz];exact (Complex.re_add_im _).symm
      change P (some (phase i)) z.val∈frontier (M.V i)
      rw[he]
      exact actual_all_target_contour_values (H.af _) (hPos i) (hRH i) (hFr i) _
  have hFineCl(i:ZMod p)(z:Strip (big i)):(pr i z).val∈closure (M.V i)↔z.val.im≤r i:=by
    rw[closure_eq_self_union_frontier]
    change (pr i z).val∈M.V i∨(pr i z).val∈frontier (M.V i)↔_
    rw[hFine i z,hFront i z]
    exact le_iff_lt_or_eq.symm
  have hContour(i:ZMod p)(x:target R)(hx:x.val∈frontier (M.V i)):
      ∃z:Strip (big i),z.val.im=r i∧pr i z=x:=by
    rw[hFr i] at hx
    obtain ⟨s,hs,he⟩:=hx
    let z:Strip (big i):=⟨(s:ℂ)+(r i:ℂ)*Complex.I,by simp[S,hPos,hlt]⟩
    exact ⟨z,by simp[z],Subtype.ext he⟩
  have hLargeRank(i:ZMod p):Gen τ (large i):=by
    obtain ⟨T,h0,hInto,h1,hPres⟩:=(hClamp i).2
    exact GeneralMultibrot.PrimitiveCoverIslandRank.enlarged_rank (hClamp i).1 T h0 hInto h1 (hRank i)
  let G:UpperCollars D w M:={
    r:=r,big:=big,large:=large,pr:=pr,pos:=hPos,lt:=hlt,largeOpen:=hOpen,disj:=hDis,
    smallSub:=fun i=>(hClamp i).1,closedSub:=hCl,prMaps:=hPrM,prOpen:=hPrOpen,
    period:=hPer,fibers:=hFib,fine:=hFine,fineClosed:=hFineCl,frontier:=hFront,contourSurj:=hContour,
    smallRank:=hRank,largeRank:=hLargeRank,clamp:=fun i=>(hClamp i).2}
  exact ⟨G,fun _=>rfl,fun _=>rfl,fun _=>rfl,fun _ _=>rfl⟩

include C Ex in
theorem actual_upper_collars
    (hA:∀i:ZMod p,0<a (some (phase i))∧a (some (phase i))<L.k (some (phase i)))
    (hV:∀i,M.V i=Q (phase i)∪P (some (phase i)) '' S (a (some (phase i))))
    (hFr:∀i,frontier (M.V i)=(fun s:ℝ=>P (some (phase i)) ((s:ℂ)+(a (some (phase i)):ℂ)*Complex.I)) '' Icc 0 1)
    (hPunc:punctures R⊆⋃j,Q j)(hRank:∀i,Gen τ (small D w M i)):
    Nonempty (UpperCollars D w M):=by
  obtain ⟨G,_⟩:=actual_upper_collars_chosen_core D w M C H L Ex a hA hV hFr hPunc hRank
  exact ⟨G⟩

end GeneralMultibrot.ActualALSewnUpperCollarGeometry
