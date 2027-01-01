/-
Private general-degree Multibrot AL5.2. The finite count must be
of INTRINSICALLY wide marked side classes (not only physical
image families of large width). This exact general-degree
normalization keeps the actual two deck translations of each
flower transition, and counts every genuine side rectangle
with width>4. The whole flower class is in the genuine complete
canonical list. No inference from projected width to intrinsic
width in the wrong direction is used.
-/
module
public import GeneralMultibrot.CanonicalActualMarkedFlowerList
public import GeneralMultibrot.CanonicalPhysicalWideClassCount
public import GeneralMultibrot.CanonicalActualFullListBound

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalIdeal
noncomputable section
namespace GeneralMultibrot.CanonicalActualIntrinsicWideClassCount
set_option maxHeartbeats 2000000

/-- A genuine marked side rectangle wider than four belongs to
a canonical nontrivial whole flower class wider than two. -/
theorem actual_intrinsic_side_wide_flower {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){a:Arc P h}{l u c d W:ℝ}{F:ℂ→ℂ}
    (D:ActualSideRectangle a l u c d W F)(hW:4<W):2<a.wid:=by
  obtain ⟨M⟩:=exists_marked_flower H a
  have ho:=actual_side_overlap M D
  have hU: min (M.lower u) (M.upper c)≤M.R.W:=(min_le_left _ _).trans (M.lowerMaps (mem_univ u)).2.le
  have hL:0≤max (M.lower l) (M.upper d):=(M.lowerMaps (mem_univ l)).1.le.trans (le_max_left _ _)
  have hMax:max 0 (min (M.lower u) (M.upper c)-max (M.lower l) (M.upper d))≤M.R.W:=
    max_le M.R.q.pos.le (by linarith)
  have hW':W≤M.R.W+2:=ho.trans (by linarith)
  rw [M.R.wid]
  linarith

/-- Actual marked side rectangle transported through the true
oriented flower equivalence, retaining both exact integer deck
offsets; rectangle width is unchanged. -/
theorem actual_translate_intrinsic_side_rectangle {ι:Type*}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {a b:Arc P h}(he:a.e=b.e)(hf:a.f=b.f){n k:ℤ}
    (hT:∀z∈S (h a.e),b.T (z+n)=a.T z+k)
    {l u c d W:ℝ}{F:ℂ→ℂ}(D:ActualSideRectangle a l u c d W F):
    ActualSideRectangle b (l+n) (u+n) (c+k) (d+k) W (fun z=>F z+n):=by
  refine ⟨D.pos,by linarith [D.left_ne],by linarith [D.right_ne],D.diff.add_const _,?_,?_,?_,?_⟩
  · intro z hz w hw hEq
    exact D.inj hz hw (add_right_cancel hEq)
  · intro z hz
    rw [←he]
    exact CanonicalIdeal.add_mem (D.maps hz) n
  · intro s hs
    obtain ⟨x,hx,hxL⟩:=D.bot s hs
    refine ⟨x+n,⟨by linarith [hx.1],by linarith [hx.2]⟩,?_⟩
    simpa only [ofReal_add,ofReal_intCast] using hxL.add_const (n:ℂ)
  · intro s hs
    obtain ⟨x,hx,hxL⟩:=D.top s hs
    refine ⟨x+k,⟨by linarith [hx.1],by linarith [hx.2]⟩,?_⟩
    have ht:=hxL.add_const (k:ℂ)
    have hh:Tendsto (fun y:ℝ=>a.T (F (s+y*I))+(k:ℂ)) (𝓝[<] (1:ℝ)) (𝓝 ((x+k:ℝ):ℂ)):=by
      simpa only [ofReal_add,ofReal_intCast] using ht
    refine hh.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with y hy
    exact (hT _ (D.maps (CanonicalQuadCore.bx_pt hs hy))).symm

/-- Every finite pairwise inequivalent actual intrinsic-wide oriented
side class list, in the actual complete canonical flower list, is
bounded by 9*m*b². All deck-normalization is genuine. -/
theorem actual_intrinsic_wide_classes_bound {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){m b n:ℕ}(A:Fin m→Arc P h)(M:∀i,MarkedFlower H (A i))
    (complete:∀a:Arc P h,2<a.wid→∃i,a.Eqv (A i))
    (l u:ι→Fin b→ℝ)(hlen:∀e j,u e j-l e j≤1)
    (D:Fin n→SideDatum P h b)(hD:∀i j,i≠j→¬(D i).Equiv (D j))
    (rect:∀j,∃W F,4<W∧ActualSideRectangle (D j).arc
      (l (D j).arc.e (D j).left+(D j).lx) (u (D j).arc.e (D j).left+(D j).lx)
      (l (D j).arc.f (D j).right+(D j).rx) (u (D j).arc.f (D j).right+(D j).rx) W F):
    n≤9*m*b^2:=by
  classical
  have e(j:Fin n):∃i,(D j).arc.Eqv (A i):=by
    obtain ⟨W,F,hW,Dr⟩:=rect j
    exact complete _ (actual_intrinsic_side_wide_flower H Dr hW)
  have e':∀j,∃i,(D j).arc.e=(A i).e∧(D j).arc.f=(A i).f∧∃n m:ℤ,
      ∀z∈S (h (D j).arc.e),(A i).T (z+n)=(D j).arc.T z+m:=e
  choose i he hf n' m' heq using e'
  let C:Fin n→Fin m×((Fin b×ℤ)×(Fin b×ℤ)):=fun j=>
    ⟨i j,⟨(D j).left,(D j).lx+n' j⟩,⟨(D j).right,(D j).rx+m' j⟩⟩
  have hC:Injective C:=by
    intro j k hEqF
    by_contra hjk
    have ei : i j=i k := congrArg (fun z : Fin m×((Fin b×ℤ)×(Fin b×ℤ))=>z.1) hEqF
    have eL : (D j).left=(D k).left := congrArg (fun z : Fin m×((Fin b×ℤ)×(Fin b×ℤ))=>z.2.1.1) hEqF
    have eR : (D j).right=(D k).right := congrArg (fun z : Fin m×((Fin b×ℤ)×(Fin b×ℤ))=>z.2.2.1) hEqF
    have eLX : (D j).lx+n' j=(D k).lx+n' k := congrArg (fun z : Fin m×((Fin b×ℤ)×(Fin b×ℤ))=>z.2.1.2) hEqF
    have eRX : (D j).rx+m' j=(D k).rx+m' k := congrArg (fun z : Fin m×((Fin b×ℤ)×(Fin b×ℤ))=>z.2.2.2) hEqF
    have ee : (D j).arc.e=(D k).arc.e := (he j).trans (by rw [ei,← he k])
    have ef : (D j).arc.f=(D k).arc.f := (hf j).trans (by rw [ei,← hf k])
    apply hD j k hjk
    refine ⟨ee,ef,eL,eR,n' j-n' k,m' j-m' k,by omega,by omega,fun z hz=>?_⟩
    have hz' : z+(n' j-n' k:ℤ)∈S (h (D k).arc.e) := ee ▸ CanonicalIdeal.add_mem hz _
    have ek := heq k _ hz'
    have ej := heq j _ hz
    rw [← ei,show z+(n' j-n' k:ℤ)+n' k=z+n' j by push_cast; ring,ej] at ek
    push_cast at ek ⊢
    linear_combination -ek
  refine actual_wide_flower_list_bound H A M (fun i=>l (A i).e) (fun i=>u (A i).e)
    (fun i=>l (A i).f) (fun i=>u (A i).f) (fun i=>hlen _) (fun i=>hlen _) C hC ?_
  intro j
  obtain ⟨W,F,hW,Dr⟩:=rect j
  refine ⟨W,fun z=>F z+n' j,hW,?_⟩
  have e:=actual_translate_intrinsic_side_rectangle (he j) (hf j) (heq j) Dr
  simpa [C,Int.cast_add,add_assoc,he j,hf j] using e

end GeneralMultibrot.CanonicalActualIntrinsicWideClassCount
