/-
Private general-degree Multibrot AL5.1.3/6.1. Every genuine
intrinsically W>5 horizontal marked side rectangle from an
arbitrary earlier actual filled level belongs to the ONE
complete global intrinsic class set after the actual inclusion.
Both true deck offsets and physical marked labels are retained.
No comparison of projected physical width is used.
-/
module
public import GeneralMultibrot.CanonicalActualIntrinsicPruningSet
public import GeneralMultibrot.CanonicalActualKnownSideSquare
public import GeneralMultibrot.CanonicalActualKnownPeripheralWidth

@[expose] public section
open Set Filter Topology Complex Function
open scoped Real Classical
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualKnownSideSquare
open GeneralMultibrot.CanonicalActualKnownPeripheralWidth
open GeneralMultibrot.ActualFilledAccessMarkTransport (real_boundary_int_shift)
noncomputable section
namespace GeneralMultibrot.CanonicalActualWideTransportMembership
set_option maxHeartbeats 2200000

/-- Actual earlier-level nontrivial side rectangle, with exact
two physical marked boundary labels, yields a global >5 class
on those SAME labels and offsets. -/
theorem actual_wide_nontrivial_global_membership {ι:Type*}{Y Y':Set ℂ}{N N':ι→Filter ℂ}
    {P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}(H:Sys Y N P h)(K:Sys Y' N' Q k)
    (I₀:Set ι)(E:∀i∈I₀,EndTransport (P i) (Q i) J (h i) (k i))
    (hfib:∀(i:ι)(hi:i∈I₀) z,z∈S (h i)→∀w∈S (h i),P i z=P i w→(E i hi).T z=(E i hi).T w→z=w)
    {b:ℕ}(l u l' u':ι→Fin b→ℝ)
    (hL:∀e (he:e∈I₀) j,(E e he).k (l e j)=l' e j)
    (hU:∀e (he:e∈I₀) j,(E e he).k (u e j)=u' e j)
    (D:SideDatum P h b)(he:D.arc.e∈I₀)(hf:D.arc.f∈I₀)
    {r:ℝ→ℝ}(hr:∀x:ℝ,Tendsto D.arc.T' (𝓝[S (h D.arc.f)] (x:ℂ))
      (𝓝[S (h D.arc.e)] ((r x:ℂ)+h D.arc.e*I)))
    {W:ℝ}{F G:ℂ→ℂ}(hW:5<W)
    (A:FullMarkedHPRectangle W
      (lowerMark (h D.arc.e) '' Ioo (l D.arc.e D.left+D.lx) (u D.arc.e D.left+D.lx))
      (farMark (h D.arc.e) r '' Ioo (l D.arc.f D.right+D.rx) (u D.arc.f D.right+D.rx)) F G):
    ∃D':SideDatum Q k b,D'.arc.e=D.arc.e∧D'.arc.f=D.arc.f∧
      D'.left=D.left∧D'.right=D.right∧D'.lx=D.lx∧D'.rx=D.rx∧
      (∀z∈S (h D.arc.e),D'.arc.T ((E D.arc.e he).T z)=(E D.arc.f hf).T (D.arc.T z))∧
      Sum.inl (Quotient.mk (actualSideSetoid Q k b) D')∈ActualGlobalIntrinsicWide (P:=Q) (h:=k) l' u':=by
  have hmid:W/2∈Ioo 0 W:=⟨by linarith,by linarith⟩
  obtain ⟨_,⟨x,hx,_⟩,_⟩:=A.rect.start _ hmid
  obtain ⟨_,⟨y,hy,_⟩,_⟩:=A.rect.fin _ hmid
  obtain ⟨a,hae,haf,hSq,r',hr',V,F',G',B,hWV⟩:=
    actual_inner_flower_known_source_side_with_square H K I₀ E hfib D.arc he hf
      (hx.1.trans hx.2) (hy.1.trans hy.2) hr A
  let D':SideDatum Q k b:=⟨a,D.left,D.right,D.lx,D.rx⟩
  have hL₀:(E D.arc.e he).k (l D.arc.e D.left+D.lx)=l' D.arc.e D.left+D.lx:=by
    rw [real_boundary_int_shift,hL]
  have hU₀:(E D.arc.e he).k (u D.arc.e D.left+D.lx)=u' D.arc.e D.left+D.lx:=by
    rw [real_boundary_int_shift,hU]
  have hL₁:(E D.arc.f hf).k (l D.arc.f D.right+D.rx)=l' D.arc.f D.right+D.rx:=by
    rw [real_boundary_int_shift,hL]
  have hU₁:(E D.arc.f hf).k (u D.arc.f D.right+D.rx)=u' D.arc.f D.right+D.rx:=by
    rw [real_boundary_int_shift,hU]
  rw [hL₀,hU₀,hL₁,hU₁] at B
  refine ⟨D',hae,haf,rfl,rfl,rfl,rfl,hSq,Or.inl ⟨Quotient.mk _ D',?_,rfl⟩⟩
  exact ⟨D',rfl,r',V,F',G',hW.trans_le hWV,by simpa [D',hae,haf] using hr',
    by simpa [D',hae,haf] using B⟩

/-- The genuine earlier-level same-flower wide non-hop
peripheral class also lies on the very same explicitly marked
global degree-one deck class. -/
theorem actual_wide_peripheral_global_membership {ι:Type*}{P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}
    {b:ℕ}(D:PeripheralDatum ι b)(hh:0<h D.endId)(hk:0<k D.endId)
    (T:EndTransport (P D.endId) (Q D.endId) J (h D.endId) (k D.endId))
    (l u l' u':ι→Fin b→ℝ)
    (hL:∀j,T.k (l D.endId j)=l' D.endId j)
    (hU:∀j,T.k (u D.endId j)=u' D.endId j)
    (hsep:u D.endId D.left<l D.endId D.right+D.turn∨u D.endId D.right+D.turn<l D.endId D.left)
    {W:ℝ}{F G:ℂ→ℂ}(hW:5<W)
    (A:FullMarkedHPRectangle W (lowerMark (h D.endId) '' Ioo (l D.endId D.left) (u D.endId D.left))
      (lowerMark (h D.endId) '' Ioo (l D.endId D.right+D.turn) (u D.endId D.right+D.turn)) F G):
    Sum.inr D∈ActualGlobalIntrinsicWide (P:=Q) (h:=k) l' u':=by
  have hmid:W/2∈Ioo 0 W:=⟨by linarith,by linarith⟩
  obtain ⟨_,⟨x,hx,_⟩,_⟩:=A.rect.start _ hmid
  obtain ⟨_,⟨y,hy,_⟩,_⟩:=A.rect.fin _ hmid
  obtain ⟨V,F',G',B,hWV⟩:=actual_known_source_peripheral_width hh hk T
    (hx.1.trans hx.2) (by linarith [hy.1,hy.2]) hsep A
  refine Or.inr ⟨D,?_,rfl⟩
  exact ⟨V,F',G',hW.trans_le hWV,by simpa [hL,hU] using B⟩

end GeneralMultibrot.CanonicalActualWideTransportMembership
