/-
Private general-degree Multibrot AL6.1. Actual physical path
representatives of the two kinds of intrinsically wide side
class in the complete global finite set. Exact marked sewn
inclusion transports the ACTUAL physical earlier-level path,
not a proxy path having a comparable width. Nontrivial
classes retain their precise far transition, peripheral
classes their actual relative deck turn.
-/
module
public import GeneralMultibrot.CanonicalActualWideTransportMembership
public import GeneralMultibrot.CanonicalActualFarProperPathTransport

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open scoped Real Classical
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.CanonicalActualWideTransportMembership
open GeneralMultibrot.CanonicalActualFarProperPathTransport GeneralMultibrot.CanonicalActualSewnSmallGapTransfer
open GeneralMultibrot.ActualFilledAccessMarkTransport (real_boundary_int_shift)
noncomputable section
namespace GeneralMultibrot.CanonicalActualIntrinsicPathImage
set_option maxHeartbeats 2500000

/-- Exact true source proper path class using the actual marked
far transition, not merely its projected physical endpoint. -/
def actualIntrinsicPathRep {ι:Type*}{P:ι→ℂ→ℂ}{h:ι→ℝ}{b:ℕ}
    (l u:ι→Fin b→ℝ)(c:IntrinsicClass P h b)(γ:C(I,ℂ)):Prop:=
  match c with
  | Sum.inl q => ∃D:SideDatum P h b,Quotient.mk (actualSideSetoid P h b) D=q∧
      ∃β:ProperIdealPath (h D.arc.e) 0 (h D.arc.e) univ univ,
        (β.path 0).re∈Ioo (l D.arc.e D.left+D.lx) (u D.arc.e D.left+D.lx)∧
        (∀t∈Ioo (0:I) 1,P D.arc.e (β.path t)=γ t)∧
        ∃y∈Ioo (l D.arc.f D.right+D.rx) (u D.arc.f D.right+D.rx),
          Tendsto D.arc.T (𝓝[S (h D.arc.e)] (β.path 1)) (𝓝[S (h D.arc.f)] (y:ℂ))
  | Sum.inr D => ∃n:ℤ,∃β:ProperIdealPath (h D.endId) 0 0 univ univ,
      (β.path 0).re∈Ioo (l D.endId D.left+n) (u D.endId D.left+n)∧
      (β.path 1).re∈Ioo (l D.endId D.right+(n+D.turn:ℤ)) (u D.endId D.right+(n+D.turn:ℤ))∧
      ∀t∈Ioo (0:I) 1,P D.endId (β.path t)=γ t

/-- A completed actual proper path's terminal upper coordinate
equals the independently chosen true far mark associated with
its terminal ordinary coordinate. -/
theorem actual_proper_far_coordinate_eq {ι:Type*}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {a:Arc P h}{r:ℝ→ℝ}
    (hr:∀x:ℝ,Tendsto a.T' (𝓝[S (h a.f)] (x:ℂ)) (𝓝[S (h a.e)] ((r x:ℂ)+h a.e*Complex.I)))
    {A B:Set ℝ}(β:ProperIdealPath (h a.e) 0 (h a.e) A B){y:ℝ}
    (hy:Tendsto a.T (𝓝[S (h a.e)] (β.path 1)) (𝓝[S (h a.f)] (y:ℂ))):
    β.path 1=(r y:ℂ)+h a.e*Complex.I:=by
  let p:=actualProperPath β
  have hp:Tendsto p.extend (𝓝[<] (1:ℝ)) (𝓝[S (h a.e)] (β.path 1)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have e:=p.continuous_extend.continuousAt (x:=(1:ℝ)).tendsto.mono_left
        (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
      have e':p.extend 1=β.path 1:=by rw [Path.extend_one]
      rwa [e'] at e
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
      rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
      exact β.interior _ ht
  have hEnd:=((hr y).mono_right nhdsWithin_le_nhds).comp (hy.comp hp)
  have hEnd':Tendsto p.extend (𝓝[<] (1:ℝ)) (𝓝 ((r y:ℂ)+h a.e*Complex.I)):=by
    refine hEnd.congr' ?_
    filter_upwards [hp.eventually self_mem_nhdsWithin] with t ht
    exact a.L.l _ ht
  exact tendsto_nhds_unique (hp.mono_right nhdsWithin_le_nhds) hEnd'

/-- Fully actual nontrivial wide physical source path has the
actual global intrinsic class just identified by width transfer,
with original marked endpoints and exact image path retained.
-/
theorem actual_nontrivial_wide_path_image {ι:Type*}{Y Y':Set ℂ}{N N':ι→Filter ℂ}
    {P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}(H:Sys Y N P h)(K:Sys Y' N' Q k)
    (I₀:Set ι)(E:∀i∈I₀,EndTransport (P i) (Q i) J (h i) (k i))
    (hfib:∀(i:ι)(hi:i∈I₀) z,z∈S (h i)→∀w∈S (h i),P i z=P i w→(E i hi).T z=(E i hi).T w→z=w)
    {b:ℕ}(l u l' u':ι→Fin b→ℝ)
    (hL:∀e (he:e∈I₀) j,(E e he).k (l e j)=l' e j)
    (hU:∀e (he:e∈I₀) j,(E e he).k (u e j)=u' e j)
    (D:SideDatum P h b)(he:D.arc.e∈I₀)(hf:D.arc.f∈I₀)
    {r:ℝ→ℝ}(hr:∀x:ℝ,Tendsto D.arc.T' (𝓝[S (h D.arc.f)] (x:ℂ))
      (𝓝[S (h D.arc.e)] ((r x:ℂ)+h D.arc.e*Complex.I)))
    {W:ℝ}{F G:ℂ→ℂ}(hW:5<W)
    (A:FullMarkedHPRectangle W
      (lowerMark (h D.arc.e) '' Ioo (l D.arc.e D.left+D.lx) (u D.arc.e D.left+D.lx))
      (farMark (h D.arc.e) r '' Ioo (l D.arc.f D.right+D.rx) (u D.arc.f D.right+D.rx)) F G)
    (γ δ:C(I,ℂ))(hδ:∀t∈Ioo (0:I) 1,δ t=J (γ t))
    (β:ProperIdealPath (h D.arc.e) 0 (h D.arc.e) univ univ)
    (hx:(β.path 0).re∈Ioo (l D.arc.e D.left+D.lx) (u D.arc.e D.left+D.lx))
    (hβ:∀t∈Ioo (0:I) 1,P D.arc.e (β.path t)=γ t)
    {y:ℝ}(hy:y∈Ioo (l D.arc.f D.right+D.rx) (u D.arc.f D.right+D.rx))
    (hyLim:Tendsto D.arc.T (𝓝[S (h D.arc.e)] (β.path 1)) (𝓝[S (h D.arc.f)] (y:ℂ))):
    ∃c∈ActualGlobalIntrinsicWide (P:=Q) (h:=k) l' u',actualIntrinsicPathRep l' u' c δ:=by
  obtain ⟨D',hDe,hDf,hDleft,hDright,hDlx,hDrx,hSq,hWide⟩:=
    actual_wide_nontrivial_global_membership H K I₀ E hfib l u l' u' hL hU D he hf hr hW A
  obtain ⟨r',_,_,_,hr',hInv'⟩:=actual_far_boundary_both K D'.arc
  have hr'':∀x:ℝ,Tendsto D'.arc.T' (𝓝[S (k D.arc.f)] (x:ℂ)) (𝓝[S (k D.arc.e)] ((r' x:ℂ)+k D.arc.e*Complex.I)):=by
    simpa [hDe,hDf] using hr'
  have hEnd:=actual_proper_far_coordinate_eq hr β hyLim
  obtain ⟨ξ,hξ0,hξ1,hξ⟩:=actual_transport_proper_far_path H K D.arc D'.arc hDe hDf
    (E _ he) (E _ hf) hSq hr hr'' β hEnd
  have hξx:(ξ.path 0).re∈Ioo (l' D.arc.e D.left+D.lx) (u' D.arc.e D.left+D.lx):=by
    rw [hξ0,ofReal_re]
    have h0: (E D.arc.e he).k (l D.arc.e D.left+D.lx)=l' D.arc.e D.left+D.lx:=by rw [real_boundary_int_shift,hL]
    have h1: (E D.arc.e he).k (u D.arc.e D.left+D.lx)=u' D.arc.e D.left+D.lx:=by rw [real_boundary_int_shift,hU]
    exact ⟨h0 ▸ (E D.arc.e he).km hx.1,h1 ▸ (E D.arc.e he).km hx.2⟩
  have hy':(E D.arc.f hf).k y∈Ioo (l' D.arc.f D.right+D.rx) (u' D.arc.f D.right+D.rx):=by
    have h0:(E D.arc.f hf).k (l D.arc.f D.right+D.rx)=l' D.arc.f D.right+D.rx:=by rw [real_boundary_int_shift,hL]
    have h1:(E D.arc.f hf).k (u D.arc.f D.right+D.rx)=u' D.arc.f D.right+D.rx:=by rw [real_boundary_int_shift,hU]
    exact ⟨h0 ▸ (E D.arc.f hf).km hy.1,h1 ▸ (E D.arc.f hf).km hy.2⟩
  let ξ' : ProperIdealPath (k D'.arc.e) 0 (k D'.arc.e) univ univ :=
    ⟨ξ.path,fun t ht=>by rw [hDe];exact ξ.interior t ht,ξ.start,
      ⟨ξ.finish.1,by rw [hDe];exact ξ.finish.2⟩⟩
  refine ⟨Sum.inl (Quotient.mk _ D'),hWide,D',rfl,ξ',?_,?_,(E D.arc.f hf).k y,?_,?_⟩
  · simpa [ξ',hDe,hDleft,hDlx] using hξx
  · intro t ht
    have h:=hξ t ht
    rw [hβ t ht,←hδ t ht] at h
    simpa [ξ',hDe] using h
  · simpa [hDf,hDright,hDrx] using hy'
  · have hEnd':ξ'.path 1=(r' ((E D.arc.f hf).k y):ℂ)+k D'.arc.e*Complex.I:=by simpa [ξ',hDe] using hξ1
    rw [hEnd']
    exact hInv' ((E D.arc.f hf).k y)

/-- Exact actual same-end peripheral non-hop path image,
with unnormalized common starting deck and normalized relative
turn retained. Its global intrinsic class is the same D.
-/
theorem actual_peripheral_wide_path_image {ι:Type*}{P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}
    {b:ℕ}(D:PeripheralDatum ι b)(hh:0<h D.endId)(hk:0<k D.endId)
    (T:EndTransport (P D.endId) (Q D.endId) J (h D.endId) (k D.endId))
    (l u l' u':ι→Fin b→ℝ)
    (hL:∀j,T.k (l D.endId j)=l' D.endId j)
    (hU:∀j,T.k (u D.endId j)=u' D.endId j)
    (hsep:u D.endId D.left<l D.endId D.right+D.turn∨u D.endId D.right+D.turn<l D.endId D.left)
    {W:ℝ}{F G:ℂ→ℂ}(hW:5<W)
    (A:FullMarkedHPRectangle W (lowerMark (h D.endId) '' Ioo (l D.endId D.left) (u D.endId D.left))
      (lowerMark (h D.endId) '' Ioo (l D.endId D.right+D.turn) (u D.endId D.right+D.turn)) F G)
    (γ δ:C(I,ℂ))(hδ:∀t∈Ioo (0:I) 1,δ t=J (γ t))
    (z:ℤ)(β:ProperIdealPath (h D.endId) 0 0 univ univ)
    (hx:(β.path 0).re∈Ioo (l D.endId D.left+z) (u D.endId D.left+z))
    (hy:(β.path 1).re∈Ioo (l D.endId D.right+(z+D.turn:ℤ)) (u D.endId D.right+(z+D.turn:ℤ)))
    (hβ:∀t∈Ioo (0:I) 1,P D.endId (β.path t)=γ t):
    Sum.inr D∈ActualGlobalIntrinsicWide (P:=Q) (h:=k) l' u'∧
      actualIntrinsicPathRep (P:=Q) (h:=k) l' u' (Sum.inr D) δ:=by
  have hW:=actual_wide_peripheral_global_membership D hh hk T l u l' u' hL hU hsep hW A
  obtain ⟨ξ,hξ0,hξ1,hξ⟩:=actual_transport_proper_same_end T β
  have hL'(j:Fin b)(n:ℤ):T.k (l D.endId j+n)=l' D.endId j+n:=by rw [real_boundary_int_shift,hL]
  have hU'(j:Fin b)(n:ℤ):T.k (u D.endId j+n)=u' D.endId j+n:=by rw [real_boundary_int_shift,hU]
  refine ⟨hW,z,ξ,?_,?_,?_⟩
  · rw [hξ0,ofReal_re]
    exact ⟨hL' _ _ ▸ T.km hx.1,hU' _ _ ▸ T.km hx.2⟩
  · rw [hξ1,ofReal_re]
    exact ⟨hL' _ _ ▸ T.km hy.1,hU' _ _ ▸ T.km hy.2⟩
  · intro t ht
    rw [hξ t ht,hβ t ht,←hδ t ht]

/-- Same actual lifted side or two adjacent actual lifted
sides at one ordinary cusp, exactly as interval equalities.
The physical curve must have the actual lower-lower proper
representative at that same end. -/
def actualTrivialOrHopRep {ι:Type*}{P:ι→ℂ→ℂ}{h:ι→ℝ}{b:ℕ}
    (l u:ι→Fin b→ℝ)(γ:C(I,ℂ)):Prop:=
  ∃e:ι,∃a b':Fin b,∃n m:ℤ,∃β:ProperIdealPath (h e) 0 0 univ univ,
    (β.path 0).re∈Ioo (l e a+n) (u e a+n)∧
    (β.path 1).re∈Ioo (l e b'+m) (u e b'+m)∧
    (∀t∈Ioo (0:I) 1,P e (β.path t)=γ t)∧
    ((l e a+n=l e b'+m∧u e a+n=u e b'+m)∨
      u e a+n=l e b'+m∨u e b'+m=l e a+n)

/-- Under actual degree-one mark transport a true side-trivial
gap stays side-trivial, and a true hop stays adjacent or
trivial. With complete common physical marks the adjacency
is preserved exactly, retaining the actual image curve.
-/
theorem actual_trivial_or_hop_path_image {ι:Type*}{P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}{b:ℕ}
    (I₀:Set ι)(E:∀i∈I₀,EndTransport (P i) (Q i) J (h i) (k i))
    (l u l' u':ι→Fin b→ℝ)
    (hL:∀e (he:e∈I₀) j,(E e he).k (l e j)=l' e j)
    (hU:∀e (he:e∈I₀) j,(E e he).k (u e j)=u' e j)
    (γ δ:C(I,ℂ))(hδ:∀t∈Ioo (0:I) 1,δ t=J (γ t))
    (e:ι)(he:e∈I₀)(a b':Fin b)(n m:ℤ)
    (β:ProperIdealPath (h e) 0 0 univ univ)
    (hx:(β.path 0).re∈Ioo (l e a+n) (u e a+n))
    (hy:(β.path 1).re∈Ioo (l e b'+m) (u e b'+m))
    (hβ:∀t∈Ioo (0:I) 1,P e (β.path t)=γ t)
    (hHop:(l e a+n=l e b'+m∧u e a+n=u e b'+m)∨
      u e a+n=l e b'+m∨u e b'+m=l e a+n):
    actualTrivialOrHopRep (P:=Q) (h:=k) l' u' δ:=by
  let T:=E e he
  have hL'(j:Fin b)(n:ℤ):T.k (l e j+n)=l' e j+n:=by rw [real_boundary_int_shift,hL]
  have hU'(j:Fin b)(n:ℤ):T.k (u e j+n)=u' e j+n:=by rw [real_boundary_int_shift,hU]
  obtain ⟨ξ,hξ0,hξ1,hξ⟩:=actual_transport_proper_same_end T β
  refine ⟨e,a,b',n,m,ξ,?_,?_,?_,?_⟩
  · rw [hξ0,ofReal_re]
    exact ⟨hL' _ _ ▸ T.km hx.1,hU' _ _ ▸ T.km hx.2⟩
  · rw [hξ1,ofReal_re]
    exact ⟨hL' _ _ ▸ T.km hy.1,hU' _ _ ▸ T.km hy.2⟩
  · intro t ht
    rw [hξ t ht,hβ t ht,←hδ t ht]
  · rcases hHop with ⟨h1,h2⟩|h1|h1
    · exact Or.inl ⟨(hL' a n).symm.trans ((congrArg T.k h1).trans (hL' b' m)),
        (hU' a n).symm.trans ((congrArg T.k h2).trans (hU' b' m))⟩
    · exact Or.inr (Or.inl ((hU' a n).symm.trans ((congrArg T.k h1).trans (hL' b' m))))
    · exact Or.inr (Or.inr ((hU' b' m).symm.trans ((congrArg T.k h1).trans (hL' a n))))

end GeneralMultibrot.CanonicalActualIntrinsicPathImage
