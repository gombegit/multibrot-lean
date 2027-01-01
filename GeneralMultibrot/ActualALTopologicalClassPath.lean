/- The actual topological class dictionary carries one literal
completed physical path, including true lower-lower paths with
the exact relative turn and lower-upper paths with true analytic
far transition on the model. No width is transferred through QC. -/
module
public import GeneralMultibrot.ActualALTopologicalClassDictionary
public import GeneralMultibrot.ActualALTopologicalProperPath
@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualALTopologicalEndTransport GeneralMultibrot.ActualALTopologicalClassDictionary
open GeneralMultibrot.ActualALTopologicalProperPath
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet
noncomputable section
namespace GeneralMultibrot.ActualALTopologicalClassPath
set_option maxHeartbeats 2600000

theorem actual_topological_path_class_image {ι:Type*}{Y Y':Set ℂ}{N N':ι→Filter ℂ}
    {P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}(H:Sys Y N P h)(K:Sys Y' N' Q k)
    (E:∀i,TopologicalEndTransport (P i) (Q i) J (h i) (k i))
    (hfib:∀i z,z∈S (h i)→∀w∈S (h i),P i z=P i w→(E i).T z=(E i).T w→z=w)
    {b:ℕ}(l u l' u':ι→Fin b→ℝ)(hL:∀e j,(E e).b (l e j)=l' e j)
    (hU:∀e j,(E e).b (u e j)=u' e j)
    (γ δ:C(I,ℂ))(hδ:∀t∈Ioo (0:I) 1,δ t=J (γ t))
    (c:IntrinsicClass P h b)(hc:actualIntrinsicPathRep l u c γ):
    actualIntrinsicPathRep l' u' (actualIntrinsicImage H K E hfib c) δ:=by
  have hL'(i:ι)(j:Fin b)(n:ℤ):(E i).b (l i j+n)=l' i j+n:=by rw[topological_end_real_int_period,hL]
  have hU'(i:ι)(j:Fin b)(n:ℤ):(E i).b (u i j+n)=u' i j+n:=by rw[topological_end_real_int_period,hU]
  cases c with
  | inl q=>
    obtain ⟨D,hD,β,hx,hβ,y,hy,hyLim⟩:=hc
    subst q
    let F:=actualSideImage H K E hfib D
    let A:=actualArcImage H K E hfib D.arc
    have he:F.arc.e=D.arc.e:=rfl
    have hf:F.arc.f=D.arc.f:=rfl
    obtain ⟨r,_,_,_,hr,_⟩:=actual_far_boundary_both H D.arc
    obtain ⟨r',_,_,_,hr',hInv'⟩:=actual_far_boundary_both K F.arc
    have hEnd:=actual_proper_far_coordinate_eq hr β hyLim
    obtain ⟨ξ,hξ0,hξ1,hξ⟩:=actual_topological_proper_far_path H K D.arc F.arc he hf
      (E D.arc.e) (E D.arc.f) A.sq hr hr' β hEnd
    change actualIntrinsicPathRep l' u' (Sum.inl (Quotient.mk (actualSideSetoid Q k b) F)) δ
    refine ⟨F,rfl,ξ,?_,?_,(E D.arc.f).b y,?_,?_⟩
    · rw[hξ0,ofReal_re]
      exact ⟨hL' _ _ _ ▸ (E _).bm hx.1,hU' _ _ _ ▸ (E _).bm hx.2⟩
    · intro t ht
      change Q D.arc.e (ξ.path t)=δ t
      exact ((hξ t ht).trans (congrArg J (hβ t ht))).trans (hδ t ht).symm
    · exact ⟨hL' _ _ _ ▸ (E _).bm hy.1,hU' _ _ _ ▸ (E _).bm hy.2⟩
    · rw[hξ1];exact hInv' ((E D.arc.f).b y)
  | inr D=>
    obtain ⟨n,β,hx,hy,hβ⟩:=hc
    obtain ⟨ξ,hξ0,hξ1,hξ⟩:=actual_topological_proper_same_end (E D.endId) β
    change actualIntrinsicPathRep l' u' (Sum.inr D) δ
    refine ⟨n,ξ,?_,?_,?_⟩
    · rw[hξ0,ofReal_re];exact ⟨hL' _ _ _ ▸ (E _).bm hx.1,hU' _ _ _ ▸ (E _).bm hx.2⟩
    · rw[hξ1,ofReal_re];exact ⟨hL' _ _ _ ▸ (E _).bm hy.1,hU' _ _ _ ▸ (E _).bm hy.2⟩
    · intro t ht;rw[hξ t ht,hβ t ht,←hδ t ht]

theorem actual_topological_trivial_or_hop_image {ι:Type*}{P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}
    (E:∀i,TopologicalEndTransport (P i) (Q i) J (h i) (k i))
    {b:ℕ}(l u l' u':ι→Fin b→ℝ)(hL:∀e j,(E e).b (l e j)=l' e j)
    (hU:∀e j,(E e).b (u e j)=u' e j)
    (γ δ:C(I,ℂ))(hδ:∀t∈Ioo (0:I) 1,δ t=J (γ t))
    (hRep:actualTrivialOrHopRep (P:=P) (h:=h) l u γ):
    actualTrivialOrHopRep (P:=Q) (h:=k) l' u' δ:=by
  obtain ⟨e,a,b',n,m,β,hx,hy,hβ,hHop⟩:=hRep
  let T:=E e
  have hL'(j:Fin b)(n:ℤ):T.b (l e j+n)=l' e j+n:=by rw[topological_end_real_int_period];exact congrArg (·+(n:ℝ)) (hL e j)
  have hU'(j:Fin b)(n:ℤ):T.b (u e j+n)=u' e j+n:=by rw[topological_end_real_int_period];exact congrArg (·+(n:ℝ)) (hU e j)
  obtain ⟨ξ,hξ0,hξ1,hξ⟩:=actual_topological_proper_same_end T β
  refine ⟨e,a,b',n,m,ξ,?_,?_,?_,?_⟩
  · rw[hξ0,ofReal_re];exact ⟨hL' _ _ ▸ T.bm hx.1,hU' _ _ ▸ T.bm hx.2⟩
  · rw[hξ1,ofReal_re];exact ⟨hL' _ _ ▸ T.bm hy.1,hU' _ _ ▸ T.bm hy.2⟩
  · intro t ht;rw[hξ t ht,hβ t ht,←hδ t ht]
  · rcases hHop with ⟨h1,h2⟩|h1|h1
    · exact Or.inl ⟨(hL' a n).symm.trans ((congrArg T.b h1).trans (hL' b' m)),
        (hU' a n).symm.trans ((congrArg T.b h2).trans (hU' b' m))⟩
    · exact Or.inr (Or.inl ((hU' a n).symm.trans ((congrArg T.b h1).trans (hL' b' m))))
    · exact Or.inr (Or.inr ((hU' b' m).symm.trans ((congrArg T.b h1).trans (hL' a n))))

end GeneralMultibrot.ActualALTopologicalClassPath
