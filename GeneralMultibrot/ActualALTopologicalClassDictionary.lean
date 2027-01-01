/- The genuine topological hybrid change of coordinates carries all
oriented flower classes and both marked side offsets. The complete
physical topological transfer is independent of analytic width. -/
module
public import GeneralMultibrot.ActualALTopologicalArcMap
public import GeneralMultibrot.CanonicalActualIntrinsicPathImage
@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualALTopologicalArcMap GeneralMultibrot.ActualALTopologicalEndTransport
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList GeneralMultibrot.CanonicalActualIntrinsicPruningSet
noncomputable section
namespace GeneralMultibrot.ActualALTopologicalClassDictionary
set_option maxHeartbeats 2500000

theorem topological_end_real_int_period {P Q J:ℂ→ℂ}{h k:ℝ}
    (E:TopologicalEndTransport P Q J h k)(x:ℝ)(n:ℤ):E.b (x+n)=E.b x+n:=by
  have hNat(w:ℝ)(m:ℕ):E.b (w+m)=E.b w+m:=by
    induction m with
    | zero=>simp
    | succ m ih=>
      rw[show w+((m+1:ℕ):ℝ)=w+m+1 by push_cast;ring,E.bp,ih]
      push_cast;ring
  cases n with
  | ofNat n=>exact_mod_cast hNat x n
  | negSucc n=>
    have he:=hNat (x+(Int.negSucc n:ℝ)) (n+1)
    rw[show x+(Int.negSucc n:ℝ)+((n+1:ℕ):ℝ)=x by push_cast;ring] at he
    push_cast at he ⊢
    linear_combination -he

theorem topological_end_interval_eq {P Q J:ℂ→ℂ}{h k:ℝ}
    (E:TopologicalEndTransport P Q J h k)(l u:ℝ)(n:ℤ):
    E.b '' Ioo (l+n) (u+n)=Ioo (E.b l+n) (E.b u+n):=by
  rw[←topological_end_real_int_period E,←topological_end_real_int_period E]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨E.bm hx.1,E.bm hx.2⟩
  · intro hy
    obtain ⟨x,rfl⟩:=E.bs y
    exact ⟨x,⟨E.bm.lt_iff_lt.mp hy.1,E.bm.lt_iff_lt.mp hy.2⟩,rfl⟩

variable {ι:Type*}{Y Y':Set ℂ}{N N':ι→Filter ℂ}
    {P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}
    (H:Sys Y N P h)(K:Sys Y' N' Q k)
    (E:∀i,TopologicalEndTransport (P i) (Q i) J (h i) (k i))
    (hfib:∀i z,z∈S (h i)→∀w∈S (h i),P i z=P i w→(E i).T z=(E i).T w→z=w)

structure ArcImage (E:∀i,TopologicalEndTransport (P i) (Q i) J (h i) (k i))(a:Arc P h) where
  T:ℂ→ℂ
  R:ℂ→ℂ
  L:Lift (Q a.e) (Q a.f) (k a.e) (k a.f) T R
  nt:Nt (k a.e) (k a.f) T
  sq:∀z∈S (h a.e),T ((E a.e).T z)=(E a.f).T (a.T z)

def ArcImage.arc {E:∀i,TopologicalEndTransport (P i) (Q i) J (h i) (k i)}{a:Arc P h}
    (A:ArcImage E a):Arc Q k:=⟨a.e,a.f,A.T,A.R,A.L,A.nt⟩

include H K hfib

theorem actual_arc_image_exists (a:Arc P h):Nonempty (ArcImage E a):=by
  obtain ⟨b,he,hf,hs⟩:=actual_topological_arc_image H K E hfib a
  exact ⟨⟨b.T,b.T',by simpa[he,hf] using b.L,by simpa[he,hf] using b.N,hs⟩⟩

def actualArcImage (a:Arc P h):ArcImage E a:=Classical.choice (actual_arc_image_exists H K E hfib a)

def actualSideImage {b:ℕ}(D:SideDatum P h b):SideDatum Q k b:=
  ⟨(actualArcImage H K E hfib D.arc).arc,D.left,D.right,D.lx,D.rx⟩

/-- Exact two-deck relation is preserved and reflected, independently
of any width comparison. Only the physical source-fiber reflection of
the true lifted map is used in the reverse direction. -/
theorem actual_two_deck_equiv {a b:Arc P h}(A:ArcImage E a)(B:ArcImage E b)
    (he:a.e=b.e)(hf:a.f=b.f)(n m:ℤ):
    (∀z∈S (h a.e),b.T (z+n)=a.T z+m)↔
    (∀z∈S (k a.e),B.T (z+n)=A.T z+m):=by
  rcases a with ⟨i,j,T,T',L,N₀⟩
  rcases b with ⟨i',j',U,U',L',N'₀⟩
  change i=i' at he;change j=j' at hf
  subst i';subst j'
  change (∀z∈S (h i),U (z+n)=T z+m)↔(∀z∈S (k i),B.T (z+n)=A.T z+m)
  have hSqA(z:ℂ)(hz:z∈S (h i)):A.T ((E i).T z)=(E j).T (T z):=A.sq z hz
  have hSqB(z:ℂ)(hz:z∈S (h i)):B.T ((E i).T z)=(E j).T (U z):=B.sq z hz
  constructor
  · intro hs
    let z₀:ℂ:=(h i/2:ℝ)*I
    have hz:z₀∈S (h i):=by simp[z₀,S,H.pos]
    have hAnchor:B.T ((E i).T z₀+n)=A.T ((E i).T z₀)+m:=by
      rw[←topological_end_int_period (E i) hz,hSqB _ (CanonicalIdeal.add_mem hz n),hs _ hz,
        topological_end_int_period (E j) (L.m hz),hSqA _ hz]
    exact (K.af j).uniq (GeneralMultibrot.CanonicalStripAutomorphism.convex_S _).isPreconnected
      (B.L.d.continuousOn.comp (continuous_id.add continuous_const).continuousOn (fun z hz=>CanonicalIdeal.add_mem hz n))
      (A.L.d.continuousOn.add continuousOn_const)
      (fun z hz=>B.L.m (CanonicalIdeal.add_mem hz n)) (fun z hz=>by
        rw[(K.af j).per (A.L.m hz) m,B.L.c _ (CanonicalIdeal.add_mem hz n),
          (K.af i).per hz n,A.L.c _ hz]) ((E i).maps hz) hAnchor
  · intro hs z hz
    have hh: (E j).T (U (z+n))=(E j).T (T z+m):=by
      rw[←hSqB _ (CanonicalIdeal.add_mem hz n),topological_end_int_period (E i) hz,
        hs _ ((E i).maps hz),hSqA _ hz,topological_end_int_period (E j) (L.m hz)]
    have hp:P j (U (z+n))=P j (T z+m):=by
      rw[L'.c _ (CanonicalIdeal.add_mem hz n),(H.af i).per hz n,(H.af j).per (L.m hz) m,L.c _ hz]
    exact hfib j _ (L'.m (CanonicalIdeal.add_mem hz n)) _ (CanonicalIdeal.add_mem (L.m hz) m) hp hh

theorem actual_side_equiv_iff {b:ℕ}(D F:SideDatum P h b):
    (actualSideImage H K E hfib D).Equiv (actualSideImage H K E hfib F)↔D.Equiv F:=by
  change (D.arc.e=F.arc.e∧D.arc.f=F.arc.f∧D.left=F.left∧D.right=F.right∧
    ∃n m:ℤ,D.lx+n=F.lx∧D.rx+m=F.rx∧∀z∈S (k D.arc.e),
      (actualArcImage H K E hfib F.arc).T (z+n)=(actualArcImage H K E hfib D.arc).T z+m)↔_
  constructor
  · rintro ⟨he,hf,hL,hR,n,m,hn,hm,hs⟩
    exact ⟨he,hf,hL,hR,n,m,hn,hm,(actual_two_deck_equiv H K E hfib _ _ he hf n m).mpr hs⟩
  · rintro ⟨he,hf,hL,hR,n,m,hn,hm,hs⟩
    exact ⟨he,hf,hL,hR,n,m,hn,hm,(actual_two_deck_equiv H K E hfib _ _ he hf n m).mp hs⟩

def actualIntrinsicImage {b:ℕ}:IntrinsicClass P h b→IntrinsicClass Q k b:=
  Sum.map (Quotient.map (actualSideImage H K E hfib) (fun D F he=>(actual_side_equiv_iff H K E hfib D F).mpr he)) id

theorem actual_intrinsic_image_injective {b:ℕ}:Injective (actualIntrinsicImage H K E hfib :IntrinsicClass P h b→IntrinsicClass Q k b):=by
  intro a b' he
  cases a with
  | inl D=>
    cases b' with
    | inl F=>
      induction D using Quotient.inductionOn with | h D =>
        induction F using Quotient.inductionOn with | h F =>
          exact congrArg Sum.inl (Quotient.sound ((actual_side_equiv_iff H K E hfib D F).mp
            (Quotient.exact (Sum.inl.inj he))))
    | inr F=>cases he
  | inr D=>
    cases b' with
    | inl F=>cases he
    | inr F=>exact congrArg Sum.inr (Sum.inr.inj he)

end GeneralMultibrot.ActualALTopologicalClassDictionary
