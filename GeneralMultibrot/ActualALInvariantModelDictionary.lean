/- The finite actual AL invariant class family in the small
embedded model is the exact preimage of the global family under
the injective marked dictionary. Its genuine normalized-model
image remains invariant, without any comparison of conformal
widths under the QC change of coordinates. -/
module
public import GeneralMultibrot.ActualALPhysicalInvariantReflection
@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet GeneralMultibrot.CanonicalActualIntrinsicPathImage
open GeneralMultibrot.ActualALTopologicalClassDictionary GeneralMultibrot.ActualALPhysicalInvariantTransport
open GeneralMultibrot.ActualALReflectEmbeddedIntrinsic GeneralMultibrot.ActualALTopologicalEndTransport
noncomputable section
namespace GeneralMultibrot.ActualALInvariantModelDictionary
set_option maxHeartbeats 2200000

/-- Each genuine member of the large-surface invariant family
has a small-surface realization by the preceding compression
and reflection theorem. The finite collection chosen here
retains every successor exactly; unlike choosing independently
for each successor path, the injection identifies its unique
class already in the chosen finite set. -/
theorem actual_reflected_invariant_family {ι κ:Type*}{P:ι→ℂ→ℂ}{h:ι→ℝ}{Q:κ→ℂ→ℂ}{k:κ→ℝ}
    {b m:ℕ}{G:Type*}(l u:ι→Fin b→ℝ)(l' u':κ→Fin m→ℝ)
    {U:Set ℂ}{F:ℂ→ℂ}(hF:ContinuousOn F U)(C Z Cusp:Set ℂ)
    (e:IntrinsicClass P h b→G)(he:Injective e)(X:Finset G)
    (hEach:∀x∈X,∃x',e x'=x∧PhysicalALRealizes (P:=P) (h:=h) (Q:=Q) (k:=k)
      l u l' u' hF C Z Cusp x' (e⁻¹'(X:Set G))):
    ∃Y:Finset (IntrinsicClass P h b),
      (Y:Set (IntrinsicClass P h b))=e⁻¹'(X:Set G)∧
      (∀x∈Y,PhysicalALRealizes (P:=P) (h:=h) (Q:=Q) (k:=k) l u l' u' hF C Z Cusp x Y)∧
      ∀x∈X,∃! y,y∈Y∧e y=x:=by
  classical
  let S:=e⁻¹'(X:Set G)
  have hS:S.Finite:=X.finite_toSet.preimage he.injOn
  let Y:=hS.toFinset
  have hYS:(Y:Set (IntrinsicClass P h b))=S:=hS.coe_toFinset
  refine ⟨Y,hYS,?_,?_⟩
  · intro y hy
    have hy':e y∈X:=by
      change y∈S
      rw[←hYS];exact hy
    obtain ⟨z,hz,hR⟩:=hEach (e y) hy'
    have hSame:z=y:=he hz
    rw[hSame] at hR
    change PhysicalALRealizes (P:=P) (h:=h) (Q:=Q) (k:=k) l u l' u' hF C Z Cusp y S at hR
    rwa[←hYS] at hR
  · intro x hx
    obtain ⟨y,hy,hR⟩:=hEach x hx
    have hY:y∈Y:=by change y∈(↑Y:Set (IntrinsicClass P h b));rw[hYS];change e y∈X;rw[hy];exact hx
    exact ⟨y,⟨hY,hy⟩,fun z hz=>he (hz.2.trans hy.symm)⟩

/-- The complete true normalized-model image of such a physical
invariant set has exactly the same finite cardinality, and every
member has an actual one-step physical model realization. This
uses the genuine continuous two-end covering squares and exact
marked boundary coordinates. No analytic width inequality is
asserted for the QC homeomorphism. -/
theorem actual_normalized_invariant_family_image
    {ι κ:Type*}{Y Y' Z Z':Set ℂ}{N N':ι→Filter ℂ}{M M':κ→Filter ℂ}
    {P P':ι→ℂ→ℂ}{Q Q':κ→ℂ→ℂ}{h h':ι→ℝ}{k k':κ→ℝ}{J:ℂ≃ₜℂ}
    (A:Sys Y N P h)(A':Sys Y' N' P' h')(B:Sys Z M Q k)(B':Sys Z' M' Q' k')
    (E:∀i,TopologicalEndTransport (P i) (P' i) J (h i) (h' i))
    (E':∀i,TopologicalEndTransport (Q i) (Q' i) J (k i) (k' i))
    (hfib:∀i z,z∈GeneralMultibrot.CanonicalQuadCore.S (h i)→∀w∈GeneralMultibrot.CanonicalQuadCore.S (h i),
      P i z=P i w→(E i).T z=(E i).T w→z=w)
    {b m:ℕ}(l u l₀ u₀:ι→Fin b→ℝ)(l' u' l₁ u₁:κ→Fin m→ℝ)
    (hL:∀i j,(E i).b (l i j)=l₀ i j)(hU:∀i j,(E i).b (u i j)=u₀ i j)
    (hL':∀i j,(E' i).b (l' i j)=l₁ i j)(hU':∀i j,(E' i).b (u' i j)=u₁ i j)
    {U U':Set ℂ}{F F':ℂ→ℂ}(hF:ContinuousOn F U)(hF':ContinuousOn F' U')
    (hUU:MapsTo J U U')(hConj:∀z∈U,J (F z)=F' (J z))
    {C Zc Cusp C' Zc' Cusp':Set ℂ}
    (hC:J '' C=C')(hZ:J '' Zc=Zc')(hCusp:J '' Cusp=Cusp')
    (X:Finset (IntrinsicClass P h b))
    (hX:∀x∈X,PhysicalALRealizes (P:=P) (h:=h) (Q:=Q) (k:=k) l u l' u' hF C Zc Cusp x X):
    let map:=actualIntrinsicImage A A' E hfib
    ∃X':Finset (IntrinsicClass P' h' b),
      (X':Set (IntrinsicClass P' h' b))=map '' (X:Set (IntrinsicClass P h b))∧
      X'.card=X.card∧
      ∀x∈X',PhysicalALRealizes (P:=P') (h:=h') (Q:=Q') (k:=k') l₀ u₀ l₁ u₁ hF' C' Zc' Cusp' x X':=by
  intro map
  classical
  have hm:Injective map:=actual_intrinsic_image_injective A A' E hfib
  let emb:IntrinsicClass P h b ↪ IntrinsicClass P' h' b:=⟨map,hm⟩
  let X':=X.map emb
  have hX':(X':Set (IntrinsicClass P' h' b))=map '' (X:Set (IntrinsicClass P h b)):=by
    ext x;change (x∈X.map emb)↔_;rw[Finset.mem_map];rfl
  refine ⟨X',hX',Finset.card_map _,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩:=show x∈map '' (X:Set (IntrinsicClass P h b)) from hX'▸hx
  rw[hX']
  exact actual_physical_invariant_model_image A A' B B' E E' hfib l u l₀ u₀ l' u' l₁ u₁
    hL hU hL' hU' hF hF' hUU hConj hC hZ hCusp (hX y hy)

end GeneralMultibrot.ActualALInvariantModelDictionary
