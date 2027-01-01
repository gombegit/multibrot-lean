/-
Private general-degree Multibrot AL6.1. Actual invariant-set
stabilization for the complete intrinsic >5 class set of one
true global end system, using actual one-step physical path
realizations. Every surviving class has one genuine completed
physical realization with every non-hop successor surviving.
-/
module
public import GeneralMultibrot.CanonicalActualALRealizationStep

@[expose] public section
open Set Filter Topology Complex Function
open scoped Real Classical
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualPeriodicPhysicalFullTower
noncomputable section
namespace GeneralMultibrot.CanonicalActualALInvariantSet

/-- The actual physical realization relation is monotone in
its permitted global successor classes. This does not replace
or change the actual witnessing path or any of its gap pieces.
-/
theorem actual_AL_realization_monotone {ι ι':Type*}{P:ι→ℂ→ℂ}{h:ι→ℝ}{Q:ι'→ℂ→ℂ}{k:ι'→ℝ}
    {b b':ℕ}(l u:ι→Fin b→ℝ)(l' u':ι'→Fin b'→ℝ)
    {Y₁ Y₀ K₁ K₀:Set ℂ}(B₁:FilledEnd Y₁ K₁)(B₀:FilledEnd Y₀ K₀)
    (W:NestedInclusion B₁ B₀){F:ℂ→ℂ}{d:ℕ}(S:MarkedReturn B₁ B₀ F d)
    (C Z Cusp:Set ℂ)(x:IntrinsicClass P h b){X X':Finset (IntrinsicClass P h b)}
    (hX:X⊆X')
    (hx:ActualALRealizes (P:=P) (h:=h) (Q:=Q) (k:=k) l u l' u' B₁ B₀ W S C Z Cusp x X):
    ActualALRealizes (P:=P) (h:=h) (Q:=Q) (k:=k) l u l' u' B₁ B₀ W S C Z Cusp x X':=by
  obtain ⟨δ,hδ,h0,h1,hInner,hNo,hRep,hFinite,hEach⟩:=hx
  refine ⟨δ,hδ,h0,h1,hInner,hNo,hRep,hFinite,?_⟩
  intro st hst
  rcases hEach st hst with ht|⟨c,hc,hRep'⟩
  · exact Or.inl ht
  · exact Or.inr ⟨c,hX hc,hRep'⟩

/-- Genuine AL invariant class set in the actual global surface.
Inputs X_t are its actual wide physical time-piece classes;
each hStep follows from the genuine temporal gap geometry and
exact class certificates, via actual_deep_piece_realization.
No width list cutoff or hypothetical successor graph.
-/
theorem actual_AL_finite_invariant_from_physical_realizations
    {ι ι':Type*}[Fintype ι]{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {Q:ι'→ℂ→ℂ}{k:ι'→ℝ}(H:Sys Y N P h){m b b':ℕ}(A:Fin m→Arc P h)
    (complete:∀a:Arc P h,2<a.wid→∃j,a.Rel H.pos (A j))
    (l u:ι→Fin b→ℝ)(base:ι→ℝ)(hl:∀e j,base e≤l e j)(hu:∀e j,u e j≤base e+1)
    (l' u':ι'→Fin b'→ℝ)
    {Y₁ Y₀ K₁ K₀:Set ℂ}(B₁:FilledEnd Y₁ K₁)(B₀:FilledEnd Y₀ K₀)
    (W:NestedInclusion B₁ B₀){F:ℂ→ℂ}{d:ℕ}(S:MarkedReturn B₁ B₀ F d)
    (C Z Cusp:Set ℂ)
    (Allowed:IntrinsicClass P h b→Prop)(n:ℕ)(X:ℕ→Finset (IntrinsicClass P h b))
    (hX:∀t≤n,∀x∈X t,x∈ActualGlobalIntrinsicWide (P:=P) (h:=h) l u∧Allowed x)
    (hStep:∀t<n,∀x∈X t,ActualALRealizes (P:=P) (h:=h) (Q:=Q) (k:=k)
      l u l' u' B₁ B₀ W S C Z Cusp x (X (t+1))):
    ∃A₀:Finset (IntrinsicClass P h b),
      (∀x∈A₀,x∈ActualGlobalIntrinsicWide (P:=P) (h:=h) l u∧Allowed x)∧
      (∀x∈A₀,ActualALRealizes (P:=P) (h:=h) (Q:=Q) (k:=k) l u l' u' B₁ B₀ W S C Z Cusp x A₀)∧
      ∀t,t+(18*m*b^2+3*Fintype.card ι*b^2)≤n→X t⊆A₀:=by
  let R:=ActualALRealizes (P:=P) (h:=h) (Q:=Q) (k:=k) l u l' u' B₁ B₀ W S C Z Cusp
  have hNext:∀t<n,∀x∈X t,∃T⊆X (t+1),R x T:=fun t ht x hx=>⟨X (t+1),Finset.Subset.refl _,hStep t ht x hx⟩
  obtain ⟨A₀,hA₀,hFix,hEarly⟩:=actual_allowed_intrinsic_pruning H A complete l u base hl hu Allowed R n X hX hNext
  refine ⟨A₀,hA₀,?_,hEarly⟩
  intro x hx
  obtain ⟨T,hTA,hRT⟩:=hFix x hx
  exact actual_AL_realization_monotone l u l' u' B₁ B₀ W S C Z Cusp x hTA hRT

end GeneralMultibrot.CanonicalActualALInvariantSet
