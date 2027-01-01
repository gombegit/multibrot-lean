/-
Private general-degree Multibrot AL6.1. The invariant-class
realization relation is now expressed by genuine physical
completed paths in the actual one-step sewn return domain.
Every actual non-hop successor has an exact global marked
class representative. The time-refinement relation follows
from the actual earlier obstacle preimage and commuting maps,
on every original gap parameter, not an imposed adjacency
graph. The remaining good-leaf inputs are explicit physical
piece certificates (which can be obtained by intrinsic width
transport and actual gap-class assignment).
-/
module
public import GeneralMultibrot.CanonicalActualIntrinsicPathImage
public import GeneralMultibrot.ActualNestedTimePieceGapTransport
public import GeneralMultibrot.CanonicalActualSewnRayFamilyGaps

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open scoped Real
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualNestedTimePieceGapTransport
noncomputable section
namespace GeneralMultibrot.CanonicalActualALRealizationStep
set_option maxHeartbeats 2300000

/-- True side-trivial completed gap at a chosen ordinary end,
with both actual endpoint coordinates in the one translated
real mark interval, not merely one projected circular side. -/
def actualSideTrivialRep {ι:Type*}{P:ι→ℂ→ℂ}{h:ι→ℝ}{b:ℕ}
    (l u:ι→Fin b→ℝ)(γ:C(I,ℂ)):Prop:=
  ∃e:ι,∃a:Fin b,∃n:ℤ,∃β:ProperIdealPath (h e) 0 0 univ univ,
    (β.path 0).re∈Ioo (l e a+n) (u e a+n)∧
    (β.path 1).re∈Ioo (l e a+n) (u e a+n)∧
    ∀t∈Ioo (0:I) 1,P e (β.path t)=γ t

/-- Actual marked proper return of the literal continuous
path. This preserves physical parameters and takes values in
the actual destination filled disk.
-/
def actualReturnPath {Y Y' K K':Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' K')
    {F:ℂ→ℂ}{d:ℕ}(R:MarkedReturn A B F d)
    (γ:C(I,ℂ))(hγ:∀t,γ t∈A.D):C(I,ℂ):=
  ⟨R.G∘γ,continuousOn_univ.mp (R.diff.continuousOn.comp γ.continuous.continuousOn
    (fun _ _=>hγ _))⟩

def literalGap (γ:C(I,ℂ))(st:I×I):C(I,ℂ):=(actualContactSubpath γ st).toContinuousMap

/-- The exact actual AL6.1 realization by a genuine path in the
actual one-step filled domain. It avoids periodic obstacles
in its interior, avoids all specified cusps, realizes a true
global class, and has FINITELY many non-side-trivial next gaps.
Every actual successive piece is trivial or a hop, or its
proper-map image has a true global marked class in X.
-/
def ActualALRealizes {ι ι':Type*}{P:ι→ℂ→ℂ}{h:ι→ℝ}{Q:ι'→ℂ→ℂ}{k:ι'→ℝ}
    {b b':ℕ}(l u:ι→Fin b→ℝ)(l' u':ι'→Fin b'→ℝ)
    {Y₁ Y₀ K₁ K₀:Set ℂ}(B₁:FilledEnd Y₁ K₁)(B₀:FilledEnd Y₀ K₀)
    (W:NestedInclusion B₁ B₀){F:ℂ→ℂ}{d:ℕ}(S:MarkedReturn B₁ B₀ F d)
    (C Z Cusp:Set ℂ)(x:IntrinsicClass P h b)(X:Finset (IntrinsicClass P h b)):Prop:=
  ∃δ:C(I,ℂ),∃hδ:∀t,δ t∈B₁.D,
    δ 0∈C∧δ 1∈C∧(∀t∈Ioo (0:I) 1,δ t∉C)∧(∀t,δ t∉Cusp)∧
    actualIntrinsicPathRep (P:=P) (h:=h) l u x (actual_nested_path B₁ B₀ W δ hδ)∧
    {st:I×I|st∈actualContactGaps (δ ⁻¹'Z)∧
      ¬actualSideTrivialRep (P:=Q) (h:=k) l' u' (literalGap δ st)}.Finite∧
    ∀st∈actualContactGaps (δ ⁻¹'Z),
      actualTrivialOrHopRep (P:=Q) (h:=k) l' u' (literalGap δ st)∨
      ∃c∈X,actualIntrinsicPathRep (P:=P) (h:=h) l u c
        (actualReturnPath B₁ B₀ S (literalGap δ st) (fun t=>hδ (Icc.convexComb st.1 st.2 t)))

/-- A genuine deeper physical path piece yields the actual
realization relation at the shallower one-step surface.
Each successor certificate is for the exact original deep
gap's actual proper return and then actual nested inclusion.
The exact correspondence of contact gaps and next physical
paths is derived here, not assumed. The class set X is thus
the actual next time's marked class set.
-/
theorem actual_deep_piece_realization {ι ι':Type*}{P:ι→ℂ→ℂ}{h:ι→ℝ}{Q:ι'→ℂ→ℂ}{k:ι'→ℝ}
    {b b':ℕ}(l u:ι→Fin b→ℝ)(l' u':ι'→Fin b'→ℝ)
    {Y₀ Y₁ Z₀ Z₁ K₀ K₁ L₀ L₁:Set ℂ}
    (A₀:FilledEnd Y₀ K₀)(A₁:FilledEnd Y₁ K₁)(B₀:FilledEnd Z₀ L₀)(B₁:FilledEnd Z₁ L₁)
    (hSub₀:L₀⊆K₀)(hSub₁:L₁⊆K₁)
    (U:NestedInclusion A₀ B₀)(V:NestedInclusion A₁ B₁)(W:NestedInclusion B₀ B₁)
    {F:ℂ→ℂ}{d d':ℕ}(R:MarkedReturn A₀ A₁ F d)(S:MarkedReturn B₀ B₁ F d')
    (hL:L₀.Nonempty)(hF:MapsTo F L₀ L₁)
    (C T M:Set ℂ)(hC:C⊆L₀)(hT:T⊆L₀)(hM:M⊆L₀)
    (γ:C(I,ℂ))(hγ:∀t,γ t∈A₀.D)
    (hγ0:γ 0∈A₀.H '' C)(hγ1:γ 1∈A₀.H '' C)
    (hInner:∀t∈Ioo (0:I) 1,γ t∉A₀.H '' C)(hNo:∀t,γ t∉A₀.H '' M)
    (x:IntrinsicClass P h b)(X:Finset (IntrinsicClass P h b))
    (hStart:actualIntrinsicPathRep (P:=P) (h:=h) l u x
      (actual_nested_path B₀ B₁ W (actual_nested_path A₀ B₀ U γ hγ)
        (fun t=>U.maps (hγ t))))
    (hFinite:
      let δ:=actual_nested_path A₀ B₀ U γ hγ
      {st:I×I|st∈actualContactGaps (δ ⁻¹'(B₀.H '' T))∧
        ¬actualSideTrivialRep (P:=Q) (h:=k) l' u' (literalGap δ st)}.Finite)
    (hEach:∀st∈actualContactGaps (γ ⁻¹'(A₀.H '' T)),
      actualTrivialOrHopRep (P:=Q) (h:=k) l' u'
        (literalGap (actual_nested_path A₀ B₀ U γ hγ) st)∨
      ∃a∈X,actualIntrinsicPathRep (P:=P) (h:=h) l u a
        (actual_nested_path A₁ B₁ V
          (actualReturnPath A₀ A₁ R (literalGap γ st) (fun t=>hγ (Icc.convexComb st.1 st.2 t)))
          (fun t=>R.maps (hγ (Icc.convexComb st.1 st.2 t))))):
    ActualALRealizes (P:=P) (h:=h) (Q:=Q) (k:=k) l u l' u' B₀ B₁ W S
      (B₀.H '' C) (B₀.H '' T) (B₀.H '' M) x X:=by
  let δ:=actual_nested_path A₀ B₀ U γ hγ
  have hδ:∀t,δ t∈B₀.D:=fun t=>U.maps (hγ t)
  have hContactC:=actual_nested_contact_times A₀ B₀ U C hC γ hγ
  have hContactM:=actual_nested_contact_times A₀ B₀ U M hM γ hγ
  obtain ⟨hGap,hImage⟩:=actual_nested_time_gap_refinement A₀ A₁ B₀ B₁ hSub₀ hSub₁ U V R S hL hF T hT γ hγ
  refine ⟨δ,hδ,?_,?_,?_,?_,hStart,hFinite,?_⟩
  · change (0:I)∈(U.G∘γ)⁻¹'(B₀.H '' C)
    rwa [←hContactC]
  · change (1:I)∈(U.G∘γ)⁻¹'(B₀.H '' C)
    rwa [←hContactC]
  · intro t ht
    change t∉(U.G∘γ)⁻¹'(B₀.H '' C)
    rw [←hContactC]
    exact hInner t ht
  · intro t
    change t∉(U.G∘γ)⁻¹'(B₀.H '' M)
    rw [←hContactM]
    exact hNo t
  · intro st hst
    have hst':st∈actualContactGaps (γ ⁻¹'(A₀.H '' T)):=hGap.symm ▸ hst
    rcases hEach st hst' with ht|⟨a,ha,hRep⟩
    · exact Or.inl ht
    · refine Or.inr ⟨a,ha,?_⟩
      have hEq:actualReturnPath B₀ B₁ S (literalGap δ st) (fun t=>hδ (Icc.convexComb st.1 st.2 t))=
        actual_nested_path A₁ B₁ V (actualReturnPath A₀ A₁ R (literalGap γ st)
          (fun t=>hγ (Icc.convexComb st.1 st.2 t))) (fun t=>R.maps (hγ (Icc.convexComb st.1 st.2 t))) := by
        ext t
        exact hImage st hst' t
      rwa [hEq]

end GeneralMultibrot.CanonicalActualALRealizationStep
