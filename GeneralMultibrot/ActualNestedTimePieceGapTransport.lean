/-
Private general-degree Multibrot AL6.1. Exact physical time-piece
refinement through genuine sewn nested inclusions and commuting
marked proper returns. The parameter contact set is unchanged
by the nonproper inclusion because its full earlier obstacle
preimage is exact. Thus every actual gap, including any limit
of infinitely many gaps, has the identical parameter interval.
The next image of the same piece commutes pointwise.
-/
module
public import GeneralMultibrot.ActualNestedFilledReturnSquare
public import GeneralMultibrot.CanonicalFiniteEssentialGaps
public import GeneralMultibrot.CanonicalActualFiniteGapClosure

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualNestedFilledReturnSquare
open GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualNestedTimePieceGapTransport
set_option maxHeartbeats 1200000

/-- Exact actual contact-time sets, not only one inclusion of
contacts. Neither global injectivity of G nor local connectivity
of the physical compact pieces is assumed. -/
theorem actual_nested_contact_times {Y Y' K K':Set ℂ}
    (A:FilledEnd Y K)(B:FilledEnd Y' K')(U:NestedInclusion A B)
    (T:Set ℂ)(hT:T⊆K')(γ:C(I,ℂ))(hγ:∀t,γ t∈A.D):
    γ ⁻¹'(A.H '' T)=(U.G∘γ) ⁻¹'(B.H '' T):=by
  ext t;constructor
  · intro ht
    have h:= (U.earlier T hT).symm ▸ ht
    exact h.2
  · intro ht
    have h:γ t∈A.D∩U.G ⁻¹'(B.H '' T):=⟨hγ t,ht⟩
    exact U.earlier T hT ▸ h

/-- The actual continuous representative after inclusion; its
whole range remains in the actual target filled domain. -/
def actual_nested_path {Y₀ Y₁ K₀ K₁:Set ℂ}
    (A:FilledEnd Y₀ K₀)(B:FilledEnd Y₁ K₁)(U:NestedInclusion A B)
    (γ:C(I,ℂ))(hγ:∀t,γ t∈A.D):C(I,ℂ):=
  ⟨U.G∘γ,continuousOn_univ.mp (U.diff.continuousOn.comp γ.continuous.continuousOn
    (fun _ _=>hγ _))⟩

/-- Every actual time-refinement contact gap survives under
the nested inclusion, with the SAME initial and final times.
The actual marked proper return of the image subpath agrees on
EVERY parameter with the next proper return followed by its
nested inclusion. Consequently this is the true same next
piece used in the invariant-class argument, not an arbitrary
selected piece with the same endpoints. -/
theorem actual_nested_time_gap_refinement {Y₀ Y₁ Z₀ Z₁ K₀ K₁ L₀ L₁:Set ℂ}
    (A₀:FilledEnd Y₀ K₀)(A₁:FilledEnd Y₁ K₁)(B₀:FilledEnd Z₀ L₀)(B₁:FilledEnd Z₁ L₁)
    (hSub₀:L₀⊆K₀)(hSub₁:L₁⊆K₁)(U:NestedInclusion A₀ B₀)(V:NestedInclusion A₁ B₁)
    {F:ℂ→ℂ}{e e':ℕ}(R:MarkedReturn A₀ A₁ F e)(S:MarkedReturn B₀ B₁ F e')
    (hL:L₀.Nonempty)(hF:MapsTo F L₀ L₁)
    (T:Set ℂ)(hT:T⊆L₀)(γ:C(I,ℂ))(hγ:∀t,γ t∈A₀.D):
    let δ:=actual_nested_path A₀ B₀ U γ hγ
    actualContactGaps (γ ⁻¹'(A₀.H '' T))=actualContactGaps (δ ⁻¹'(B₀.H '' T))∧
    ∀st∈actualContactGaps (γ ⁻¹'(A₀.H '' T)),∀t:I,
      S.G ((actualContactSubpath δ st) t)=V.G (R.G ((actualContactSubpath γ st) t)):=by
  have hC:=actual_nested_contact_times A₀ B₀ U T hT γ hγ
  have hEq:=actual_nested_filled_return_square A₀ A₁ B₀ B₁ hSub₀ hSub₁ U V R S hL hF
  dsimp
  refine ⟨congrArg actualContactGaps hC,?_⟩
  intro st hst t
  change S.G (U.G (γ (Icc.convexComb st.1 st.2 t)))=V.G (R.G (γ (Icc.convexComb st.1 st.2 t)))
  exact hEq (hγ _)

end GeneralMultibrot.ActualNestedTimePieceGapTransport
