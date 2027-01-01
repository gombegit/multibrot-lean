/-
Private general-degree Multibrot AL3.0. A genuine smaller
one-hole physical disk restriction is embedded holomorphically
in the actual possibly noninjective sewn disk. Its global
physical projection is inverse there; it identifies every
actual marked compact subset exactly. Two such restrictions
commute with their actual proper returns by the verified
nested filled return square.
-/
module
public import GeneralMultibrot.ActualFilledBaseProjection
public import GeneralMultibrot.ActualNestedFilledReturnSquare

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualNestedFilledReturnSquare
noncomputable section
namespace GeneralMultibrot.ActualALPLRestrictionEmbedding

/-- A true equal-hole planar restriction yields an actual
globally injective embedded subdisk of the full sewn disk.
All compact earlier marks agree there. -/
theorem actual_AL_one_hole_embedding {V Y K:Set ℂ}
    (E:FilledEnd (V\K) K)(A:FilledEnd Y K)
    (hV:IsOpen V)(hVs:IsSimplyConnected V)(hVb:IsBounded V)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hKV:K⊆V)(hY:V\K⊆Y)(hYK:Y⊆Kᶜ)(hYb:IsBounded Y):
    ∃J:NestedInclusion E A,InjOn J.G E.D∧IsOpen (J.G '' E.D)∧
      A.C⊆J.G '' E.D∧(∀T⊆K,J.G '' (E.H '' T)=A.H '' T)∧
      BijOn A.Q (J.G '' E.D) V:=by
  obtain ⟨J⟩:=actual_filled_inclusion_between_nested_ends E A hK hKc hKf hKn
    Subset.rfl hY (by rw [sdiff_self];exact empty_subset _) hYK hYb
  have hE:=actual_filled_base_projection_bijective hV hVs hVb hK hKn.nonempty hKV E
  have hInj:InjOn J.G E.D:=by
    intro x hx y hy he
    apply hE.injOn hx hy
    rw [←J.rel _ hx,←J.rel _ hy,he]
  have hOpen:IsOpen (J.G '' E.D):=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn E.Dopen J.diff hInj
  have hMarks(T:Set ℂ)(hT:T⊆K):J.G '' (E.H '' T)=A.H '' T:=by
    rw [image_image]
    exact image_congr (fun x hx=>J.phys x (J.KO (hT hx)))
  have hSub:A.C⊆J.G '' E.D:=by
    rw [←A.HC,←hMarks K Subset.rfl]
    apply image_mono
    rw [E.HC]
    exact E.CD
  have hBij:BijOn A.Q (J.G '' E.D) V:=by
    refine ⟨?_,?_,?_⟩
    · rintro _ ⟨z,hz,rfl⟩
      rw [J.rel _ hz];exact hE.mapsTo hz
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
      rw [J.rel _ hx,J.rel _ hy] at he
      exact congrArg J.G (hE.injOn hx hy he)
    · intro z hz
      obtain ⟨w,hw,he⟩:=hE.surjOn hz
      exact ⟨J.G w,mem_image_of_mem _ hw,(J.rel _ hw).trans he⟩
  exact ⟨J,hInj,hOpen,hSub,hMarks,hBij⟩

/-- The actual embedded smaller source and target unbranched
physical projections are exact over the original proper return.
The analytic commute is a theorem, not topological conjugacy
assumed for the manufactured filled surface. -/
theorem actual_AL_embedded_return_square {V₀ V₁ Y₀ Y₁ K₀ K₁:Set ℂ}
    (E₀:FilledEnd (V₀\K₀) K₀)(E₁:FilledEnd (V₁\K₁) K₁)
    (A₀:FilledEnd Y₀ K₀)(A₁:FilledEnd Y₁ K₁)
    (J₀:NestedInclusion E₀ A₀)(J₁:NestedInclusion E₁ A₁)
    {F:ℂ→ℂ}{d e:ℕ}(R:MarkedReturn E₁ E₀ F d)(S:MarkedReturn A₁ A₀ F e)
    (hK:K₁.Nonempty)(hF:MapsTo F K₁ K₀):
    EqOn (S.G∘J₁.G) (J₀.G∘R.G) E₁.D:=
  actual_nested_filled_return_square E₁ E₀ A₁ A₀ Subset.rfl Subset.rfl J₁ J₀ R S hK hF

end GeneralMultibrot.ActualALPLRestrictionEmbedding
