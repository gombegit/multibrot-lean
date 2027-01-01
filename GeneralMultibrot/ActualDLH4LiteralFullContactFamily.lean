/- Transport exact completed native contact data from the
original retained FULL labels to every representation of the
actual projected source family. Equality of smooth curves is
literal pointwise equality, not an abstract homotopy. -/
module
public import GeneralMultibrot.ActualDLH4LaggedSelectedContactNative
public import GeneralMultibrot.ActualDLDoubleSewnCompleteEndpoints
@[expose] public section
open Set Function Filter Topology Complex
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLDoubleSewnEmbedding
open GeneralMultibrot.ActualDLDoubleSewnPrefixSeed GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualDLDoubleSewnPriorRegistry GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
open GeneralMultibrot.ParametricWidth (Curve)
open GeneralMultibrot.RectangularTrimming (smoothCurve)
namespace GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
local notation "Ipar"=>Ioo (0:ℝ) 1

theorem actual_H4_literal_projected_full_family
    {κ:Type*}{p:ℕ}{V L B:Set ℂ}{K:Fin p→Set ℂ}{i:Fin p}
    {r:ℝ}{q:ℂ→ℂ}{Y' K' B₀:Set ℂ}
    {R:FilledEnd (V\⋃j,K j) (K i)}{T:FilledEnd Y' K'}{I:NestedInclusion R T}
    {C:FilledEnd (R.D\R.H ''(K i∩L)) (R.H ''B)}
    {A:PrefixSeed (r:=r) (q:=q) (B₀:=B₀) R T I C}
    (P:κ→SelectedLaggedPrefix R T I C A)(F:∀j,LiteralSecondPrefix (P j))
    (A₀:FilledEnd (V\L) B)(E:DoubleEmbedding i R C A₀)
    (H:Curve Ipar ℂ→Prop)
    (h:∀j,Full P F j→
      H (smoothCurve (E.G∘(F j).L.g) (E.Gd.continuousOn.comp (F j).L.gd.continuousOn (F j).L.gm))):
    ∀γ∈smoothProjectedFamily E.Gd (fullSource P F),H γ:=by
  rintro γ ⟨g,gd,gm,⟨j,hFull,hEq⟩,rfl⟩
  have he:EqOn (E.G∘g) (E.G∘(F j).L.g) Ipar:=by
    intro t ht
    have ht' := congrArg (fun δ:Curve Ipar ℂ=>δ.path ⟨t,ht⟩) hEq
    exact congrArg E.G ht'
  rw [smoothCurve_eqOn he]
  exact h j hFull

end GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
