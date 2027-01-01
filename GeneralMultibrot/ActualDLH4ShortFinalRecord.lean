/-
Use the actual earlier original fat/thin registry on the
LITERAL completed double-sewn prefixes associated with the
retained lagged AL leaves. The selected essential gap pins
the true physical terminal point. Its deepest physical
window condition is still the separate H4 native reference
and foot-band geometry input; no independent terminal
point or independent curve family is permitted.

Source-only recovery.
-/
module
public import GeneralMultibrot.ActualDLH4FixedFatShortStagePrior
public import GeneralMultibrot.ActualDLH4FixedFatLongTerminalRegistry
public import GeneralMultibrot.ActualDLRecordPadding
public import GeneralMultibrot.ActualDLOriginalNoSpiralStageRegistry
public import GeneralMultibrot.ActualDLLaggedNoSpiralRegistry
public import GeneralMultibrot.ActualDLLaggedPhysicalRecordEarlier
public import GeneralMultibrot.ActualDLH4LiteralGapStart
public import GeneralMultibrot.ActualDLRecordPadding
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory unitInterval
open scoped ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualDLDoubleSewnEmbedding GeneralMultibrot.ActualDLDoubleSewnPrefixSeed
open GeneralMultibrot.ActualDLDoubleSewnPriorRegistry GeneralMultibrot.ActualDLLaggedPhysicalRecord
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLSewnFatPrefixGeometry
open GeneralMultibrot.ActualDLPhysicalSide GeneralMultibrot.ActualDLPreimageAttachment
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLVerifiedRecordGain GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ActualDLUniformPhysicalRegistrySize
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 4500000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Exact original compact contact of the same retained
complete leaf, not an arbitrary new endpoint. -/
theorem actual_H4_short_final_record
    {d p bnd:ℕ}{hd:2≤d}
    {V L B:Set ℂ}{K:Fin p→Set ℂ}{i:Fin p}
    {Y' K' B₀:Set ℂ}
    (R:FilledEnd (V\⋃j,K j) (K i))(T:FilledEnd Y' K')(I₀:NestedInclusion R T)
    (C:FilledEnd (R.D\R.H ''(K i∩L)) (R.H ''B))(A₀:FilledEnd (V\L) B)
    (E₀:DoubleEmbedding i R C A₀)
    (hB:B⊆K i∩L)(hLK:L⊆⋃j,K j)(hL:IsCompact L)(hKi:IsCompact (K i))
    {ι κ:Type*}{YS YT:Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys YS N P h)(HT:Sys YT N' Q k)(a:Arc P h)(b:Arc Q k)
    {F:ℂ→ℂ}
    (C₁:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    (C₂:MarkedCoverIso (P a.f) (Q b.f) F (h a.f) (k b.f))
    (hSq:∀z∈CanonicalQuadCore.S (h a.e),b.T (C₁.T z)=C₂.T (a.T z))
    (M:MarkedFlower HT b)(hW:5<M.R.W){q:ℂ→ℂ}
    (A:PrefixSeed (r:=M.R.W-2) (q:=q) (B₀:=B₀) R T I₀ C)
    (qi:InjOn q (Bx (M.R.W-2)))
    (hBase:∀w∈Bx (M.R.W-2),q w=Q b.e (M.R.Φ (w+1)))
    (TL:Set ℝ)(hTL:TL⊆Ioo 0 (M.R.W-2))
    (G:TL→SelectedLaggedPrefix R T I₀ C A)(hG:∀j,(G j).x=(j:ℝ))
    {Bbase:Set ℂ}(hBc:IsCompact Bbase)(hBaseB:Bbase⊆B)(hPB:∀j,(G j).p∈Bbase)
    (J:∀j,LiteralSecondPrefix (G j))
    (Mid:∀j,LiteralLaggedMiddle (N:=N) (YS:=YS) (v:=(G j).v) C₁ M (G j).s)
    {M₀ δ:ℝ}{e:ℕ}(he:e≤degreeMax d bnd)
    (hM:0≤M₀)(hδ:0≤δ)
    (H:RingCoordinates A₀.D (A₀.H ''Bbase))(hR:H.h⁻¹≤(degreeMax d bnd:ℝ)*M₀)
    (hMass:ENNReal.ofReal ((1-δ)*(M.R.W-2))≤volume TL)
    (hShort:∃Side:Fin e→Set (Curve Ipar ℂ),
      (∀i,SmoothFamilyIn A₀.D (Side i))∧
      (∀i,width volume (Side i)≤ENNReal.ofReal
        (sideConstant (degreeMax d bnd) (dyadicMax d bnd)*(M₀+1)))∧
      ∀γ∈smoothProjectedFamily E₀.Gd (fullSource G J),∃δ'∈⋃i,Side i,Subcurve γ δ'):
    Nonempty (VerifiedRecordData (M.R.W-2) M₀ δ (registryMax d bnd)
      (degreeMax d bnd) (dyadicMax d bnd) (3*(degreeMax d bnd:ℝ))):=by
  obtain ⟨Side,hSide,hSidew,hPrior⟩:=hShort
  have hEmpty:SmoothFamilyIn A₀.D (∅:Set (Curve Ipar ℂ)):=by intro γ hγ;exact False.elim hγ
  have hEmax:0≤(degreeMax d bnd:ℝ):=by positivity
  have hPrior':∀γ∈smoothProjectedFamily E₀.Gd (fullSource G J),
      ∃δ'∈(∅:Set (Curve Ipar ℂ))∪⋃i,Side i,Subcurve γ δ':=by
    simpa only [empty_union] using hPrior
  obtain ⟨Rec⟩:=actual_lagged_selected_H4_record_earlier R T I₀ C A₀ E₀ hB hLK hL hKi
    HS HT a b C₁ C₂ hSq M hW A qi hBase TL hTL G hG hBc hBaseB hPB J Mid H
    hM hδ (show 0≤(0:ℝ) by norm_num) hEmax hR hMass Side ∅ hSide hEmpty hSidew
      (by rw [actual_empty_physical_curve_width];simp) hPrior'
  have hN:e≤registryMax d bnd:=by
    refine he.trans ?_
    have hd':1≤d:=by omega
    have hC:1≤(4+2*bnd*degreeMax d bnd)*d:=Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
    unfold registryMax
    simpa only [one_mul] using Nat.mul_le_mul_right (degreeMax d bnd) hC
  have hV:0+(degreeMax d bnd:ℝ)≤3*(degreeMax d bnd:ℝ):=by linarith
  exact actual_verified_record_padding hM hN le_rfl le_rfl hV Rec

end GeneralMultibrot.ActualALMeasuredSelection
