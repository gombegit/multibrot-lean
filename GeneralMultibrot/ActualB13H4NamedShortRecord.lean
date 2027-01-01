/-  Final short-depth H4 record on the actual coherent named
double-sewn palette (after literal native prefix reindex). The
prior-family bound is the genuine fixed Fat short-stage registry;
all old/refined set relations and the old physical embedding are
read from the palette, not additional hypotheses. -/
module
public import GeneralMultibrot.ActualB13H4NamedLiteralRecordPrefix
public import GeneralMultibrot.ActualDLH4ShortFinalRecord
public import GeneralMultibrot.ActualDLProjectedRegistry
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualDLDoubleSewnEmbedding GeneralMultibrot.ActualDLDoubleSewnPrefixSeed
open GeneralMultibrot.ActualDLDoubleSewnPriorRegistry GeneralMultibrot.ActualDLLaggedPhysicalRecord
open GeneralMultibrot.ActualDLVerifiedRecordGain GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLPhysicalSide GeneralMultibrot.ActualDLUniformPhysicalRegistrySize
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualDLRealAttachment (SmoothFamilyIn smoothProjectedFamily)
namespace GeneralMultibrot.ActualDLDoubleSewnEmbedding
set_option maxHeartbeats 2600000

theorem actual_H4_named_short_record
    {d bnd:ℕ}{hd:2≤d}
    {Y K Y' B V L YT KT B₀:Set ℂ}{R:FilledEnd Y K}{A:FilledEnd Y' B}
    (Pal:CoherentDoubleSewnPalette R A V L)(T:FilledEnd YT KT)(I:NestedInclusion R T)
    {ι κ:Type*}{YS YC:Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    {a:Arc P h}{b:Arc Q k}{F:ℂ→ℂ}
    (HS:Sys YS N P h)(HT:Sys YC N' Q k)
    (C₁:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    (C₂:MarkedCoverIso (P a.f) (Q b.f) F (h a.f) (k b.f))
    (hSq:∀z∈CanonicalQuadCore.S (h a.e),b.T (C₁.T z)=C₂.T (a.T z))
    (M:MarkedFlower HT b)(hW:5<M.R.W){q:ℂ→ℂ}
    (qi:InjOn q (Bx (M.R.W-2)))
    (hBase:∀w∈Bx (M.R.W-2),q w=Q b.e (M.R.Φ (w+1)))
    (TL:Set ℝ)(hTL:TL⊆Ioo 0 (M.R.W-2))
    (Seed:PrefixSeed (r:=M.R.W-2) (q:=q) (B₀:=B₀)
      (reindexFilled Pal.oldDomain Pal.oldCap R) T
      (reindexNestedInclusion Pal.oldDomain Pal.oldCap rfl rfl I) Pal.C)
    (G:TL→SelectedLaggedPrefix (reindexFilled Pal.oldDomain Pal.oldCap R) T
      (reindexNestedInclusion Pal.oldDomain Pal.oldCap rfl rfl I) Pal.C Seed)
    (hG:∀x,(G x).x=x.val)(hBc:IsCompact B₀)(hBaseB:B₀⊆B)
    (J:∀x,LiteralSecondPrefix (G x))
    (Mid:∀x,LiteralLaggedMiddle (YS:=YS) (N:=N) (v:=(G x).v) C₁ M (G x).s)
    {W δ:ℝ}{e:ℕ}(he:e≤degreeMax d bnd)(hW₀:0≤W)(hδ:0≤δ)
    (H:RingCoordinates A.D (A.H ''B₀))(hR:H.h⁻¹≤(degreeMax d bnd:ℝ)*W)
    (hMass:ENNReal.ofReal ((1-δ)*(M.R.W-2))≤volume TL)
    (hShort:∃Side:Fin e→Set (Curve (Ioo (0:ℝ) 1) ℂ),
      (∀i,SmoothFamilyIn A.D (Side i))∧
      (∀i,width volume (Side i)≤ENNReal.ofReal
        (sideConstant (degreeMax d bnd) (dyadicMax d bnd)*(W+1)))∧
      ∀γ∈smoothProjectedFamily Pal.emb.Gd (fullSource G J),∃δ'∈⋃i,Side i,Subcurve γ δ'):
    Nonempty (VerifiedRecordData (M.R.W-2) W δ (registryMax d bnd)
      (degreeMax d bnd) (dyadicMax d bnd) (3*(degreeMax d bnd:ℝ))):=by
  obtain ⟨H',hh,_,_⟩:=actual_H4_reindex_original_ring Pal.earlierDomain A H
  have hR':H'.h⁻¹≤(degreeMax d bnd:ℝ)*W:=hh.symm ▸ hR
  have hShort':∃Side:Fin e→Set (Curve (Ioo (0:ℝ) 1) ℂ),
      (∀i,SmoothFamilyIn (reindexFilled Pal.earlierDomain rfl A).D (Side i))∧
      (∀i,width volume (Side i)≤ENNReal.ofReal
        (sideConstant (degreeMax d bnd) (dyadicMax d bnd)*(W+1)))∧
      ∀γ∈smoothProjectedFamily Pal.emb.Gd (fullSource G J),∃δ'∈⋃i,Side i,Subcurve γ δ':=by
    simpa only[reindexFilled_D] using hShort
  exact actual_H4_short_final_record (hd:=hd) (bnd:=bnd)
    (reindexFilled Pal.oldDomain Pal.oldCap R) T (reindexNestedInclusion Pal.oldDomain Pal.oldCap rfl rfl I)
    Pal.C (reindexFilled Pal.earlierDomain rfl A) Pal.emb
    Pal.earlierSub Pal.refinedSubset Pal.refinedCompact (Pal.oldCompact Pal.i)
    HS HT a b C₁ C₂ hSq M hW Seed qi hBase TL hTL G hG hBc hBaseB (fun x=>(G x).hp)
    J Mid he hW₀ hδ H' hR' hMass hShort'

end GeneralMultibrot.ActualDLDoubleSewnEmbedding
