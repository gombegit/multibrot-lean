/-  Final long-depth no-spiral record on the actual coherent
named double-sewn palette. The original Fat registry is built
on the SAME reindexed A₀ before this call. The native ring is
transported literally; physical endpoint window hypothesis is
the actual H4 long native contact theorem. -/
module
public import GeneralMultibrot.ActualB13H4NamedLiteralRecordPrefix
public import GeneralMultibrot.ActualDLOriginalLaggedNoSpiralRecord
public import GeneralMultibrot.ActualDLUniformPhysicalRegistrySize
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
open GeneralMultibrot.ActualDLSewnFatPrefixGeometry GeneralMultibrot.ActualDLPreimageAttachment
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualALMeasuredSelection GeneralMultibrot.ActualDLRealAttachment
namespace GeneralMultibrot.ActualDLDoubleSewnEmbedding
set_option maxHeartbeats 2700000

theorem actual_H4_named_long_record
    {d bnd:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈GeneralMultibrot.multibrotSet d)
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
    {Wf Ephys:Set ℂ}(hEc:IsCompact Ephys)(hEw:Ephys⊆Wf)(hN:N a.e=𝓝ˢ (R.H ''Ephys))
    (Gf:FiniteFatPrefixGeometry hd c Wf B₀)
    {W δ:ℝ}{e:ℕ}(he:e≤degreeMax d bnd)(hW₀:0≤W)(hδ:0≤δ)
    (Reg:OriginalNoSpiralSourceRegistry (reindexFilled Pal.earlierDomain rfl A) Gf W
      (degreeMax d bnd) (dyadicMax d bnd) e (registryMax d bnd))
    (H:RingCoordinates A.D (A.H ''B₀))(hR:H.h⁻¹≤(degreeMax d bnd:ℝ)*W)
    (hMass:ENNReal.ofReal ((1-δ)*(M.R.W-2))≤volume TL)
    (hWindow:∀x:TL,Full G J x→∀y∈Ephys,(G x).v (G x).s=R.H y→∀l,y∈closure (Gf.V l).reg):
    Nonempty (VerifiedRecordData (M.R.W-2) W δ (registryMax d bnd)
      (degreeMax d bnd) (dyadicMax d bnd) (3*(degreeMax d bnd:ℝ))):=by
  obtain ⟨H',hh,_,_⟩:=actual_H4_reindex_original_ring Pal.earlierDomain A H
  have hR':H'.h⁻¹≤(degreeMax d bnd:ℝ)*W:=hh.symm ▸ hR
  exact actual_lagged_no_spiral_record_from_registry hc
    (reindexFilled Pal.oldDomain Pal.oldCap R) T (reindexNestedInclusion Pal.oldDomain Pal.oldCap rfl rfl I)
    Pal.C (reindexFilled Pal.earlierDomain rfl A) Pal.emb
    Pal.earlierSub Pal.refinedSubset Pal.refinedCompact (Pal.oldCompact Pal.i)
    HS HT a b C₁ C₂ hSq M hW Seed qi hBase TL hTL G hG hBc hBaseB (fun x=>(G x).hp)
    J Mid hEc hEw (by simpa only[reindexFilled_H] using hN)
    Gf Reg hW₀ hδ he H' hR' hMass (by simpa only[reindexFilled_H] using hWindow)

end GeneralMultibrot.ActualDLDoubleSewnEmbedding
