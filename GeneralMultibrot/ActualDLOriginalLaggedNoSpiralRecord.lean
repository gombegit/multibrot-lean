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
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 4500000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Exact original compact contact of the same retained
complete leaf, not an arbitrary new endpoint. -/
theorem actual_lagged_middle_physical_contact
    {r:ℝ}{q:ℂ→ℂ}{Y K Y' K' Z B B₀:Set ℂ}
    {R:FilledEnd Y K}{T:FilledEnd Y' K'}{I₀:NestedInclusion R T}
    {C:FilledEnd Z (R.H ''B)}{A:PrefixSeed (r:=r) (q:=q) (B₀:=B₀) R T I₀ C}
    (G:SelectedLaggedPrefix R T I₀ C A)
    {ι κ:Type*}{YS YT:Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys YS N P h){HT:Sys YT N' Q k}{a:Arc P h}{b:Arc Q k}
    {F:ℂ→ℂ}{C₁:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e)}
    {M:MarkedFlower HT b}(Mid:LiteralLaggedMiddle (N:=N) (YS:=YS) (v:=G.v) C₁ M G.s)
    {Ephys:Set ℂ}(hE:IsCompact Ephys)(hN:N a.e=𝓝ˢ (R.H ''Ephys)):
    ∃y∈Ephys,G.v G.s=R.H y:=by
  have hAF:AF YS (𝓝ˢ (R.H ''Ephys)) (P a.e) (h a.e):=hN ▸ HS.af a.e
  have hc:G.v G.s∈R.H ''Ephys:=
    actual_H4_literal_gap_start_in_inflated (hE.image R.H.continuous) hAF Mid.β
      (G.vd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds G.hs)) Mid.middle
  obtain ⟨y,hy,he⟩:=hc
  exact ⟨y,hy,he.symm⟩

/-- The actual record from the real earlier no-spiral source
registry. The only geometric condition about the completed
prefix endpoint is membership in each true fat window, at
the exact essential contact of the same retained path.
The genuine earlier compact escape reservoir has no factor
from the full lagged covering degree. -/
theorem actual_lagged_no_spiral_record_from_registry
    {d p:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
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
    {Bbase Wf Ephys:Set ℂ}(hBc:IsCompact Bbase)(hBaseB:Bbase⊆B)(hPB:∀j,(G j).p∈Bbase)
    (J:∀j,LiteralSecondPrefix (G j))
    (Mid:∀j,LiteralLaggedMiddle (N:=N) (YS:=YS) (v:=(G j).v) C₁ M (G j).s)
    (hEc:IsCompact Ephys)(hEw:Ephys⊆Wf)(hN:N a.e=𝓝ˢ (R.H ''Ephys))
    (Gf:FiniteFatPrefixGeometry hd c Wf Bbase)
    {M₀ δ:ℝ}{Dmax m e Nmax:ℕ}
    (Reg:OriginalNoSpiralSourceRegistry A₀ Gf M₀ Dmax m e Nmax)
    (hM:0≤M₀)(hδ:0≤δ)(he:e≤Dmax)
    (H:RingCoordinates A₀.D (A₀.H ''Bbase))(hR:H.h⁻¹≤(Dmax:ℝ)*M₀)
    (hMass:ENNReal.ofReal ((1-δ)*(M.R.W-2))≤volume TL)
    (hWindow:∀j:TL,Full G J j→∀y∈Ephys,(G j).v (G j).s=R.H y→∀l,y∈closure (Gf.V l).reg):
    Nonempty (VerifiedRecordData (M.R.W-2) M₀ δ Nmax Dmax m (3*(Dmax:ℝ))):=by
  letI:Fintype Reg.ι:=Reg.finite
  letI:Finite Reg.Jt:=Reg.Jfinite
  have hEnd:∀j,Full G J j→∃y∈Wf,(G j).v (G j).s=R.H y∧∀l,y∈closure (Gf.V l).reg:=by
    intro j hj
    obtain ⟨y,hy,hY⟩:=actual_lagged_middle_physical_contact (G j) HS (Mid j) hEc hN
    exact ⟨y,hEw hy,hY,hWindow j hj y hy hY⟩
  obtain ⟨D,W,hD,hS,hDw,hSw,hPrior⟩:=actual_lagged_no_spiral_prior_registry hc hB G J A₀ E₀ qi
    (fun j=>hBaseB (hPB j)) Reg.Wcompact Reg.Wconn Reg.Wglobal Reg.Wsub Gf hM
    Reg.Z Reg.Fa Reg.fatSource Reg.fatWhole
    (fun j=>A₀.H ''Reg.J j) (fun j=>((Reg.compact j).image A₀.H.continuous).isClosed)
    (fun _ _ h=>Set.disjoint_image_of_injective A₀.H.injective (Reg.disj h))
    Reg.thin Reg.distinct (Reg.crossing 0) (Reg.crossing 1) Reg.neighbor hPB hEnd
  obtain ⟨Rec⟩:=actual_lagged_selected_H4_record_earlier R T I₀ C A₀ E₀ hB hLK hL hKi
    HS HT a b C₁ C₂ hSq M hW A qi hBase TL hTL G hG hBc hBaseB hPB J Mid H
    hM hδ (show 0≤2*(e:ℝ) by positivity) (show 0≤(Dmax:ℝ) by positivity) hR hMass
    D W hD hS hDw hSw hPrior
  have hCount:Fintype.card (sewnObstacleRegistryIndex Reg.Z)≤Nmax:=by
    simpa only [Nat.card_eq_fintype_card] using Reg.count
  have hC:2*(e:ℝ)+(Dmax:ℝ)≤3*(Dmax:ℝ):=by
    have he':(e:ℝ)≤Dmax:=by exact_mod_cast he
    linarith
  exact actual_verified_record_padding hM hCount le_rfl le_rfl hC Rec

end GeneralMultibrot.ActualALMeasuredSelection
