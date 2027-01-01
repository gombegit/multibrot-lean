/-
Physical record on the actual lagged source, not on an
independently chosen original-plane vertical leaf. One selected
original target rectangle and one transverse family TL determine
the exact completed lifted v, its selected proper middle and
same aligned return core. Earlier prefixes use the double-sewn
continuation, genuine cap embedding and physical registry.
The actual fat/thin/spiral classification of the completed
earlier prefixes and the positive located H4 gap remain the
geometric inputs. No extra measured width assumption.
Source recovery, awaiting kernel revalidation.
-/
module
public import GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
public import GeneralMultibrot.ActualDLArbitraryRetainedRecord
public import GeneralMultibrot.ActualDLPeriodicChartH4
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualDLDoubleSewnEmbedding GeneralMultibrot.ActualDLDoubleSewnPrefixSeed
open GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
open GeneralMultibrot.ActualDLMaximalInitialLift GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLPhysicalSide
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLVerticalMeasure GeneralMultibrot.ActualDLSeriesMetric
open GeneralMultibrot.ActualDLVerifiedRecordGain GeneralMultibrot.ActualDLExactMiddleCore
open GeneralMultibrot.CanonicalActualALCoverPinning
namespace GeneralMultibrot.ActualDLLaggedPhysicalRecord
set_option autoImplicit false
set_option maxHeartbeats 3600000
local notation "Ipar"=>Ioo (0:ℝ) 1

/-- The true positive-time selected proper fine middle of the
same complete lagged leaf; hSplit is its actual compact contact,
not an inferred condition for an independently chosen core. -/
structure LiteralLaggedMiddle {ι κ:Type*}{YS YT:Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}{a:Arc P h}{b:Arc Q k}
    {F:ℂ→ℂ}(C₁:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    {HT:Sys YT N' Q k}(M:MarkedFlower HT b) {v:ℝ→ℂ}(s:ℝ) where
  t:ℝ
  st:s<t
  endLe:t≤1
  split:v s∉YS
  β:ProperIdealPath (h a.e) 0 (h a.e) univ a.J
  middle:∀r∈Ioo (0:I) 1,P a.e (β.path r)=v (s+(r:ℝ)*(t-s))
  cornerLeft:2≤M.lower (C₁.b (β.path 0).re)
  cornerRight:M.lower (C₁.b (β.path 0).re)≤M.R.W-2

/-- Assemble the same actual original rectangle and marked periodic
core with both selected complete and escaping earlier source
prefixes. The only prior input hPrior is physical overflow of the
actual full second-sewn prefix in the earlier original cap. -/
theorem actual_lagged_selected_H4_record {p:ℕ}{V L B:Set ℂ}{K:Fin p→Set ℂ}{i:Fin p}
    {Y' K' B₀:Set ℂ}
    (R:FilledEnd (V\⋃j,K j) (K i))(T:FilledEnd Y' K')(I₀:NestedInclusion R T)
    (C:FilledEnd (R.D\R.H ''(K i∩L)) (R.H ''B))(A₀:FilledEnd (V\L) B)
    (E₀:DoubleEmbedding i R C A₀)
    {ι κ:Type*}{YS YT:Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys YS N P h)(HT:Sys YT N' Q k)(a:Arc P h)(b:Arc Q k)
    {F:ℂ→ℂ}
    (C₁:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    (C₂:MarkedCoverIso (P a.f) (Q b.f) F (h a.f) (k b.f))
    (hSq:∀z∈S (h a.e),b.T (C₁.T z)=C₂.T (a.T z))
    (M:MarkedFlower HT b)(hW:5<M.R.W){q:ℂ→ℂ}
    (A:PrefixSeed (r:=M.R.W-2) (q:=q) (B₀:=B₀) R T I₀ C)
    (qi:InjOn q (Bx (M.R.W-2)))
    (hBase:∀w∈Bx (M.R.W-2),q w=Q b.e (M.R.Φ (w+1)))
    (TL:Set ℝ)(hTL:TL⊆Ioo 0 (M.R.W-2))
    (G:TL→SelectedLaggedPrefix R T I₀ C A)(hG:∀j,(G j).x=(j:ℝ))
    (hPB:∀j,(G j).p∈B)
    (J:∀j,LiteralSecondPrefix (G j))
    (Mid:∀j,LiteralLaggedMiddle (N:=N) (YS:=YS) (v:=(G j).v) C₁ M (G j).s)
    (H:RingCoordinates C.D C.C){M₀ δ U Emax:ℝ}
    (hM:0≤M₀)(hδ:0≤δ)(hU:0≤U)(hE:0≤Emax)(hR:H.h⁻¹≤Emax*M₀)
    (hMass:ENNReal.ofReal ((1-δ)*(M.R.W-2))≤volume TL)
    {n Dmax m:ℕ}(D:Fin n→Set (Curve Ipar ℂ))(W:Set (Curve Ipar ℂ))
    (hD:∀j,SmoothFamilyIn A₀.D (D j))(hS:SmoothFamilyIn A₀.D W)
    (hDw:∀j,width volume (D j)≤ENNReal.ofReal (sideConstant Dmax m*(M₀+1)))
    (hSw:width volume W≤ENNReal.ofReal (U*(M₀+1)))
    (hPrior:∀γ∈smoothProjectedFamily E₀.Gd (fullSource G J),
      ∃η∈W∪⋃j,D j,Subcurve γ η):
    Nonempty (VerifiedRecordData (M.R.W-2) M₀ δ n Dmax m (U+Emax)):=by
  obtain ⟨D',W',hD'w,hW'w,hPrior'⟩:=actual_double_sewn_prior_registry G J hPB A₀ E₀ H hM hU hE hR
    D W hD hS hDw hSw hPrior
  obtain ⟨Ld,Lm,hComm,Li⟩:=actual_periodic_H4_chart HS HT a b C₁ M qi hBase
  obtain ⟨U₀,R₀,S₀,hU₀,Hrect,hCore⟩:=actual_core_physical_rect (show 2<M.R.W by linarith) Ld Li
  have hUY:U₀⊆YS:=by
    rw [hU₀]
    rintro _ ⟨z,hz,rfl⟩
    exact Lm (centralDomain_sub _ hz)
  let Γ:=range (actualPrefix G)
  let G₀:Set (Curve Ipar ℂ):=range fun j:TL=>smoothCurve (G j).v (G j).vd.continuousOn
  have hPriorΓ:∀γ∈Γ,∃η∈W'∪⋃j,D' j,Subcurve γ η:=by
    rintro γ ⟨j,rfl⟩
    exact hPrior' j
  have hH4:∀γ∈G₀,Nonempty (ActualH4SeriesInput M.R.W
      (periodicH4FullChart C₁ M) U₀ Γ γ):=by
    rintro γ ⟨j,rfl⟩
    have hs: (G j).s∈Ipar:=(G j).hs
    have hPrefix:smoothCurve (fun t:ℝ=>(G j).v (0+t*((G j).s-0)))
        (actual_H4_leaf_interval_diff (G j).vd le_rfl hs.1 hs.2.le).continuousOn∈Γ:=by
      have he:EqOn (fun t:ℝ=>(G j).v (0+t*((G j).s-0))) (G j).prefix Ipar:=by
        intro t ht
        exact congrArg (G j).v (by ring)
      rw [smoothCurve_eqOn (hf:=(G j).prefixDiff.continuousOn) he]
      exact ⟨j,rfl⟩
    exact actual_periodic_H4_from_proper_gap HS HT a b C₁ C₂ hSq M hUY (G j).vd
      hs (Mid j).st (Mid j).endLe (Mid j).split Γ hPrefix
      (Mid j).β (Mid j).middle (Mid j).cornerLeft (Mid j).cornerRight
  have hLift:∀γ∈leafFamily A.L.qdiff TL hTL,
      ∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar R.D),
        smoothCurve g gd.continuousOn∈G₀∧
          Subcurve γ (smoothCurve (I₀.G∘g) (I₀.diff.continuousOn.comp gd.continuousOn gm)):=by
    rintro γ ⟨x,hx,hX,rfl⟩
    let j:TL:=⟨x,hx⟩
    let g:ℝ→ℂ:=(G j).v
    have gd:DifferentiableOn ℝ g Ipar:=(G j).vd
    have gm:MapsTo g Ipar R.D:=(G j).vm.mono_left Ioo_subset_Icc_self
    have hE:EqOn (q∘line x) (I₀.G∘g) Ipar:=by
      intro t ht
      have he:=(G j).physical t ht
      rw [hG j] at he
      exact he.symm
    refine ⟨g,gd,gm,⟨j,rfl⟩,?_⟩
    rw [smoothCurve_eqOn (hf:=I₀.diff.continuousOn.comp gd.continuousOn gm) hE]
    exact actual_subcurve_refl _
  exact actual_outer_registry_record_data A.L.qdiff qi TL hTL hMass hδ
    (show 0≤M.R.W-2 by linarith) R.Dopen I₀.diff I₀.regular Hrect G₀ W' D' hLift
    (actual_H4_series_registry_paths hW Ld Hrect hCore W' D' Γ G₀ hPriorΓ hH4) hD'w hW'w

end GeneralMultibrot.ActualDLLaggedPhysicalRecord
