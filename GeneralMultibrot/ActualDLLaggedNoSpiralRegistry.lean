/-
DL long-depth no-spiral original prior registry for the actual
complete second-sewn source family. The verified original
fat/thin geometry applies to the exact earlier projected path,
not to arbitrary truncations or a different marked continuation.
The remaining contact input is a physical terminal mark in every
designated true sector closure; both actual sewn endpoint
coordinates are derived. Source recovery, pending kernel check.
-/
module
public import GeneralMultibrot.ActualDLDoubleSewnCompleteEndpoints
public import GeneralMultibrot.ActualDLPhysicalRegistryCohort
public import GeneralMultibrot.ActualDLTrueOtherIslandBudgetedRegistry
@[expose] public section
noncomputable section
open Set Function Topology Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualDLDoubleSewnEmbedding GeneralMultibrot.ActualDLDoubleSewnPrefixSeed
open GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLPhysicalSide
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLSewnFatPrefixGeometry
open GeneralMultibrot.ActualDLPreimageAttachment
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
namespace GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "Ipar"=>Ioo (0:ℝ) 1

theorem actual_lagged_no_spiral_prior_registry
    {d p:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {V L B:Set ℂ}{K:Fin p→Set ℂ}{i:Fin p}(hB:B⊆K i∩L)
    {r:ℝ}{q:ℂ→ℂ}{Y' K' B₀:Set ℂ}
    {R:FilledEnd (V\⋃j,K j) (K i)}{T:FilledEnd Y' K'}{I₀:NestedInclusion R T}
    {C:FilledEnd (R.D\R.H ''(K i∩L)) (R.H ''B)}
    {A:PrefixSeed (r:=r) (q:=q) (B₀:=B₀) R T I₀ C}
    {κ:Type*}(P:κ→SelectedLaggedPrefix R T I₀ C A)(F:∀j,LiteralSecondPrefix (P j))
    (A₀:FilledEnd (V\L) B)(E:DoubleEmbedding i R C A₀)
    (qi:InjOn q (Bx r))(hPB:∀j,(P j).p∈B)
    {Tf Bbase:Set ℂ}(hTf:IsCompact Tf)(hTfc:IsPreconnected Tf)
    (hTg:Tf⊆filledJuliaSet d c)(hTfB:Tf⊆B)
    (Gf:FiniteFatPrefixGeometry hd c Tf Bbase)
    {M:ℝ}{Dmax m:ℕ}(hM:0≤M){ι ν:Type}[Fintype ι][Finite ν]
    (Z:ι→SewnStandardObstacleData A₀.D M Dmax m)(Fa:Fin 4→ι)
    (hZK:∀i,(Z (Fa i)).K=A₀.H ''Gf.C (Gf.t i))(hZT:∀i,(Z (Fa i)).T=A₀.H ''Tf)
    (J:ν→Set ℂ)(hJ:∀j,IsClosed (J j))(hDis:Pairwise fun i j=>Disjoint (J i) (J j))
    (thin:Fin 2→ν)(hThin:thin 0≠thin 1){D:ℕ}
    (hW₀:width volume (actualOtherIslandFamily A₀.D J (thin 0))≤ENNReal.ofReal ((D:ℝ)*M))
    (hW₁:width volume (actualOtherIslandFamily A₀.D J (thin 1))≤ENNReal.ofReal ((D:ℝ)*M))
    (Gn:∀j:Fin 2,SewnThinNeighborRegistryData Z Fa (J (thin j)))
    (hBase:∀j,(P j).p∈Bbase)
    (hEnd:∀j,Full P F j→∃y∈Tf,(P j).v (P j).s=R.H y∧∀i,y∈closure (Gf.V i).reg):
    ∃(Side:Fin (Fintype.card (sewnObstacleRegistryIndex Z))→Set (Curve Ipar ℂ))(Cross:Set (Curve Ipar ℂ)),
      (∀i,SmoothFamilyIn A₀.D (Side i))∧SmoothFamilyIn A₀.D Cross∧
      (∀i,width volume (Side i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))∧
      width volume Cross≤ENNReal.ofReal (2*(D:ℝ)*(M+1))∧
      ∀γ∈smoothProjectedFamily E.Gd (fullSource P F),∃δ∈Cross∪⋃i,Side i,Subcurve γ δ:=by
  let Γ:=smoothProjectedFamily E.Gd (fullSource P F)
  have hComplete:∀γ∈Γ,∃W:PhysicalPrefix A₀.D γ,SewnFatThinContactsWhenMissed Z Fa J thin W:=by
    intro γ hγ
    obtain ⟨j,hFull,W,h0,h1,hW,hProj⟩:=
      actual_second_completed_original_family P F A₀ E qi hPB hγ
    obtain ⟨y,hy,hY,hWindow⟩:=hEnd j hFull
    have hEnd':W.g 1=A₀.H y:=h1.trans (actual_second_prefix_terminal_cap P F A₀ E hB j hFull (hTfB hy) hY)
    have hFat:=actual_sewn_finite_fat_prefix_missed_contacts hc A₀ hTf hTfc hTg hTfB Gf Z Fa hZK hZT
      W (hBase j) hy h0 hEnd' hWindow
    exact ⟨W,⟨hFat,fun j h=>(Gn j).actual_thin_petal_from_hits W h⟩⟩
  obtain ⟨Side,Cross,hSide,hCross,hSidew,hCrossw,hPrior⟩:=
    actual_sewn_true_fat_thin_prefix_registry_smooth_when_missed hM Z Fa J hJ hDis thin hThin hW₀ hW₁ Γ hComplete
  exact ⟨Side,Cross,hSide,hCross,hSidew,hCrossw.trans
    (ENNReal.ofReal_le_ofReal (by nlinarith [show 0≤(D:ℝ) by positivity])),hPrior⟩

end GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
