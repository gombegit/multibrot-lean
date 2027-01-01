/-
A single actual fat or thin inverse-petal obstacle, with its genuine
one-hole physical ring coordinates and marked return. Its registry
contains all finite target-side/deck classes. The width theorem is
derived from actual checked wave bounds, not a width field.
-/
module
public import GeneralMultibrot.ActualDLObstacleRegistry
public import GeneralMultibrot.ActualDLSewnStandardSide

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDLOrderedStrip
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLWaveArcAssembly
open GeneralMultibrot.ActualDLPhysicalSide
open GeneralMultibrot.ActualDLMaximalPruning
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1500000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Real physical standard obstacle data. Calibration is an exact
interval return identity, not a metric width or a selected subarc
hypothesis. It quantifies all actual transition selections; their
values agree by the checked backward-mark uniqueness. -/
structure SewnStandardObstacleData (U:Set ℂ)(M:ℝ)(Dmax m:ℕ) where
  K:Set ℂ
  T:Set ℂ
  V:Set ℂ
  Q:Set ℂ
  uOpen:IsOpen U
  kCompact:IsCompact K
  tCompact:IsCompact T
  tU:T⊆U
  kT:K⊆T
  A:RingCoordinates U K
  B:RingCoordinates U T
  C:RingCoordinates V Q
  RA:ReflectedOrdinaryEnd A.theta A.P A.h
  RB:ReflectedOrdinaryEnd B.theta B.P B.h
  J:ℂ→ℂ
  Jd:DifferentiableOn ℂ J (S B.h)
  Jm:MapsTo J (S B.h) (S A.h)
  Ji:InjOn J (S B.h)
  Je:∀z∈S B.h,A.P (J z)=B.P z
  JImage:J '' S B.h=S A.h∩(A.P ⁻¹'T)ᶜ
  JTop:∀r∈Ioo 0 A.h,∃ δ > 0,∀z∈S B.h,B.h - δ < z.im → r < (J z).im
  regions:∀z∈T\K,∃D:PhysicalAttachment T K (U\K),z∈D.B
  marks:Set ℂ
  sourceN:ℕ
  sourceR:ℕ→ℝ
  sourceOrder:∀i<sourceN,sourceR i<sourceR (i+1)
  sourcePeriod:sourceR sourceN=sourceR 0+1
  sourceCover:∀x:ℝ,RA.axisPhase x∈marks↔∃i:Fin sourceN,∃n:ℤ,x=sourceR i+n
  sourceComplete:∀q∈closure (A.theta '' (T\K)),‖q‖=1→q∈marks
  f:ℂ→ℂ
  D:ℕ
  dPos:0<D
  dLe:D≤Dmax
  dyadic:(D:ℝ)≤2^m
  R:ActualWaveReturnCover B C f D
  targetN:ℕ
  u:Fin targetN→ℝ
  v:Fin targetN→ℝ
  targetOrder:∀i,u i<v i
  calibrate:∀(i:Fin sourceN)(n:ℤ)(b:ℝ→ℝ),
    StrictMonoOn b (Ioo (sourceR i+n) (sourceR (i+1)+n))→
    (∀x∈Ioo (sourceR i+n) (sourceR (i+1)+n),Tendsto J (𝓝[S B.h] (b x:ℂ)) (𝓝 (x:ℂ)))→
    ∃ℓ:Fin targetN,∃j:ℤ,∀z∈Ioo (u ℓ) (v ℓ),
      ∃w∈Ioo (sourceR i+n) (sourceR (i+1)+n),R.ν (b w)=z+(j:ℝ)
  waves:∀ℓ,TargetSideWave C.h (u ℓ) (v ℓ) M Dmax m

namespace SewnStandardObstacleData
variable {U:Set ℂ}{M:ℝ}{Dmax m:ℕ}
variable (Z:SewnStandardObstacleData U M Dmax m)

abbrev RegistryIndex:=Fin Z.targetN × Fin Z.D

def family(i:Z.RegistryIndex):Set (Curve Ipar ℂ):=
  fixedSideRegistry (Z.B.chart.af.diff.comp Z.R.Rd Z.R.Rm) (Z.u i.1) (Z.v i.1) m Z.D i.2

/-- Actual registry width on each physical target-side/deck class. -/
theorem family_bound (hM:0≤M)(i:Z.RegistryIndex):
    width volume (Z.family i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)):=by
  obtain ⟨Pd,Pn,_,_⟩:=actual_return_projection_deck Z.B Z.dPos Z.R.Fd Z.R.Rd Z.R.Fm Z.R.Rm
    Z.R.FR Z.R.RF Z.R.Fp
  exact (Z.waves i.1).registry_width hM Pd Pn i.2

/-- Geometric hit endpoints on two distinct genuine physical
outside attachment sectors of this obstacle. No curve metric. -/
structure Endpoints (p q:ℂ) where
  pT:p∈Z.T\Z.K
  qT:q∈Z.T\Z.K
  distinct:∀D E:LiftedAttachment Z.T Z.K (U\Z.K) Z.A.theta Z.A.P Z.A.h Z.RA,
    (p∈D.sector.B) → (q∈E.sector.B) → Z.RA.axisPhase D.mark≠Z.RA.axisPhase E.mark

/-- Actual smooth prefix with such endpoint positions and no hit
of this petal between them contains a literal physical curve
in the fixed finite registry. -/
theorem select {g:ℝ→ℂ}(gc:Continuous g)(gd:DifferentiableOn ℝ g Ipar)
    (gm:MapsTo g Ipar U)(gi:InjOn g Ipar){a b:ℝ}
    (ha:a∈Icc 0 1)(hb:b∈Icc 0 1)(hne:a≠b)
    (E:Z.Endpoints (g a) (g b))
    (hAvoid:∀t∈Ioo (min a b) (max a b),g t∉Z.K):
    ∃i:Z.RegistryIndex,∃δ∈Z.family i,Subcurve (smoothCurve g gd.continuousOn) δ:=by
  rcases E with ⟨hp,hq,hDistinct⟩
  obtain ⟨W⟩:=actual_standard_side_from_marked_prefix_hits Z.uOpen Z.kCompact Z.tCompact Z.tU Z.kT
    Z.A Z.B Z.RA Z.RB Z.Jd Z.Jm Z.Ji Z.Je Z.JImage Z.JTop Z.regions
    Z.sourceR Z.sourceOrder Z.sourcePeriod Z.sourceCover Z.sourceComplete
    gc gd gm gi ha hb hne hp hq hDistinct hAvoid
  have hCal:=Z.calibrate W.i W.n W.b W.mono W.back
  obtain ⟨l,i,δ,hδ,hSub⟩:=actual_standard_selected_side_registry W Z.dPos Z.dyadic Z.R Z.u Z.v
    Z.targetOrder hCal
  exact ⟨(l,i),δ,hδ,hSub⟩

end SewnStandardObstacleData
end GeneralMultibrot.ActualDLRealAttachment
