/-
A single actual fat or thin inverse-petal obstacle, with its genuine
one-hole physical ring coordinates and marked return. Its registry
contains all finite target-side/deck classes. The width theorem is
derived from actual checked wave bounds, not a width field.
-/
module
public import GeneralMultibrot.ActualDLStandardSideRegistry
public import GeneralMultibrot.ActualDLStandardPhysicalSector
public import GeneralMultibrot.ActualDLAffinePrefixSlice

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

/-- Actual target side rectangle with the already proved Theorem B
numerical consequence on that rectangle. Degenerate full turn
uses the true point-width zero instead. -/
inductive TargetSideWave (h u v M:ℝ)(Dmax m:ℕ) : Prop where
  | proper {W:ℝ}{Q q:ℂ→ℂ}{X Y:ℝ→ℝ}(H:WaveRect h u v W Q q X Y)
      (gain:W≤2*(Dmax:ℝ)*M+24*(m:ℝ)+52):TargetSideWave h u v M Dmax m
  | fullTurn (eq:v=u+1):TargetSideWave h u v M Dmax m

theorem TargetSideWave.registry_width {h u v M:ℝ}{D Dmax m:ℕ}
    (H:TargetSideWave h u v M Dmax m)(hM:0≤M)
    {P:ℂ→ℂ}(Pd:DifferentiableOn ℂ P (S h))(Pn:∀z∈S h,deriv P z≠0)(i:Fin D):
    width volume (fixedSideRegistry Pd u v m D i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)):=by
  cases H with
  | proper H gain=>exact actual_fixed_side_registry_budget H hM gain Pd Pn i
  | fullTurn he=>
    subst v
    have hW:=actual_full_turn_arc_lift_side_width (shiftProj_diff Pd (i.val:ℤ))
      (shiftProj_ne Pd Pn (i.val:ℤ)) m (fixedSideRegistry Pd u (u+1) m D i) (fun _ h=>h)
    have hNum:6*(m:ℝ)≤sideConstant Dmax m*(M+1):=by
      unfold sideConstant
      nlinarith [show 0≤(m:ℝ) by positivity,show 0≤(Dmax:ℝ) by positivity,
        show 0≤(m:ℝ)*M by positivity,show 0≤(Dmax:ℝ)*M by positivity]
    refine hW.trans ?_
    rw [show (6:ℝ≥0∞)*(m:ℝ≥0∞)=ENNReal.ofReal (6*(m:ℝ)) by
      rw [ENNReal.ofReal_mul (by norm_num:0≤(6:ℝ)),ENNReal.ofReal_natCast];norm_num]
    exact ENNReal.ofReal_le_ofReal hNum

/-- Real physical standard obstacle data. Calibration is an exact
interval return identity, not a metric width or a selected subarc
hypothesis. It quantifies all actual transition selections; their
values agree by the checked backward-mark uniqueness. -/
structure StandardObstacleData {d:ℕ}(hd:2≤d)(c:ℂ)(U:Set ℂ)(M:ℝ)(Dmax m:ℕ) where
  K:Set ℂ
  T:Set ℂ
  V:Set ℂ
  Q:Set ℂ
  uOpen:IsOpen U
  kCompact:IsCompact K
  tCompact:IsCompact T
  tU:T⊆U
  kT:K⊆T
  tFilled:T⊆filledJuliaSet d c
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

namespace StandardObstacleData
variable {d:ℕ}{hd:2≤d}{c:ℂ}{U:Set ℂ}{M:ℝ}{Dmax m:ℕ}
variable (Z:StandardObstacleData hd c U M Dmax m)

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
  pT:p∈Z.T
  qT:q∈Z.T
  L:RaySector hd c
  R':RaySector hd c
  lMark:L.x∈Z.K
  rMark:R'.x∈Z.K
  distinct:L.x≠R'.x
  lDis:Disjoint Z.K L.reg
  rDis:Disjoint Z.K R'.reg
  lClose:closure L.reg∩Z.K={L.x}
  rClose:closure R'.reg∩Z.K={R'.x}
  pSide:p∈L.reg
  qSide:q∈R'.reg

/-- Actual smooth prefix with such endpoint positions and no hit
of this petal between them contains a literal physical curve
in the fixed finite registry. -/
theorem select (hc:c∈multibrotSet d){g:ℝ→ℂ}(gc:Continuous g)(gd:DifferentiableOn ℝ g Ipar)
    (gm:MapsTo g Ipar U)(gi:InjOn g Ipar){a b:ℝ}
    (ha:a∈Icc 0 1)(hb:b∈Icc 0 1)(hne:a≠b)
    (E:Z.Endpoints (g a) (g b))
    (hAvoid:∀t∈Ioo (min a b) (max a b),g t∉Z.K):
    ∃i:Z.RegistryIndex,∃δ∈Z.family i,Subcurve (smoothCurve g gd.continuousOn) δ:=by
  rcases E with ⟨hp,hq,L,R',hl,hr,hne',hDL,hDR,hCL,hCR,hpL,hqR⟩
  obtain ⟨W⟩:=actual_standard_side_from_prefix_hits hc Z.uOpen Z.kCompact Z.tCompact Z.tU Z.kT Z.tFilled
    Z.A Z.B Z.RA Z.RB Z.Jd Z.Jm Z.Ji Z.Je Z.JImage Z.JTop Z.regions
    Z.sourceR Z.sourceOrder Z.sourcePeriod Z.sourceCover Z.sourceComplete
    L R' hl hr hne' hDL hDR hCL hCR gc gd gm gi ha hb hne hp hq hpL hqR hAvoid
  have hCal:=Z.calibrate W.i W.n W.b W.mono W.back
  obtain ⟨l,i,δ,hδ,hSub⟩:=actual_standard_selected_side_registry W Z.dPos Z.dyadic Z.R Z.u Z.v
    Z.targetOrder hCal
  exact ⟨(l,i),δ,hδ,hSub⟩

end StandardObstacleData
end GeneralMultibrot.ActualDLRealAttachment
