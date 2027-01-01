/-
DL short-depth spiral prior family on the same earlier projected
complete paths. The actual marked contact/ordered free interval
geometry yields finite physical side families; no failed source
prefix is counted here (the genuine double-sewn annular reservoir
charges these separately). Source recovery, unchecked.
-/
module
public import GeneralMultibrot.ActualDLSpiralOriginalRegistry
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLPhysicalSide
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
namespace GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
set_option autoImplicit false
set_option maxHeartbeats 2400000
local notation "Ipar"=>Ioo (0:ℝ) 1

theorem actual_lagged_spiral_prior_registry {U K T V Q:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(hT:IsCompact T)
    (A:RingCoordinates U K)(B:RingCoordinates U T)(C:RingCoordinates V Q)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S B.h))(Jm:MapsTo J (S B.h) (S A.h))
    (Ji:InjOn J (S B.h))(Je:∀z∈S B.h,A.P (J z)=B.P z)
    (JImage:J '' S B.h=S A.h∩(A.P ⁻¹'T)ᶜ)
    (hTop:∀r∈Ioo 0 A.h,∃δ>0,∀z∈S B.h,B.h-δ<z.im → r<(J z).im)
    (hRegions:∀z∈T\K,∃D:PhysicalAttachment T K (U\K),z∈D.B)
    {f:ℂ→ℂ}{D Dmax m:ℕ}(hD:0<D)(hDs:(D:ℝ)≤2^m)(R:ActualWaveReturnCover B C f D)
    {u v M:ℝ}(huv:u<v)(hM:0≤M)(H:TargetSideWave C.h u v M Dmax m)
    (Γ:Set (Curve Ipar ℂ))
    (hGeometry:∀γ∈Γ,Nonempty (SpiralPrefixSelection A B C RA J R u v γ)):
    ∃(Side:Fin D→Set (Curve Ipar ℂ)),
      (∀i,SmoothFamilyIn U (Side i))∧
      (∀i,width volume (Side i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))∧
      ∀γ∈Γ,∃δ∈⋃i,Side i,Subcurve γ δ:=by
  let G:Fin D→Set (Curve Ipar ℂ):=fun i=>fixedSideRegistry
    (B.chart.af.diff.comp R.Rd R.Rm) u v m D i
  refine ⟨G,actual_fixed_side_registry_smooth B C R,actual_spiral_registry_bound B C hD R hM H,?_⟩
  intro γ hγ
  obtain ⟨W⟩:=hGeometry γ hγ
  obtain ⟨i,δ,hδ,hSub⟩:=actual_spiral_prefix_registry hU hK hT A B C RA RB
    Jd Jm Ji Je JImage hTop W.ac W.mono W.back W.free hRegions W.gc W.gd W.gm W.simple
    W.Γc W.physical W.beginPt W.end' W.first W.last W.order hD hDs R huv W.cal
  exact ⟨δ,mem_iUnion.2 ⟨i,hδ⟩,W.curve.symm ▸ hSub⟩

end GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
