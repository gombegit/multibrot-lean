/-
Actual original-plane spiral-prefix registry. The geometric input
is the genuine completed old-strip lift, real contact marks, free
side between them, and actual full return calibration. The selected
physical side arc, finite deck residue, projection to original
plane and failed-lift cost are all derived.
-/
module
public import GeneralMultibrot.ActualDLSelectedCaseRegistries
public import GeneralMultibrot.ActualDLSelectedPrefixBudgetedRegistry
public import GeneralMultibrot.ActualDLSelectedPrefixRegistry
public import GeneralMultibrot.ActualDLFatThinMissedRegistry
public import GeneralMultibrot.ActualDLSpiralOriginalRegistry

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLWaveArcAssembly
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLPhysicalSide
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1800000
local notation "Ipar" => Ioo (0:ℝ) 1

theorem actual_selected_spiral_prefix_registry_budgeted {B₀:ℝ}{q₀ f₀:ℂ→ℂ}{U K T V Q:Set ℂ}
    (L:MarkedInitialLift B₀ q₀ f₀ U)(hUc:IsCompact (closure U))
    (hK:IsCompact K)(hKU:K⊆U)(hT:IsCompact T)
    (A:RingCoordinates U K)(B:RingCoordinates U T)(C:RingCoordinates V Q)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S B.h))(Jm:MapsTo J (S B.h) (S A.h))
    (Ji:InjOn J (S B.h))(Je:∀z∈S B.h,A.P (J z)=B.P z)
    (JImage:J '' S B.h=S A.h∩(A.P ⁻¹'T)ᶜ)
    (hTop:∀r∈Ioo 0 A.h,∃ δ > 0,∀z∈S B.h,B.h - δ < z.im → r < (J z).im)
    (hRegions:∀z∈T\K,∃D:PhysicalAttachment T K (U\K),z∈D.B)
    {f:ℂ→ℂ}{D Dmax m:ℕ}(hD:0<D)(hDs:(D:ℝ)≤2^m)(R:ActualWaveReturnCover B C f D)
    {u v M:ℝ}(huv:u<v)(hM:0≤M){Emax:ℝ}(hE:0≤Emax)(hA:A.h⁻¹≤Emax*M)(H:TargetSideWave C.h u v M Dmax m)
    (Γ:Set (Curve Ipar ℂ))(hΓ:Γ⊆failedPrefixFamily L K∪completePrefixFamily L K)
    (hGeometry:∀γ∈selectedCompletePrefixSourceFamily L K Γ,Nonempty (SpiralPrefixSelection A B C RA J R u v γ))
:
    ∃(A':Fin D→Set (Curve Ipar ℂ))(C':Set (Curve Ipar ℂ)),
      (∀i,width volume (A' i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))∧
      width volume C'≤ENNReal.ofReal (Emax*(M+1))∧
      ∀γ∈Γ,∃δ∈C'∪⋃i,A' i,Subcurve γ δ:=by
  let G:Fin D→Set (Curve Ipar ℂ):=fun i=>fixedSideRegistry
    (B.chart.af.diff.comp R.Rd R.Rm) u v m D i
  let E:Set (Curve Ipar ℂ):=∅
  have hGS:∀i,SmoothFamilyIn U (G i):=actual_fixed_side_registry_smooth B C R
  have hES:SmoothFamilyIn U E:=by simp [SmoothFamilyIn,E]
  have hGW:∀i,width volume (G i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)):=
    actual_spiral_registry_bound B C hD R hM H
  have hEW:width volume E≤ENNReal.ofReal (0*(M+1)):=by
    simpa [E,actual_empty_physical_curve_width]
  have hPrior:∀γ∈selectedCompletePrefixSourceFamily L K Γ,∃δ∈E∪⋃i,G i,Subcurve γ δ:=by
    intro γ hγ
    obtain ⟨W⟩:=hGeometry γ hγ
    obtain ⟨i,δ,hδ,hSub⟩:=actual_spiral_prefix_registry L.Dopen hK hT A B C RA RB
      Jd Jm Ji Je JImage hTop W.ac W.mono W.back W.free hRegions W.gc W.gd W.gm W.simple
      W.Γc W.physical W.beginPt W.end' W.first W.last W.order hD hDs R huv W.cal
    exact ⟨δ,Or.inr (mem_iUnion.2 ⟨i,hδ⟩),W.curve.symm ▸ hSub⟩
  simpa only [zero_add] using actual_selected_original_prefix_registry_budgeted L hUc hK hKU A hM
    (show (0:ℝ)≤0 by norm_num) hE hA G hES hGS hGW hEW Γ hΓ hPrior


end GeneralMultibrot.ActualDLRealAttachment
