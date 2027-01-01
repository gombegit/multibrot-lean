/-
Actual original-plane spiral-prefix registry. The geometric input
is the genuine completed old-strip lift, real contact marks, free
side between them, and actual full return calibration. The selected
physical side arc, finite deck residue, projection to original
plane and failed-lift cost are all derived.
-/
module
public import GeneralMultibrot.ActualDLTruncatedOriginalRegistry
public import GeneralMultibrot.ActualDLSpiralRegistry
public import GeneralMultibrot.ActualDLRecordPadding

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

/-- A complete actual lifted old-strip spiral prefix. Its selected
free interval and return calibration are geometric facts; no
selected subcurve or metric bound is a field. -/
structure SpiralPrefixSelection {U K T V Q:Set ℂ}
    (A:RingCoordinates U K)(B:RingCoordinates U T)(C:RingCoordinates V Q)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(J:ℂ→ℂ)
    {f:ℂ→ℂ}{D:ℕ}(R:ActualWaveReturnCover B C f D)(u v:ℝ)
    (γ:Curve Ipar ℂ) where
  g:ℝ→ℂ
  gc:Continuous g
  gd:DifferentiableOn ℝ g Ipar
  gm:MapsTo g Ipar (S A.h)
  simple:InjOn (A.P∘g) Ipar
  curve:γ=smoothCurve (A.P∘g) (A.chart.af.diff.continuousOn.comp gd.continuousOn gm)
  Γ:ℝ→ℂ
  Γc:Continuous Γ
  physical:∀t∈Ipar,Γ t=A.P (g t)
  beginPt:Γ 0∈T
  end':Γ 1∈T
  a:ℝ
  c:ℝ
  ac:a<c
  b:ℝ→ℝ
  mono:StrictMonoOn b (Ioo a c)
  back:∀x∈Ioo a c,Tendsto J (𝓝[S B.h] (b x:ℂ)) (𝓝 (x:ℂ))
  free:∀x∈Ioo a c,RA.axisPhase x∉closure (A.theta '' (T\K))
  x:ℝ
  y:ℝ
  first:MixedContactLabel (T:=T) A RA x (g 0)
  last:MixedContactLabel (T:=T) A RA y (g 1)
  order:(x≤a∧c≤y)∨(y≤a∧c≤x)
  j:ℤ
  cal:∀z∈Ioo u v,∃w∈Ioo a c,R.ν (b w)=z+(j:ℝ)

/-- Fixed side registry has actual smooth representatives in the
physical source domain for subsequent holomorphic projection. -/
theorem actual_fixed_side_registry_smooth {U T V Q:Set ℂ}
    (B:RingCoordinates U T)(C:RingCoordinates V Q)
    {f:ℂ→ℂ}{D m:ℕ}(R:ActualWaveReturnCover B C f D){u v:ℝ}(i:Fin D):
    SmoothFamilyIn U (fixedSideRegistry (B.chart.af.diff.comp R.Rd R.Rm) u v m D i):=by
  intro γ hγ
  change Nonempty (ArcLift (shiftProj_diff (B.chart.af.diff.comp R.Rd R.Rm) (i.val:ℤ)) u v m γ) at hγ
  obtain ⟨L⟩:=hγ
  let P:=shiftProj (B.P∘R.R) (i.val:ℤ)
  let g:ℝ→ℂ:=fun t=>P (ArcLift.g L t)
  have Pd:=shiftProj_diff (B.chart.af.diff.comp R.Rd R.Rm) (i.val:ℤ)
  have gd:DifferentiableOn ℝ g Ipar:=(Pd.restrictScalars ℝ).comp L.gd L.gm
  have gm:MapsTo g Ipar U:=by
    intro t ht
    have hz:=CanonicalIdeal.add_mem (L.gm ht) (i.val:ℤ)
    exact (B.chart.af.maps (R.Rm hz)).1
  exact ⟨g,gd,gm,L.eq_curve⟩

/-- True spiral source-prefix selected side registry from actual
geometric data, followed by exact original-plane projection and
the previous-level failed lift annular loss. -/
theorem actual_original_spiral_prefix_registry {B₀:ℝ}{q₀ f₀:ℂ→ℂ}{U K T V Q:Set ℂ}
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
    {u v M:ℝ}(huv:u<v)(hM:0≤M)(hA:A.h⁻¹≤M)(H:TargetSideWave C.h u v M Dmax m)
    (hGeometry:∀γ∈completePrefixSourceFamily L K,Nonempty (SpiralPrefixSelection A B C RA J R u v γ))
    (Γ:Set (Curve Ipar ℂ))(hΓ:Γ⊆failedPrefixFamily L K∪completePrefixFamily L K):
    ∃(A':Fin D→Set (Curve Ipar ℂ))(C':Set (Curve Ipar ℂ)),
      (∀i,width volume (A' i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))∧
      width volume C'≤ENNReal.ofReal (1*(M+1))∧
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
  have hPrior:∀γ∈completePrefixSourceFamily L K,∃δ∈E∪⋃i,G i,Subcurve γ δ:=by
    intro γ hγ
    obtain ⟨W⟩:=hGeometry γ hγ
    obtain ⟨i,δ,hδ,hSub⟩:=actual_spiral_prefix_registry L.Dopen hK hT A B C RA RB
      Jd Jm Ji Je JImage hTop W.ac W.mono W.back W.free hRegions W.gc W.gd W.gm W.simple
      W.Γc W.physical W.beginPt W.end' W.first W.last W.order hD hDs R huv W.cal
    exact ⟨δ,Or.inr (mem_iUnion.2 ⟨i,hδ⟩),W.curve.symm ▸ hSub⟩
  simpa only [zero_add] using actual_original_prefix_registry_from_full_lifts L hUc hK hKU A hM
    (show (0:ℝ)≤0 by norm_num) hA G hES hGS hGW hEW hPrior Γ hΓ

end GeneralMultibrot.ActualDLRealAttachment
