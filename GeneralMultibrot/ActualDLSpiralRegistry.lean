/-
Spiral case: the actual completed prefix has one old ideal lower
mark and/or true attached physical endpoint. A genuine free side
lies between the actual two real marks. The same selected smooth
arc returns over one fixed target side and its integer deck is
reduced to one of finitely many true local sheet classes.
-/
module
public import GeneralMultibrot.ActualDLOrientedMixedSide
public import GeneralMultibrot.ActualDLStandardSideRegistry
public import GeneralMultibrot.ActualDLObstacleRegistry

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDLOrderedStrip
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLWaveArcAssembly
open GeneralMultibrot.ActualDLPhysicalSide
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1200000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- The literal mixed selected side returns over the true target
interval and yields a subcurve in its fixed deck-residue registry. -/
theorem actual_mixed_selected_side_registry {U K T V Q:Set ℂ}
    {A:RingCoordinates U K}{B:RingCoordinates U T}{C:RingCoordinates V Q}
    {b:ℝ→ℝ}{a c:ℝ}{γ:Curve Ipar ℂ}(W:OrientedMixedSideWitness A B b a c γ)
    {f:ℂ→ℂ}{D m:ℕ}(hD:0<D)(hDs:(D:ℝ)≤2^m)(R:ActualWaveReturnCover B C f D)
    {u v:ℝ}(huv:u<v){j:ℤ}
    (hCal:∀z∈Ioo u v,∃w∈Ioo a c,R.ν (b w)=z+(j:ℝ)):
    ∃i:Fin D,∃δ∈fixedSideRegistry (B.chart.af.diff.comp R.Rd R.Rm) u v m D i,
      Subcurve γ δ:=by
  obtain ⟨δ,hSub,⟨L⟩⟩:=actual_return_arc_lift_from_crossing W.gd W.gm W.simple W.arc
    hD hDs R.Fd R.Rd R.Fm R.Rm R.FR R.RF R.Fp R.νm R.νL huv hCal
  obtain ⟨Pdiff,_,Pdeck,_⟩:=actual_return_projection_deck B hD R.Fd R.Rd R.Fm R.Rm R.FR R.RF R.Fp
  obtain ⟨i,hi⟩:=actual_arc_lift_deck_residue Pdiff hD Pdeck L
  exact ⟨i,δ,hi,actual_subcurve_chain W.sub hSub⟩

/-- The actual scalar spiral order is used only to identify the
side between the two genuine real contact marks. The entire
geometric selection and physical subcurve are constructed. -/
theorem actual_spiral_prefix_registry {U K T V Q:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(hT:IsCompact T)
    (A:RingCoordinates U K)(B:RingCoordinates U T)(C:RingCoordinates V Q)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S B.h))(Jm:MapsTo J (S B.h) (S A.h))
    (Ji:InjOn J (S B.h))(Je:∀z∈S B.h,A.P (J z)=B.P z)
    (JImage:J '' S B.h=S A.h∩(A.P ⁻¹'T)ᶜ)
    (hTop:∀r∈Ioo 0 A.h,∃ δ > 0,∀z∈S B.h,B.h - δ < z.im → r < (J z).im)
    {a c:ℝ}(hac:a<c){b:ℝ→ℝ}(bMono:StrictMonoOn b (Ioo a c))
    (bLim:∀x∈Ioo a c,Tendsto J (𝓝[S B.h] (b x:ℂ)) (𝓝 (x:ℂ)))
    (hFree:∀x∈Ioo a c,RA.axisPhase x∉closure (A.theta '' (T\K)))
    (hRegions:∀z∈T\K,∃D:PhysicalAttachment T K (U\K),z∈D.B)
    {g Γ:ℝ→ℂ}(gc:Continuous g)(gd:DifferentiableOn ℝ g Ipar)
    (gm:MapsTo g Ipar (S A.h))(gi:InjOn (A.P∘g) Ipar)
    (Γc:Continuous Γ)(hΓ:∀t∈Ipar,Γ t=A.P (g t))(hΓ0:Γ 0∈T)(hΓ1:Γ 1∈T)
    {x y:ℝ}(hx:MixedContactLabel (T:=T) A RA x (g 0))(hy:MixedContactLabel (T:=T) A RA y (g 1))
    (hSide:(x≤a∧c≤y)∨(y≤a∧c≤x))
    {f:ℂ→ℂ}{D m:ℕ}(hD:0<D)(hDs:(D:ℝ)≤2^m)(R:ActualWaveReturnCover B C f D)
    {u v:ℝ}(huv:u<v){j:ℤ}
    (hCal:∀z∈Ioo u v,∃w∈Ioo a c,R.ν (b w)=z+(j:ℝ)):
    ∃i:Fin D,∃δ∈fixedSideRegistry (B.chart.af.diff.comp R.Rd R.Rm) u v m D i,
      Subcurve (smoothCurve (A.P∘g) (A.chart.af.diff.continuousOn.comp gd.continuousOn gm)) δ:=by
  obtain ⟨W⟩:=actual_oriented_mixed_side hU hK hT A B RA RB Jd Jm Ji Je JImage hTop hac bMono bLim
    hFree hRegions gc gd gm gi Γc hΓ hΓ0 hΓ1 hx hy hSide
  exact actual_mixed_selected_side_registry W hD hDs R huv hCal

/-- Every finite fixed target-side spiral registry member has the
actual side width bound on that same genuine marked rectangle. -/
theorem actual_spiral_registry_bound {U T V Q:Set ℂ}
    (B:RingCoordinates U T)(C:RingCoordinates V Q)
    {f:ℂ→ℂ}{D Dmax m:ℕ}(hD:0<D)(R:ActualWaveReturnCover B C f D)
    {u v M:ℝ}(hM:0≤M)(H:TargetSideWave C.h u v M Dmax m)(i:Fin D):
    width volume (fixedSideRegistry (B.chart.af.diff.comp R.Rd R.Rm) u v m D i)≤
      ENNReal.ofReal (sideConstant Dmax m*(M+1)):=by
  obtain ⟨Pd,Pn,_,_⟩:=actual_return_projection_deck B hD R.Fd R.Rd R.Fm R.Rm R.FR R.RF R.Fp
  exact H.registry_width hM Pd Pn i

end GeneralMultibrot.ActualDLRealAttachment
