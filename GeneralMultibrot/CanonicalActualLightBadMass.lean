/-
Private general-degree Multibrot AL5.4 and 8.1. True bad canonical
leaves contain actual lifted physical light pieces at one of
finitely many marked fine sides and times. Actual W4 for the
forward polynomial-cover sheet count and actual W3 for the
nonproper inclusion give the precise transverse mass sum.
No separate measurability of selected bad leaves and no finite
global inclusion sheet-count are assumed.
-/
module
public import GeneralMultibrot.CanonicalActualMeasuredBadLeafWidth
public import GeneralMultibrot.CanonicalActualLightSideWidth

@[expose] public section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalActualMeasuredBadLeafWidth
open GeneralMultibrot.PhysicalHolomorphicWidth GeneralMultibrot.HolomorphicImmersionArea
open GeneralMultibrot.RectangularTrimming (actual_holomorphic_local_inj smoothCurve)
open GeneralMultibrot.ParametricWidth
noncomputable section
namespace GeneralMultibrot.CanonicalActualLightBadMass
set_option maxHeartbeats 2200000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Genuine actual family-level bad transverse mass. Each actual
bad leaf overflows the projected lift of a true piece in a fine
side family Γ_i. Each Γ_i under its complete forward local map
is an actual light-width family. The inclusion ι need not be
proper or have finite fibers. -/
theorem actual_light_bad_leaf_mass {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{m M:ℕ}{a:Fin m→Arc P h}
    (D:MeasuredCanonicalFamily H a)
    (E:Set (Fin m×ℝ))(hE:E⊆Lv D.X)
    (X:Fin M→Set ℂ)(hX:∀i,IsOpen (X i))
    (I G:Fin M→ℂ→ℂ)(Id:∀i,DifferentiableOn ℂ (I i) (X i))
    (In:∀i z,z∈X i→deriv (I i) z≠0)
    (Gd:∀i,DifferentiableOn ℂ (G i) (X i))(Gn:∀i z,z∈X i→deriv (G i) z≠0)
    (Ic:∀i,Continuous (fun z:X i=>I i z))
    (Gc:∀i,Continuous (fun z:X i=>G i z))
    (k:Fin M→ℕ)(hk:∀i,0<k i)
    (hFib:∀i y,((fun z:X i=>G i z) ⁻¹' {y}).encard≤k i)
    (Γ:(i:Fin M)→Set (Curve Ipar (X i)))(B:Fin M→ℝ≥0∞)
    (hB:∀i,width volume (project (Gc i) '' (scaleCurve (fun z:X i=>scale (G i) z) '' Γ i))≤B i)
    (hRoute:∀ell (he:ell∈E),∃i,∃β∈Γ i,
      Subcurve (smoothCurve (leaf D ell) (actual_leaf_differentiable D (hE he)).continuousOn)
        (project (Ic i) (scaleCurve (fun z:X i=>scale (I i) z) β))):
    lm D.X E≤∑i,(k i:ℝ≥0∞)*B i:=by
  classical
  let Q(i:Fin M):Set (Fin m×ℝ):={ell|∃he:ell∈E,∃β∈Γ i,
    Subcurve (smoothCurve (leaf D ell) (actual_leaf_differentiable D (hE he)).continuousOn)
      (project (Ic i) (scaleCurve (fun z:X i=>scale (I i) z) β))}
  have hQE(i:Fin M):Q i⊆Lv D.X:=by
    intro ell he
    obtain ⟨heE,_,_,_⟩:=he
    exact hE heE
  have hCover:E⊆⋃i,Q i:=by
    intro ell he
    obtain ⟨i,β,hβ,hsub⟩:=hRoute ell he
    exact mem_iUnion.mpr ⟨i,he,β,hβ,hsub⟩
  have hOne(i:Fin M):lm D.X (Q i)≤(k i:ℝ≥0∞)*B i:=by
    letI:PolishSpace (X i):=(hX i).polishSpace
    have hIreg:=actual_holomorphic_local_inj (hX i) (Id i) (In i)
    have hGreg:=actual_holomorphic_local_inj (hX i) (Gd i) (Gn i)
    have hMass:=actual_measured_bad_leaf_overflow (hX i) (Id i) (Ic i) hIreg D
      (Q i) (hQE i) (Γ i) (fun ell he=>by
        obtain ⟨heE,β,hβ,hsub⟩:=he
        exact ⟨β,hβ,by simpa using hsub⟩)
    have hW:=actual_holomorphic_projection_width (hX i) (Gd i) (Gc i) hGreg (k i) (hk i) (hFib i) (Γ i)
    exact hMass.trans (hW.trans (mul_le_mul_right (hB i) _))
  calc
    lm D.X E≤lm D.X (⋃i,Q i):=measure_mono hCover
    _≤∑'i,lm D.X (Q i):=measure_iUnion_le _
    _=∑i,lm D.X (Q i):=tsum_fintype _
    _≤∑i,(k i:ℝ≥0∞)*B i:=Finset.sum_le_sum fun i _=>hOne i

end GeneralMultibrot.CanonicalActualLightBadMass
