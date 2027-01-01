/-
Private general-degree Multibrot. A physical marked side estimate
from actual wave lifts and actual covering-side arcs. The local
degree D and dyadic exponent m are explicit and bounded in the
renormalized/filled source, never by the absolute period.
-/
module
public import GeneralMultibrot.ActualDLWaveLiftAdapter

@[expose] public section
open Set Filter Topology Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ActualDLOrderedStrip
open GeneralMultibrot.ActualDLVerticalMeasure
open GeneralMultibrot.ActualDLWaveArcAssembly
open GeneralMultibrot.ActualDLWaveLiftAdapter
open GeneralMultibrot.ActualDLFarDyadic
open GeneralMultibrot.ActualDLNearWidth
noncomputable section
namespace GeneralMultibrot.ActualDLPhysicalSide
set_option maxHeartbeats 2400000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Genuine wave witnesses on a physical marked rectangle. The
only supplied metric bound is the escaping family's actual
annular width (it follows from true finite-degree W4). The lower
core width and side width are conclusions, not fields. -/
structure WaveWitness {h u v K:ℝ}{Q q:ℂ→ℂ}{X Y:ℝ→ℝ}
    (H:WaveRect h u v K Q q X Y) (M:ℝ)(Dmax m:ℕ) where
  P₀:ℂ→ℂ
  P₀d:DifferentiableOn ℂ P₀ (S h)
  baseFib:∀z∈S h,∀w∈S h,P₀ z=P₀ w→∃a:ℤ,w=z+(a:ℂ)
  U:Set ℂ
  J:ℂ→ℂ
  Uo:IsOpen U
  Jd:DifferentiableOn ℂ J U
  Jn:∀z∈U,deriv J z≠0
  Γ:Set (Curve Ipar ℂ)
  E:Set (Curve Ipar ℂ)
  lift:∀γ∈leafFamily (baseCoreChart_diff H P₀d) (Ioo 0 (K-4)) Subset.rfl,
      ∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar U),
        smoothCurve g gd.continuousOn∈Γ∧
        Subcurve γ (smoothCurve (J∘g) (Jd.continuousOn.comp gd.continuousOn gm))
  D:ℕ
  degree:D≤Dmax
  P:ℂ→ℂ
  Pd:DifferentiableOn ℂ P (S h)
  Pn:∀z∈S h,deriv P z≠0
  fibers:∀z∈S h,∀w∈S h,P z=P w→∃a:ℤ,w=z+((a*(D:ℤ):ℤ):ℂ)
  j:ℤ
  k:ℤ
  jk:∀a:ℤ,j-k≠a*(D:ℤ)
  escape:width volume E≤ENNReal.ofReal ((D:ℝ)*M)
  decomp:∀γ∈Γ,γ∈E∨
      ∃δ₁ δ₂:Curve Ipar ℂ,Subcurve γ δ₁∧Subcurve γ δ₂∧
        Nonempty (ArcLift (shiftProj_diff Pd j) u v m δ₁)∧
        Nonempty (ArcLift (shiftProj_diff Pd k) u v m δ₂)

/-- Actual DL wave inequality on a physical side, from its
genuine core-family holomorphic lifts and two designated
distinct sheet excursions (or the actual escaping family). -/
theorem actual_wave_witness_bound {h u v K:ℝ}{Q q:ℂ→ℂ}{X Y:ℝ→ℝ}
    {H:WaveRect h u v K Q q X Y}{M:ℝ}{Dmax m:ℕ}
    (hM:0≤M)(hK:5<K)(W:WaveWitness H M Dmax m):
    K≤2*(Dmax:ℝ)*M+24*(m:ℝ)+52:=by
  have hLower:=actual_wave_lower_width_overflow H (show 4<K by linarith) W.P₀d W.baseFib W.Uo W.Jd W.Jn W.Γ W.lift
  have hBound:=actual_wave_width_from_marked_arcs H hK W.D W.jk W.Pd W.Pn W.fibers
    m W.Γ W.E hM W.escape hLower W.decomp
  have hD:(W.D:ℝ)≤Dmax:=by exact_mod_cast W.degree
  exact hBound.trans (by gcongr)

/-- The actual family of simple arcs over one fixed physical side
of the pullback obstacle. Its chosen side has an honest marked
rectangle, and whenever wider than 5 has the actual wave witnesses
for this very same rectangle (not an independently chosen width). -/
structure PhysicalSide (M:ℝ)(Dmax m:ℕ)(Γ:Set (Curve Ipar ℂ)) where
  h:ℝ
  u:ℝ
  v:ℝ
  K:ℝ
  Q:ℂ→ℂ
  q:ℂ→ℂ
  X:ℝ→ℝ
  Y:ℝ→ℝ
  rect:WaveRect h u v K Q q X Y
  P:ℂ→ℂ
  Pd:DifferentiableOn ℂ P (S h)
  Pn:∀z∈S h,deriv P z≠0
  D:ℝ
  Dpos:0<D
  deck:∀z∈S h,P (z+(D:ℂ))=P z
  dyadic:D≤2^m
  arcs:∀γ∈Γ,∃x y:ℝ,x≤u∧v≤y∧HasEnds Pd γ x y∧
      ∃α:Path (x:ℂ) (y:ℂ),(∀t∈Ioo (0:unitInterval) 1,α t∈S h)∧
        InjOn (P∘α) (Ioo (0:unitInterval) 1)
  waves:5<K→Nonempty (WaveWitness rect M Dmax m)

def sideConstant (Dmax m:ℕ):ℝ:=2*(Dmax:ℝ)+30*(m:ℝ)+52

lemma sideConstant_pos (Dmax m:ℕ):0<sideConstant Dmax m:=by
  unfold sideConstant
  positivity

/-- Uniform physical side-width estimate including the exact
dyadic logarithmic loss for simple over-arcs. -/
theorem actual_one_wave_side_width {M:ℝ}(hM:0≤M){Dmax m:ℕ}
    {Γ:Set (Curve Ipar ℂ)}(T:PhysicalSide M Dmax m Γ):
    width volume Γ≤ENNReal.ofReal (sideConstant Dmax m*(M+1)):=by
  have hA:=actual_simple_arc_over_width T.rect T.Pd T.Pn T.Dpos T.deck m T.dyadic Γ T.arcs
  have hK:0≤T.K:=T.rect.rect.pos.le
  have hK':T.K≤2*(Dmax:ℝ)*M+24*(m:ℝ)+52:=by
    by_cases ht:5<T.K
    · obtain ⟨W⟩:=T.waves ht
      exact actual_wave_witness_bound hM ht W
    · have hN:0≤2*(Dmax:ℝ)*M+24*(m:ℝ):=by positivity
      linarith
  have hNum:T.K+6*(m:ℝ)≤sideConstant Dmax m*(M+1):=by
    unfold sideConstant
    have h₁:0≤30*(m:ℝ)*M:=by positivity
    have h₂:0≤52*M:=by positivity
    have h₃:0≤2*(Dmax:ℝ):=by positivity
    nlinarith
  refine hA.trans ?_
  have e:ENNReal.ofReal (T.K+6*(m:ℝ))=ENNReal.ofReal T.K+6*(m:ℝ≥0∞):=by
    rw [ENNReal.ofReal_add hK (by positivity),ENNReal.ofReal_mul (by norm_num:0≤(6:ℝ))]
    norm_num
  rw [←e]
  exact ENNReal.ofReal_le_ofReal hNum

end GeneralMultibrot.ActualDLPhysicalSide
