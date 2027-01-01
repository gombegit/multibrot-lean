/-
Actual H4' middle from the true selected complete proper-ideal
class representative of a literal physical leaf subinterval.
Every ideal limit is derived from that SAME marked path and the
actual far boundary reflection, so no separate analytic lift or
roof-coordinate assumptions survive the proper class witness.
-/
module
public import GeneralMultibrot.ActualDLH4LeafExtraction
public import GeneralMultibrot.CanonicalActualGapMarkedClass
public import GeneralMultibrot.CanonicalActualALClassType

@[expose] public section
open Set Filter Topology Function Complex unitInterval MeasureTheory
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLMaximalInitialLift
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.CanonicalActualALClassType
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2000000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Exact real lower and opposite lower-after-return limits for
a genuine selected canonical proper-ideal middle. -/
theorem actual_H4_proper_marked_limits {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(a:Arc P h)
    (β:ProperIdealPath (h a.e) 0 (h a.e) univ a.J):
    ∃v:ℝ,ContinuousOn (actualProperPath β).extend Ipar∧
      MapsTo (actualProperPath β).extend Ipar (S (h a.e))∧
      Tendsto (actualProperPath β).extend (𝓝[>] (0:ℝ)) (𝓝[S (h a.e)] ((β.path 0).re:ℂ))∧
      Tendsto (a.T∘(actualProperPath β).extend) (𝓝[<] (1:ℝ)) (𝓝[S (h a.f)] (v:ℂ)):=by
  obtain ⟨_,_,_,_,C⟩:=H.cf a.L a.N
  obtain ⟨v,hv⟩:=C.lim_up a.L.m β.finish.1
  have hFarEq:β.path 1=((β.path 1).re:ℂ)+h a.e*Complex.I:=by apply Complex.ext <;> simp [β.finish.2]
  rw [←hFarEq] at hv
  have hm:MapsTo (actualProperPath β).extend Ipar (S (h a.e)):=by
    intro r hr
    rw [Path.extend_apply _ ⟨hr.1.le,hr.2.le⟩]
    exact β.interior _ hr
  refine ⟨v,(actualProperPath β).continuous_extend.continuousOn,hm,
    actual_proper_lower_start_limit β,?_⟩
  have hLim:=hv.comp (actual_AL_terminal_strip_limit β)
  exact tendsto_nhdsWithin_iff.mpr ⟨hLim,by
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    exact a.L.m (hm ht)⟩

/-- Given the genuine actual proper-ideal representative of the
correct essential gap of the retained vertical good leaf, the H4
series geometry follows. No smooth lift, ideal endpoint coordinate,
or prefix membership is imposed independently. -/
theorem actual_H4_vertical_leaf_from_proper_gap {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(a:Arc P h)(M:MarkedFlower H a){U:Set ℂ}(hUY:U⊆Y)
    {B:ℝ}{q f:ℂ→ℂ}{D O K:Set ℂ}
    (L:MarkedInitialLift B q f D)(hO:IsOpen O)(hOD:O⊆D)(hi:InjOn f O)
    (hAS:L.seed=(invFunOn f O)∘q)(hKO:K⊆O)
    {x s t:ℝ}(hx:x∈Ioo 0 B)(hs:s∈Ipar)(hst:s<t)(ht:t≤1)
    {p:ℂ}(hp:p∈K)
    (hLow:∃ε>0,∃r∈Ipar,∀x'∈Metric.ball x ε,∀v∈Ioc 0 r,linePt x' v∈L.L)
    (hStart:Tendsto (targetLeaf q x) (𝓝[>] (0:ℝ)) (𝓝 (f p)))
    (hSplit:targetLeaf q x s∉Y)
    (β:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    (hP:∀r∈Ioo (0:I) 1,P a.e (β.path r)=targetLeaf q x (s+(r:ℝ)*(t-s)))
    (hu₂:2≤M.lower (β.path 0).re)(huR:M.lower (β.path 0).re≤M.R.W-2):
    Nonempty (ActualH4SeriesInput M.R.W (P a.e∘M.R.Φ) U
      (failedPrefixFamily L K∪completePrefixFamily L K)
      (smoothCurve (targetLeaf q x) (targetLeaf_diff L hx).continuousOn)):=by
  obtain ⟨v,ζc,ζm,ζlo,ζhi⟩:=actual_H4_proper_marked_limits H a β
  have hRel:∀r∈Ipar,P a.e ((actualProperPath β).extend r)=targetLeaf q x (s+r*(t-s)):=by
    intro r hr
    rw [Path.extend_apply _ ⟨hr.1.le,hr.2.le⟩]
    exact hP ⟨r,hr.1.le,hr.2.le⟩ hr
  exact actual_H4_vertical_leaf_from_marked_gap H a M hUY L hO hOD hi hAS hKO hx hs hst ht hp hLow hStart
    hSplit ζc ζm hRel ζlo ζhi hu₂ huR

end GeneralMultibrot.ActualDLRealAttachment
