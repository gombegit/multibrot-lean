/-
Literal H4' extraction from one actual good smooth leaf. The
essential marked gap is a subinterval of the SAME physical leaf.
Its true selected ordinary lift and its actual canonical endpoint
marks determine the smooth full middle coordinate, including
exits/reentries of the embedded central rectangle. The earlier
prefix is the literal affine restriction before that gap.
-/
module
public import GeneralMultibrot.ActualDLH4MeasuredRegistry
public import GeneralMultibrot.CanonicalActualMarkedSmoothCoordinate
public import GeneralMultibrot.ActualDLTruncatedPrefixFamilies

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLMaximalInitialLift
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.CanonicalActualMarkedSmoothCoordinate
open GeneralMultibrot.ActualDLWaveArcAssembly
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1900000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- The actual affine subinterval restriction of a true smooth
leaf stays smooth, with the exact original parameter. -/
theorem actual_H4_leaf_interval_diff {g:ℝ→ℂ}(gd:DifferentiableOn ℝ g Ipar)
    {s t:ℝ}(hs:0≤s)(hst:s<t)(ht:t≤1):
    DifferentiableOn ℝ (fun r:ℝ=>g (s+r*(t-s))) Ipar:=by
  apply gd.comp (by fun_prop)
  intro r hr
  have hpos:0<t-s:=sub_pos.mpr hst
  exact ⟨by nlinarith [mul_pos hr.1 hpos],
    by nlinarith [mul_lt_mul_of_pos_right hr.2 hpos]⟩

/-- A true middle coordinate with actual lower and upper endpoint
limits in the full marked rectangle gives all four metric
approach conditions. A single retained lower endpoint away from
the two corner buffers suffices for the horizontal conditions. -/
theorem actual_H4_marked_coordinate_approaches {B:ℝ}{z:ℝ→ℂ}{x y:ℝ}
    (zlo:Tendsto z (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)))
    (zhi:Tendsto z (𝓝[<] (1:ℝ)) (𝓝 ((y:ℂ)+Complex.I)))
    (hx:2≤x)(h'x:x≤B-2):
    (∀t>0,∃r∈Ipar,(z r).im<t)∧
    (∀t<1,∃r∈Ipar,t<(z r).im)∧
    (∀t<2,∃r∈Ipar,t<(z r).re)∧
    (∀t>B-2,∃r∈Ipar,(z r).re<t):=by
  have hlow:∀ᶠ r:ℝ in 𝓝[>] 0,r∈Ipar:=Ioo_mem_nhdsGT one_pos
  have hhigh:∀ᶠ r:ℝ in 𝓝[<] 1,r∈Ipar:=Ioo_mem_nhdsLT one_pos
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    have h:=zlo.eventually ((isOpen_lt continuous_im continuous_const).mem_nhds
      (show (x:ℂ).im<t by simpa using ht))
    exact (hlow.and h).exists
  · intro t ht
    have h:=zhi.eventually ((isOpen_lt continuous_const continuous_im).mem_nhds
      (show t<((y:ℂ)+Complex.I).im by simpa using ht))
    exact (hhigh.and h).exists
  · intro t ht
    have h:=zlo.eventually ((isOpen_lt continuous_const continuous_re).mem_nhds
      (show t<(x:ℂ).re by simpa using ht.trans_le hx))
    exact (hlow.and h).exists
  · intro t ht
    have h:=zlo.eventually ((isOpen_lt continuous_re continuous_const).mem_nhds
      (show (x:ℂ).re<t by simpa using h'x.trans_lt ht))
    exact (hlow.and h).exists

/-- Full H4 geometry for the actual essential marked middle of
one retained good leaf. The required split is its physical start
on the obstacle, outside the actual embedded middle core. Both
prefix and middle retain their literal affine parameter intervals;
the middle is not replaced by a different conformal path. -/
theorem actual_H4_from_marked_middle {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(a:Arc P h)(M:MarkedFlower H a)
    {U:Set ℂ}(hUY:U⊆Y){g:ℝ→ℂ}(gd:DifferentiableOn ℝ g Ipar)
    {s t:ℝ}(hs:s∈Ipar)(hst:s<t)(ht:t≤1)(hSplit:g s∉Y)
    (Γ:Set (Curve Ipar ℂ))
    (hPrefix:smoothCurve (fun r:ℝ=>g (0+r*(s-0)))
      (actual_H4_leaf_interval_diff gd (by norm_num) hs.1 hs.2.le).continuousOn∈Γ)
    {ζ:ℝ→ℂ}(ζc:ContinuousOn ζ Ipar)(ζm:MapsTo ζ Ipar (S (h a.e)))
    (hP:∀r∈Ipar,P a.e (ζ r)=g (s+r*(t-s))){x y:ℝ}
    (ζlo:Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝[S (h a.e)] (x:ℂ)))
    (ζhi:Tendsto (a.T∘ζ) (𝓝[<] (1:ℝ)) (𝓝[S (h a.f)] (y:ℂ)))
    (hx₂:2≤M.lower x)(hxR:M.lower x≤M.R.W-2):
    Nonempty (ActualH4SeriesInput M.R.W (P a.e∘M.R.Φ) U Γ (smoothCurve g gd.continuousOn)):=by
  have gmd:=actual_H4_leaf_interval_diff gd hs.1.le hst ht
  obtain ⟨z,zd,zm,hRel,zlo,zhi⟩:=actual_marked_smooth_full_coordinate H a M gmd ζc ζm hP ζlo ζhi
  obtain ⟨hB,hT,hL,hR⟩:=actual_H4_marked_coordinate_approaches zlo zhi hx₂ hxR
  exact ⟨⟨g,gd,rfl,s,s,t,hs,fun h=>hSplit (hUY h),le_rfl,hst,ht,
    0,s,le_rfl,hs.1,le_rfl,actual_H4_leaf_interval_diff gd le_rfl hs.1 hs.2.le,hPrefix,
    z,zd,zm,fun r hr=>(hRel r hr).symm,hB,hT,hL,hR⟩⟩

/-- For the actual vertical good leaf, the literal earlier prefix
belongs to the true complete/failed marked-lift family, from the
actual initial inverse seed and its physical start. -/
theorem actual_H4_vertical_prefix_registry {B:ℝ}{q f:ℂ→ℂ}{D O K:Set ℂ}
    (L:MarkedInitialLift B q f D)(hO:IsOpen O)(hOD:O⊆D)(hi:InjOn f O)
    (hAS:L.seed=(invFunOn f O)∘q)(hKO:K⊆O)
    {x s:ℝ}(hx:x∈Ioo 0 B)(hs:s∈Ipar){p:ℂ}(hp:p∈K)
    (hLow:∃ε>0,∃t∈Ipar,∀x'∈Metric.ball x ε,∀r∈Ioc 0 t,linePt x' r∈L.L)
    (hStart:Tendsto (targetLeaf q x) (𝓝[>] (0:ℝ)) (𝓝 (f p))):
    smoothCurve (fun r:ℝ=>targetLeaf q x (0+r*(s-0)))
      (actual_H4_leaf_interval_diff (targetLeaf_diff L hx) le_rfl hs.1 hs.2.le).continuousOn∈
        failedPrefixFamily L K∪completePrefixFamily L K:=by
  let Γ:Set (Curve Ipar ℂ):={smoothCurve (targetPrefix q x s) (targetPrefix_diff L hx hs.1 hs.2.le).continuousOn}
  have hAll:=actual_truncated_prefix_family_partition L hO hOD hi hAS hKO Γ
    (by intro γ hγ;exact ⟨x,s,hx,hs,p,hp,mem_singleton_iff.mp hγ,hLow,hStart⟩)
  have hC:smoothCurve (targetPrefix q x s) (targetPrefix_diff L hx hs.1 hs.2.le).continuousOn∈Γ:=by simp [Γ]
  have hEq:EqOn (fun r:ℝ=>targetLeaf q x (0+r*(s-0))) (targetPrefix q x s) Ipar:=by
    intro r hr
    change targetLeaf q x (0+r*(s-0))=targetLeaf q x (s*r)
    exact congrArg (targetLeaf q x) (by ring)
  have he:smoothCurve (fun r:ℝ=>targetLeaf q x (0+r*(s-0)))
      (actual_H4_leaf_interval_diff (targetLeaf_diff L hx) le_rfl hs.1 hs.2.le).continuousOn=
      smoothCurve (targetPrefix q x s) (targetPrefix_diff L hx hs.1 hs.2.le).continuousOn:=smoothCurve_eqOn hEq
  rw [he]
  exact hAll hC

/-- The actual vertical good leaf, its physical essential middle,
and the exact earlier marked inverse seed supply the entire
literal H4SeriesInput, with no independent prefix choice. -/
theorem actual_H4_vertical_leaf_from_marked_gap {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(a:Arc P h)(M:MarkedFlower H a){U:Set ℂ}(hUY:U⊆Y)
    {B:ℝ}{q f:ℂ→ℂ}{D O K:Set ℂ}
    (L:MarkedInitialLift B q f D)(hO:IsOpen O)(hOD:O⊆D)(hi:InjOn f O)
    (hAS:L.seed=(invFunOn f O)∘q)(hKO:K⊆O)
    {x s t:ℝ}(hx:x∈Ioo 0 B)(hs:s∈Ipar)(hst:s<t)(ht:t≤1)
    {p:ℂ}(hp:p∈K)
    (hLow:∃ε>0,∃r∈Ipar,∀x'∈Metric.ball x ε,∀v∈Ioc 0 r,linePt x' v∈L.L)
    (hStart:Tendsto (targetLeaf q x) (𝓝[>] (0:ℝ)) (𝓝 (f p)))
    (hSplit:targetLeaf q x s∉Y)
    {ζ:ℝ→ℂ}(ζc:ContinuousOn ζ Ipar)(ζm:MapsTo ζ Ipar (S (h a.e)))
    (hP:∀r∈Ipar,P a.e (ζ r)=targetLeaf q x (s+r*(t-s))){u v:ℝ}
    (ζlo:Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝[S (h a.e)] (u:ℂ)))
    (ζhi:Tendsto (a.T∘ζ) (𝓝[<] (1:ℝ)) (𝓝[S (h a.f)] (v:ℂ)))
    (hu₂:2≤M.lower u)(huR:M.lower u≤M.R.W-2):
    Nonempty (ActualH4SeriesInput M.R.W (P a.e∘M.R.Φ) U
      (failedPrefixFamily L K∪completePrefixFamily L K)
      (smoothCurve (targetLeaf q x) (targetLeaf_diff L hx).continuousOn)):=
  actual_H4_from_marked_middle H a M hUY (targetLeaf_diff L hx) hs hst ht hSplit _
    (actual_H4_vertical_prefix_registry L hO hOD hi hAS hKO hx hs hp hLow hStart)
    ζc ζm hP ζlo ζhi hu₂ huR

end GeneralMultibrot.ActualDLRealAttachment
