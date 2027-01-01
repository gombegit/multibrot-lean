/-
Original-plane DL bridge: the earlier prefix of an actual vertical
marked rectangle leaf ends at a positive INTERIOR leaf time. The
marked inverse continuation either reaches that precise point
or, before (or at) it, escapes the actual previous-level source
domain. In both cases we retain the identical projected prefix
subcurve and the true original compact starting point.
-/
module
public import GeneralMultibrot.ActualDLWaveSeedStart
public import GeneralMultibrot.ActualDLMaximalLiftCurves
public import GeneralMultibrot.ActualDLProjectedRegistry
public import GeneralMultibrot.ActualDLPhysicalEscapeTail

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory unitInterval Metric
open scoped ENNReal
open GeneralMultibrot.FoliatedRectangleFlow (Bx isOpen_Bx)
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualDLMaximalInitialLift
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLWaveArcAssembly
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2000000
local notation "Ipar" => Ioo (0:ℝ) 1

def targetPrefix (q:ℂ→ℂ)(x s:ℝ):ℝ→ℂ:=fun t=>targetLeaf q x (s*t)

lemma targetPrefix_diff {B:ℝ}{q f:ℂ→ℂ}{D:Set ℂ}(A:MarkedInitialLift B q f D)
    {x s:ℝ}(hx:x∈Ioo 0 B)(hs:0<s)(hs1:s≤1):
    DifferentiableOn ℝ (targetPrefix q x s) Ipar:=by
  apply (targetLeaf_diff A hx).comp (by fun_prop)
  intro t ht
  exact ⟨mul_pos hs ht.1,(mul_lt_mul_of_pos_left ht.2 hs).trans_le (by simpa using hs1)⟩

/-- Actual prefix lift has the entire marked time extent, unless
the genuine maximal continuation escapes before it. -/
structure TruncatedPrefixLift {B:ℝ}{q f:ℂ→ℂ}{D:Set ℂ}
    (A:MarkedInitialLift B q f D){x s:ℝ}(hx:x∈Ioo 0 B)(hs:s∈Ioo 0 1)(p:ℂ) where
  τ:ℝ
  τpos:0<τ
  τle:τ≤s
  g:ℝ→ℂ
  gd:DifferentiableOn ℝ g Ipar
  gm:MapsTo g Ipar D
  start:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 p)
  physical:∀t∈Ipar,f (g t)=targetLeaf q x (τ*t)
  overflow:Subcurve (smoothCurve (targetPrefix q x s) (targetPrefix_diff A hx hs.1 hs.2.le).continuousOn)
    (smoothCurve (f∘g) (A.fdiff.continuousOn.comp gd.continuousOn gm))
  outcome:(∀C:Set ℂ,IsCompact C→C⊆D→∀ᶠ t:ℝ in 𝓝[<] 1,g t∉C)∨
    (τ=s∧g 1∈D∧f (g 1)=targetLeaf q x s∧Tendsto g (𝓝[<] (1:ℝ)) (𝓝 (g 1)))

theorem actual_truncated_marked_prefix_lift {B:ℝ}{q f:ℂ→ℂ}{D O:Set ℂ}
    (A:MarkedInitialLift B q f D)(hO:IsOpen O)(hOD:O⊆D)(hi:InjOn f O)
    (hAS:A.seed=(invFunOn f O)∘q){p:ℂ}(hp:p∈O)
    {x s:ℝ}(hx:x∈Ioo 0 B)(hs:s∈Ioo 0 1)
    (hLow:∃ε>0,∃t∈Ioo (0:ℝ) 1,∀x'∈ball x ε,∀r∈Ioc 0 t,linePt x' r∈A.L)
    (hStart:Tendsto (targetLeaf q x) (𝓝[>] (0:ℝ)) (𝓝 (f p))):
    Nonempty (TruncatedPrefixLift A hx hs p):=by
  obtain ⟨T,hT,hT1,hInt⟩:=actual_maximal_lift_interval A x (actual_seed_nonempty A x hx hLow)
  let τ:=min T s
  have hτ:0<τ:=lt_min hT hs.1
  have hτs:τ≤s:=min_le_right _ _
  have hτT:τ≤T:=min_le_left _ _
  let g:=normalizedLift A x τ
  have hG:MapsTo (fun t:ℝ=>linePt x (τ*t)) Ipar A.Good:=by
    intro t ht
    have hMem:τ*t∈Ioo 0 T:=
      ⟨mul_pos hτ ht.1,(mul_lt_mul_of_pos_left ht.2 hτ).trans_le (by simpa using hτT)⟩
    exact show τ*t∈fiber A x from hInt.symm ▸ hMem
  have gd:DifferentiableOn ℝ g Ipar:=
    (A.actual_partial_lift_open_holomorphic.2.2.1.restrictScalars ℝ).comp (by unfold linePt;fun_prop) hG
  have gm:MapsTo g Ipar D:=fun t ht=>(A.endpoint_maps_eq (hG ht)).1
  have hRel:∀t∈Ipar,f (g t)=targetLeaf q x (τ*t):=fun t ht=>(A.endpoint_maps_eq (hG ht)).2
  have h0:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 p):=by
    have hS:Tendsto (targetLeaf q x) (𝓝[>] (0:ℝ)) (𝓝ˢ ({f p}:Set ℂ)):=by
      rwa [nhdsSet_singleton]
    have h:=actual_wave_seed_start A hO hOD hi (singleton_subset_iff.mpr hp)
      (show f '' ({p}:Set ℂ)={f p} by simp) hAS hx hLow hS hτ
    rwa [nhdsSet_singleton] at h
  have hsRatio:0<τ/s:=div_pos hτ hs.1
  have hsRatio1:τ/s≤1:=(div_le_one hs.1).2 hτs
  have hl:MapsTo (fun t:ℝ=>0+t*(τ/s)) Ipar Ipar:=by
    intro t ht
    simp only [zero_add]
    exact ⟨mul_pos ht.1 hsRatio,(mul_lt_mul_of_pos_right ht.2 hsRatio).trans_le (by simpa using hsRatio1)⟩
  obtain ⟨δd,hSub⟩:=GeneralMultibrot.ActualAffineSmoothSubcurve.actual_affine_smooth_subcurve
    (targetPrefix_diff A hx hs.1 hs.2.le) hsRatio.ne' hl
  have he:EqOn (fun t:ℝ=>targetPrefix q x s (0+t*(τ/s))) (f∘g) Ipar:=by
    intro t ht
    simp only [targetPrefix,Function.comp_apply,zero_add]
    rw [hRel t ht]
    congr 1
    field_simp [hs.1.ne'] <;> ring
  have hCurve:smoothCurve (fun t:ℝ=>targetPrefix q x s (0+t*(τ/s))) δd.continuousOn=
      smoothCurve (f∘g) (A.fdiff.continuousOn.comp gd.continuousOn gm):=smoothCurve_eqOn he
  rw [hCurve] at hSub
  refine ⟨⟨τ,hτ,hτs,g,gd,gm,h0,hRel,hSub,?_⟩⟩
  by_cases hTs:T≤s
  · have he:τ=T:=min_eq_left hTs
    have hTs1:T<1:=hTs.trans_lt hs.2
    left
    intro C hC hCD
    have hExit:=actual_incomplete_lift_leaves_compact A hx hT hTs1 hInt hC hCD
    have hLim:Tendsto (fun t:ℝ=>T*t) (𝓝[<] (1:ℝ)) (𝓝[<] T):=by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have hc:Continuous (fun t:ℝ=>T*t):=continuous_const.mul continuous_id
        simpa only [mul_one] using (hc.continuousAt (x:=(1:ℝ))).tendsto.mono_left
          (show 𝓝[<] (1:ℝ)≤𝓝 (1:ℝ) from nhdsWithin_le_nhds)
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact (mul_lt_mul_of_pos_left ht hT).trans_eq (mul_one _)
    simpa [g,normalizedLift,he] using hLim.eventually hExit
  · have hsT:s<T:=lt_of_not_ge hTs
    have he:τ=s:=min_eq_right hsT.le
    have hG1:linePt x s∈A.Good:=show s∈fiber A x from hInt.symm ▸ ⟨hs.1,hsT⟩
    have hZ:g 1=A.endpoint (linePt x s):=by simp [g,normalizedLift,he]
    have hAt:ContinuousAt A.endpoint (linePt x s):=
      A.actual_partial_lift_open_holomorphic.2.2.1.continuousOn.continuousAt
        (A.actual_partial_lift_open_holomorphic.1.mem_nhds hG1)
    have hLine:Continuous (fun t:ℝ=>linePt x (τ*t)):=by unfold linePt;fun_prop
    have hLine1:(fun t:ℝ=>linePt x (τ*t)) 1=linePt x s:=by simp [he]
    have hAt':ContinuousAt A.endpoint ((fun t:ℝ=>linePt x (τ*t)) 1):=hLine1.symm ▸ hAt
    have hInner:Tendsto (fun t:ℝ=>linePt x (τ*t)) (𝓝 (1:ℝ)) (𝓝 ((fun t:ℝ=>linePt x (τ*t)) 1)):=
      hLine.continuousAt.tendsto
    have hOuter:=hAt'.tendsto.comp hInner
    have hgc:ContinuousAt g (1:ℝ):=hOuter
    right
    exact ⟨he,hZ.symm ▸ (A.endpoint_maps_eq hG1).1,
      hZ.symm ▸ (A.endpoint_maps_eq hG1).2,hgc.tendsto.mono_left nhdsWithin_le_nhds⟩

end GeneralMultibrot.ActualDLRealAttachment
