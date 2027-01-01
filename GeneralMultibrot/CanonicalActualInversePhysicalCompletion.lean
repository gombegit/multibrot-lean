/-
Private general-degree Multibrot. Actual physical completion of
a previously chosen analytic inverse strip curve. The positive
parameter path is already literal and fixed; a true proper
unicritical polynomial and its finite fibers extend both ends,
including critical endpoints. The compact actual low collar
then certifies that its limits belong to the prescribed actual
source islands, even without local connectivity.
-/
module
public import GeneralMultibrot.CenterPrimitiveSphereLift
public import GeneralMultibrot.PrimitiveActualOneStepSheets
public import GeneralMultibrot.ActualSelectedDiskCapture
public import GeneralMultibrot.CanonicalActualEssentialEquivReplacement

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.PrimitiveActualOneStepSheets
open GeneralMultibrot.CenterPrimitiveSphereLift (ext_lift loc_seg cl_seg)

/-- The actual unicritical polynomial fibers are finite also at
the critical value (where the one actual distinct preimage is 0). -/
theorem actual_full_criticalIter_finite_fiber {d:ℕ} (hd:2≤d) (c w:ℂ) :
    ((criticalIter d c)⁻¹' {w}).Finite := by
  change {z:ℂ|criticalIter d c z=w}.Finite
  simpa [Function.iterate_one] using GeneralMultibrot.ActualSelectedDiskCapture.actual_iterate_fiber_finite hd c w 1

/-- Exact actual physical inverse completed path with both
true endpoint values. This is extension of the GIVEN lift, not
a new choice of one of the d inverse branches. -/
theorem actual_complete_given_inverse_gap {d:ℕ} (hd:2≤d) (c:ℂ)
    {p q:ℂ} (γ:Path p q) {ζ:ℝ→ℂ}
    (hζ:ContinuousOn ζ (Ioo 0 1))
    (hLift:∀ t∈Ioo (0:ℝ) 1,criticalIter d c (ζ t)=γ.extend t) :
    ∃ x y:ℂ,∃ η:Path x y,
      criticalIter d c x=p∧criticalIter d c y=q∧
      (∀ t∈Ioo (0:I) 1,η t=ζ t)∧
      ∀ t:I,criticalIter d c (η t)=γ t := by
  have Fp:=actual_criticalIter_proper hd c
  obtain ⟨L,hL,hL₀,hL₁⟩:=ext_lift Fp.continuous Fp.isClosedMap
    (actual_full_criticalIter_finite_fiber hd c) (Ioo_subset_Icc_self:Set.Ioo (0:ℝ) 1⊆Set.Icc 0 1)
    cl_seg loc_seg γ.continuous_extend.continuousOn hζ hLift
  let η:Path (L 0) (L 1) := ⟨⟨fun t=>L t,hL.comp_continuous continuous_subtype_val (fun t=>t.2)⟩,rfl,rfl⟩
  refine ⟨L 0,L 1,η,?_,?_,fun t ht=>hL₀ t ht,fun t=>?_⟩
  · simpa using hL₁ 0 (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  · simpa using hL₁ 1 (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  · have he:=hL₁ t t.2
    rw [Path.extend_apply _ t.2] at he
    exact he

/-- A genuine ordinary low-end limit projects physically into
the prescribed compact island if the physical positive-time
curve has already been completed. No ordinary boundary
continuity or local connectivity is assumed. -/
theorem actual_completed_low_limit_mem_island {K Y:Set ℂ} (hK:IsCompact K)
    {P:ℂ→ℂ} {h:ℝ} (A:AF Y (𝓝ˢ K) P h)
    {ζ:ℝ→ℂ} {l:Filter ℝ} [l.NeBot] {x p:ℂ}
    (hx:x.im=0)
    (hζ:Tendsto ζ l (𝓝[S h] x))
    (hp:Tendsto (P∘ζ) l (𝓝 p)) : p∈K := by
  by_contra hn
  have hDis : Disjoint K ({p}:Set ℂ) := by
    rw [disjoint_singleton_right];exact hn
  obtain ⟨U,V,hU,hV,hKU,hPV,hUV⟩:=normal_separation hK.isClosed (isClosed_singleton (x:=p)) hDis
  obtain ⟨ε,hε,hLow⟩:=A.low U (hU.mem_nhdsSet.mpr hKU)
  have hZ : ∀ᶠ t in l,ζ t∈S h := hζ.eventually self_mem_nhdsWithin
  have hIm : ∀ᶠ t in l,(ζ t).im<ε := ((continuous_im.tendsto x).comp
    (hζ.mono_right nhdsWithin_le_nhds)).eventually (gt_mem_nhds (by simpa [hx] using hε))
  have hPU : ∀ᶠ t in l,P (ζ t)∈U := (hZ.and hIm).mono (fun t ht=>hLow _ ht.1 ht.2)
  have hPV' : ∀ᶠ t in l,P (ζ t)∈V := hp.eventually (hV.mem_nhds (hPV (mem_singleton p)))
  obtain ⟨t,ht,ht'⟩:=(hPU.and hPV').exists
  exact disjoint_left.mp hUV ht ht'

end GeneralMultibrot.CanonicalFullContinuum
