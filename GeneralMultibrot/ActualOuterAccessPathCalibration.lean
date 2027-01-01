/- An actual continuous path on the selected ordinary child ring
can be calibrated by ONE integer to the actual based outer access.
The marked strip shifts preserve the geometry and the true projection. -/
module
public import GeneralMultibrot.ActualOuterAccessLift
public import GeneralMultibrot.ActualEmbeddedRoundsStep
public import GeneralMultibrot.ActualDLNestedRingLift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

theorem actual_outer_access_path_calibration {W K:Set ℂ}(A:RingCoordinates W K)
    {p l:ℂ→ℂ}{κ γ:ℝ→ℂ}(L:OuterAccessLift p A.P A.h κ l)
    {δ:ℝ}(hδ:0<δ)(hγc:ContinuousOn γ (Ioo 0 δ))
    (hγm:MapsTo γ (Ioo 0 δ) (S A.h))
    (hγP:∀ᶠ t in 𝓝[>]0,A.P (γ t)=κ t):
    ∃n:ℤ,Tendsto (fun t=>l (γ t+n)) (𝓝[>]0) (𝓝 0):=by
  obtain ⟨ε,hε,c,hcc,hcm,hc0⟩:=L.arc
  obtain ⟨s,hs,hEq⟩:=mem_nhdsGT_iff_exists_Ioo_subset.1 hγP
  let r:=min δ (min ε s)
  have hr:0<r:=lt_min hδ (lt_min hε hs)
  have hδs:Ioo (0:ℝ) r⊆Ioo 0 δ:=Ioo_subset_Ioo_right (min_le_left _ _)
  have hεs:Ioo (0:ℝ) r⊆Ioo 0 ε:=Ioo_subset_Ioo_right ((min_le_right _ _).trans (min_le_left _ _))
  have hss:Ioo (0:ℝ) r⊆Ioo 0 s:=Ioo_subset_Ioo_right ((min_le_right _ _).trans (min_le_right _ _))
  have ht:r/2∈Ioo (0:ℝ) r:=⟨half_pos hr,half_lt_self hr⟩
  obtain ⟨n,hn⟩:=A.fibers _ (hγm (hδs ht)) _ (hcm _ (hεs ht)).1
    ((hEq (hss ht)).trans (hcm _ (hεs ht)).2.symm)
  have hMatch:∀t∈Ioo 0 r,c t=γ t+n:=A.chart.af.uniq isPreconnected_Ioo
    (hcc.mono hεs) ((hγc.mono hδs).add continuousOn_const)
    (fun t ht=>(hcm t (hεs ht)).1)
    (fun t ht=>by rw[(hcm t (hεs ht)).2,A.chart.af.per (hγm (hδs ht)) n,hEq (hss ht)]) ht hn
  refine ⟨n,hc0.congr' ?_⟩
  filter_upwards[Ioo_mem_nhdsGT hr] with t ht
  rw[hMatch _ ht]

theorem actual_outer_access_path_calibration_rescaled {W K:Set ℂ}(A:RingCoordinates W K)
    {p l:ℂ→ℂ}{κ γ:ℝ→ℂ}(L:OuterAccessLift p A.P A.h κ l)
    {δ:ℝ}(hδ:0<δ)(hγc:ContinuousOn γ (Ioo 0 δ))
    (hγm:MapsTo γ (Ioo 0 δ) (S A.h))
    {σ:ℝ→ℝ}(hσc:Continuous σ)(hσ:Tendsto σ (𝓝[>]0) (𝓝[>]0))
    (hγP:∀ᶠ t in 𝓝[>]0,A.P (γ t)=κ (σ t)):
    ∃n:ℤ,Tendsto (fun t=>l (γ t+n)) (𝓝[>]0) (𝓝 0):=by
  obtain ⟨ε,hε,c,hcc,hcm,hc0⟩:=L.arc
  obtain ⟨s,hs,hEq⟩:=mem_nhdsGT_iff_exists_Ioo_subset.1 hγP
  obtain ⟨a,ha,hσsmall⟩:=mem_nhdsGT_iff_exists_Ioo_subset.1 (hσ (Ioo_mem_nhdsGT hε))
  let r:=min δ (min a s)
  have hr:0<r:=lt_min hδ (lt_min ha hs)
  have hδs:Ioo (0:ℝ) r⊆Ioo 0 δ:=Ioo_subset_Ioo_right (min_le_left _ _)
  have has:Ioo (0:ℝ) r⊆Ioo 0 a:=Ioo_subset_Ioo_right ((min_le_right _ _).trans (min_le_left _ _))
  have hεs:MapsTo σ (Ioo (0:ℝ) r) (Ioo 0 ε):=fun t ht=>hσsmall (has ht)
  have hss:Ioo (0:ℝ) r⊆Ioo 0 s:=Ioo_subset_Ioo_right ((min_le_right _ _).trans (min_le_right _ _))
  have ht:r/2∈Ioo (0:ℝ) r:=⟨half_pos hr,half_lt_self hr⟩
  obtain ⟨n,hn⟩:=A.fibers _ (hγm (hδs ht)) _ (hcm _ (hεs ht)).1
    ((hEq (hss ht)).trans (hcm _ (hεs ht)).2.symm)
  have hMatch:∀t∈Ioo 0 r,c (σ t)=γ t+n:=A.chart.af.uniq isPreconnected_Ioo
    (hcc.comp hσc.continuousOn hεs) ((hγc.mono hδs).add continuousOn_const)
    (fun t ht=>(hcm (σ t) (hεs ht)).1)
    (fun t ht=>by rw[(hcm (σ t) (hεs ht)).2,A.chart.af.per (hγm (hδs ht)) n,hEq (hss ht)]) ht hn
  refine ⟨n,(hc0.comp hσ).congr' ?_⟩
  filter_upwards[Ioo_mem_nhdsGT hr] with t ht
  change l (c (σ t))=l (γ t+n)
  rw[hMatch _ ht]


/-- The integer-calibrated access itself remains a literal based
OuterAccessLift, with its original ray path translated oppositely. -/
theorem actual_outer_access_lift_integer_shift {Y:Set ℂ}{N:Filter ℂ}{p P:ℂ→ℂ}{h:ℝ}
    (A:AF Y N P h){κ:ℝ→ℂ}{l:ℂ→ℂ}(L:OuterAccessLift p P h κ l)(n:ℤ):
    OuterAccessLift p P h κ (fun z=>l (z+n)):=by
  have hShift:MapsTo (fun z:ℂ=>z+n) (S h) (S h):=fun z hz=>add_mem hz n
  obtain ⟨ε,hε,c,hcc,hcm,hc0⟩:=L.arc
  let γ:ℝ→ℂ:=fun t=>c t-(n:ℂ)
  refine ⟨L.holo.comp (by fun_prop) hShift,L.maps.comp hShift,?_,ε,hε,γ,hcc.sub continuousOn_const,?_,?_⟩
  · intro z hz
    rw[L.proj _ (hShift hz),A.per hz n]
  · intro t ht
    have hs:γ t∈S h:=by simpa[γ,sub_eq_add_neg] using add_mem (hcm t ht).1 (-n)
    refine ⟨hs,?_⟩
    have H:P (γ t)=P (c t):=by
      change P (c t-(n:ℂ))=P (c t)
      simpa[sub_eq_add_neg] using A.per (hcm t ht).1 (-n)
    exact H.trans (hcm t ht).2
  · simpa[γ] using hc0

theorem actual_embedded_marked_strip_integer_shift {h H:ℝ}{f:ℂ→ℂ}
    (E:EmbeddedMarkedStrip h H f)(n:ℤ):
    Nonempty (EmbeddedMarkedStrip h H (fun z=>f (z+n))):=by
  have hShift:MapsTo (fun z:ℂ=>z+n) (S h) (S h):=fun z hz=>add_mem hz n
  refine ⟨⟨E.k,E.hk,E.hkH,E.P,E.Q,E.E,fun z=>E.Λ (z+n),
    E.diff.comp (by fun_prop) hShift,E.maps.comp hShift,?_,fun z hz=>E.eq _ (hShift hz)⟩⟩
  intro z hz
  rw[show z+1+(n:ℂ)=z+n+1 by ring,E.period _ (hShift hz)]

theorem actual_shifted_near_middle_mark {h C:ℝ}{f:ℂ→ℂ}{z:ℂ}
    (hz:z∈S h)(hMid:z.im=h/2)(hNear:dd 0 (f z)≤C)(n:ℤ):
    ∃w∈S h,w.im=h/2∧dd 0 (f (w+n))≤C:=by
  refine ⟨z-(n:ℂ),?_,?_,?_⟩
  · simpa[sub_eq_add_neg] using add_mem hz (-n)
  · simpa[sub_im] using hMid
  · simpa using hNear


/-- The common nested chart is never reselected: translate its old
child-side access by the unique integer determined on the actual
rescaled ray, keeping its embedded strip and fixed middle bound. -/
theorem actual_nested_outer_access_path_calibration {W K:Set ℂ}(A:RingCoordinates W K)
    {h H C:ℝ}{p l ξ B:ℂ→ℂ}{κ:ℝ→ℂ}
    (L:OuterAccessLift p A.P A.h κ l)
    (hξd:DifferentiableOn ℂ ξ (S h))(hξm:MapsTo ξ (S h) (S A.h))
    (hξp:∀z∈S h,ξ (z+1)=ξ z+1)
    (hB:∀z∈S h,B z=l (ξ z))(EB:EmbeddedMarkedStrip h H B)
    {z₀:ℂ}(hz₀:z₀∈S h)(hMid:z₀.im=h/2)(hNear:dd 0 (B z₀)≤C)
    {γ:ℝ→ℂ}{δ:ℝ}(hδ:0<δ)(hγc:ContinuousOn γ (Ioo 0 δ))(hγm:MapsTo γ (Ioo 0 δ) (S h))
    {σ:ℝ→ℝ}(hσc:Continuous σ)(hσ:Tendsto σ (𝓝[>]0) (𝓝[>]0))
    (hγP:∀ᶠ t in 𝓝[>]0,A.P (ξ (γ t))=κ (σ t)):
    ∃n:ℤ,Nonempty (EmbeddedMarkedStrip h H (fun z=>B (z+n)))∧
      (∃w∈S h,w.im=h/2∧dd 0 (B (w+n))≤C)∧
      Tendsto (fun t=>B (γ t+n)) (𝓝[>]0) (𝓝 0)∧
      (∀z∈S h,p (B (z+n))=A.P (ξ z)):=by
  obtain ⟨n,hn⟩:=actual_outer_access_path_calibration_rescaled A L hδ
    (hξd.continuousOn.comp hγc hγm) (hξm.comp hγm) hσc hσ hγP
  have hξn:=ActualDLRealAttachment.actual_nested_lift_period_int hξp
  refine ⟨n,actual_embedded_marked_strip_integer_shift EB n,
    actual_shifted_near_middle_mark hz₀ hMid hNear n,hn.congr' ?_,?_⟩
  · filter_upwards[Ioo_mem_nhdsGT hδ] with t ht
    change l (ξ (γ t)+n)=B (γ t+n)
    rw[hB _ (add_mem (hγm ht) n),hξn _ (hγm ht) n]
  · intro z hz
    rw[hB _ (add_mem hz n),hξn _ hz n,L.proj _ (add_mem (hξm hz) n),A.chart.af.per (hξm hz) n]

end GeneralMultibrot.ActualNormalizedFilledEnd
