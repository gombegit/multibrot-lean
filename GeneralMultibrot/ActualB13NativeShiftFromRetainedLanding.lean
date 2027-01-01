/- Source-only. A second exact strip lift is the SAME native
outer germ at one integer offset when its true selected ray
lands at the same based point 0. Equality of normalized
projection alone would not identify this germ. We use the
literal common ray at low parameter and p's local injectivity
near 0, then uniqueness throughout the connected strip. -/
module
public import GeneralMultibrot.ActualB13NativeCrossIntegerBoundByLog
public import GeneralMultibrot.ActualB13AuxiliaryRelativeAccessCalibration
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.ActualDLRealAttachment
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3800000
local notation "𝔻"=>ball (0:ℂ) 1

theorem actual_native_integer_shift_from_retained_landing
    {Y K:Set ℂ}{p:ℂ→ℂ}(hp:Univ Y p)(A:RingCoordinates 𝔻 K)
    {h:ℝ}{ξ l a:ℂ→ℂ}{κ:ℝ→ℂ}
    (hξd:DifferentiableOn ℂ ξ (S h))(hξm:MapsTo ξ (S h) (S A.h))
    (hξp:∀z∈S h,ξ (z+1)=ξ z+1)
    (L:OuterAccessLift p A.P A.h κ l)
    (had:DifferentiableOn ℂ a (S h))(ham:MapsTo a (S h) 𝔻)
    (haSheet:∀z∈S h,p (a z)=A.P (ξ z))
    {γ:ℝ→ℂ}{σ:ℝ→ℝ}
    (hγ:∀ᶠ t in 𝓝[>] (0:ℝ),γ t∈S h)
    (hσ:Tendsto σ (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)))
    (hArc:∀ᶠ t in 𝓝[>] (0:ℝ),A.P (ξ (γ t))=κ (σ t))
    (ha0:Tendsto (fun t=>a (γ t)) (𝓝[>] (0:ℝ)) (𝓝 0)):
    ∃k:ℤ,∀z∈S h,a z=l (ξ (z+k)):=by
  obtain ⟨ε,hε,c,hcc,hcm,hc0⟩:=L.arc
  obtain ⟨U,hU,hU0,hInj⟩:=hp.inj_near (by simp:‖(0:ℂ)‖<1)
  have hσSmall:∀ᶠ t in 𝓝[>] (0:ℝ),σ t∈Ioo 0 ε:=hσ.eventually (Ioo_mem_nhdsGT hε)
  have haNear:∀ᶠ t in 𝓝[>] (0:ℝ),a (γ t)∈U:=ha0.eventually (hU.mem_nhds hU0)
  have hlNear:∀ᶠ t in 𝓝[>] (0:ℝ),l (c (σ t))∈U:=
    (hc0.comp hσ).eventually (hU.mem_nhds hU0)
  obtain ⟨t,hγt,hσt,hArct,hat,hlt⟩:=
    (show ∀ᶠ t in 𝓝[>] (0:ℝ),γ t∈S h∧σ t∈Ioo 0 ε∧
      A.P (ξ (γ t))=κ (σ t)∧a (γ t)∈U∧l (c (σ t))∈U from by
      filter_upwards[hγ,hσSmall,hArc,haNear,hlNear] with t h1 h2 h3 h4 h5
      exact ⟨h1,h2,h3,h4,h5⟩).exists
  have hSame:a (γ t)=l (c (σ t)):=hInj hat hlt (by
    rw[haSheet _ hγt,L.proj _ (hcm _ hσt).1,(hcm _ hσt).2,hArct])
  obtain ⟨k,hk⟩:=A.fibers _ (hξm hγt) _ (hcm (σ t) hσt).1
    (hArct.trans (hcm (σ t) hσt).2.symm)
  have hk' :∀z∈S h,ξ (z+k)=ξ z+k:=fun z hz=>actual_nested_lift_period_int hξp z hz k
  have hM:MapsTo (fun z:ℂ=>z+k) (S h) (S h):=fun z hz=>add_mem hz k
  refine ⟨k,local_lift_eq (convex_S h).isPreconnected had.continuousOn
    (L.holo.continuousOn.comp (hξd.continuousOn.comp (by fun_prop) hM)
      (hξm.comp hM))
    (fun z hz=>hp.inj_near (mem_ball_zero_iff.1 (ham hz)))
    (fun z hz=>by rw[haSheet _ hz,L.proj _ (hξm (hM hz)),hk' z hz,A.chart.af.per (hξm hz) k])
    hγt ?_⟩
  rw[hk' _ hγt,←hk]
  exact hSame

end GeneralMultibrot.ActualNormalizedFilledEnd
