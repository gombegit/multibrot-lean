/-  Every genuine tracked return has finite early contact
sets, since its actual mark invariant assigns a fixed exterior
phase to every contact and a ray has a unique landing. The
normalized hybrid model of an all-repelling original boundary
parameter is again a boundary parameter, including satellite
contacts. -/
module
public import GeneralMultibrot.ActualB13GrandContactModelBoundary
public import GeneralMultibrot.ActualPrimitiveModelBoundary
public import GeneralMultibrot.ActualEventualPhaseForbidden
public import GeneralMultibrot.ActualPairedSatelliteState
public import GeneralMultibrot.ActualCommonMarkedInversePhaseSets
@[expose] public section
noncomputable section
open scoped ComplexConjugate
open GeneralMultibrot.RigidityCoefficientSpread
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualAKLSNoPeriodicFatou
open GeneralMultibrot.ActualPrimitiveModelBoundaryFromExteriorMotion GeneralMultibrot.ActualPrimitiveModelBoundary
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000

theorem actual_tracked_grand_early_contacts_finite {d p:ℕ}(hd:2≤d)(hp:0<p)
    {a:ℂ}(T:TrackedReturn d hd a p)(j:ℕ)(hj:0<j)(hjp:j<p):
    (littleFill T.L∩((criticalIter d a)^[j] ''littleFill T.L)).Finite:=by
  classical
  let X:=littleFill T.L∩((criticalIter d a)^[j] ''littleFill T.L)
  let Y:=eventualPhaseSet d 0 p
  have h(z:X):∃u:Y,Tendsto (rayPt (fun w=>globalChi d hd w.1 w.2) a u.val) (𝓝[>]0) (𝓝 z.val):=by
    obtain ⟨u,hu,hPer,hLand⟩:=T.hMarks j hj hjp z.val z.2
    exact ⟨⟨u,hu,by simpa only[pow_zero,pow_one,Nat.mul_one] using hPer⟩,hLand⟩
  choose u hu using h
  have hinj:Injective u:=by
    intro z w he
    apply Subtype.ext
    exact tendsto_nhds_unique (he ▸ hu z) (hu w)
  letI:Finite Y:=(eventualPhaseSet_finite hd hp).to_subtype
  letI:Finite X:=Finite.of_injective u hinj
  exact Set.toFinite X

theorem actual_tracked_grand_contact_model_frontier {d p:ℕ}(hd:2≤d)(hp:0<p)
    {a:ℂ}(ha:a∈RepellingInfinite d)(haB:a∈frontier (multibrotSet d))
    (T:TrackedReturn d hd a p)(C:ModelChart T)(H:ℂ≃ₜℂ)
    (hJ:∀z,H z=C.J z)
    {γ:NoWanderingDomains.BeltramiCoeff}(hH:NoWanderingDomains.IsQCAnalytic H γ)
    (hHybrid:∀ᵐ z:ℂ,z∈littleFill T.L→DifferentiableAt ℂ H z):
    C.a∈frontier (multibrotSet d)∧interior (filledJuliaSet d C.a)=∅∧
      ∀β:NoWanderingDomains.BeltramiCoeff,
        (∀z∉filledJuliaSet d C.a,β.μ z=0)→
        (∀ᵐ z:ℂ,β.μ (criticalIter d C.a z)*conj (dd d z)=β.μ z*dd d z)→
        ∀ᵐ z:ℂ,β.μ z=0:=by
  let R:MarkedReturnData d p a:=⟨T.L,T.hU,T.hVc,T.hVb,T.hVf,T.hSkip,T.h0⟩
  have hContact:∀j:ℕ,0<j→j<p→(littleFill R.L∩((criticalIter d a)^[j] ''littleFill R.L)).Countable:=
    fun j hj hjp=>(actual_tracked_grand_early_contacts_finite hd hp T j hj hjp).countable
  have hH0:H 0=0:=(hJ 0).trans C.J0
  have hImg:H ''littleFill R.L=filledJuliaSet d C.a:=by simpa only[hJ] using C.Img
  have hConj:∀z∈C.V0,H ((criticalIter d a)^[p] z)=criticalIter d C.a (H z):=by
    intro z hz;simpa only[hJ] using C.Conj z hz
  exact actual_grand_contact_model_frontier hd hp ha haB R hContact hH hH0 C.Vo C.KV hImg hConj hHybrid

end GeneralMultibrot.ActualNormalizedFilledEnd
