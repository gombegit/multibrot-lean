/- Actual source Lem12.2 from the precise buffered moving scale:
only the near-identity full return and previously guaranteed finite
critical-prefix avoidance are inputs. All complementary inverse
branches are constructed from the true covering and actual roots. -/
module
public import GeneralMultibrot.UnboundedActualTransport122
public import GeneralMultibrot.UnboundedActualBufferedInverse
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedActualTransport122 GeneralMultibrot.UnboundedActualBufferedInverse
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.CriticalValueBlaschkeMotion
namespace GeneralMultibrot.UnboundedActualTransport122Scale
set_option maxHeartbeats 1500000

theorem actual_attracting_cycle_invariant {d n:ℕ}{H:Set ℂ}(F:Family d n H)(s:H):
    MapsTo (criticalIter d (s:ℂ))
      (orbitPoint d (s:ℂ) (F.a s) '' Iio n)
      (orbitPoint d (s:ℂ) (F.a s) '' Iio n):=by
  rintro z ⟨i,hi,rfl⟩
  change i<n at hi
  change (orbitPoint d (s:ℂ) (F.a s) i)^d+(s:ℂ)∈orbitPoint d (s:ℂ) (F.a s) '' Iio n
  rw [←orbitPoint_succ]
  by_cases h:i+1<n
  · exact ⟨i+1,h,rfl⟩
  · have he:i+1=n:=by omega
    rw [he,show orbitPoint d (s:ℂ) (F.a s) n=F.a s from (F.a_spec s).2.1.periodic.2]
    exact ⟨0,(F.a_spec s).2.1.1,rfl⟩

theorem actual_lemma_12_2_at_buffered_scale {d k p:ℕ}(hd:2≤d)(hk:2≤k)(hp:0<p)
    {H:Set ℂ}(F:Family d (k*p) H)(s:H)
    {μ:ℂ}(hμ:‖μ‖<1)(hMult:cycleMultiplier d (s:ℂ) (F.a s) (k*p)=μ^(d-1)):
    let W:=orbitPoint d (s:ℂ) (F.a s) '' Iio (k*p)
    ∀ {P:ℂ→ℂ},Univ Wᶜ P→(criticalIter d (s:ℂ))^[p] (P 0)=P 0→
    ∀{A₀:ℝ},0<A₀→A₀/k≤1/32→InjOn P (ball 0 (1-A₀/k))→
    (∀u∈ball (0:ℂ) (1-A₀/k),P u∉criticalValueSet d (s:ℂ) (k*p))→
    ∀{I:ℂ→ℂ},DifferentiableOn ℂ I (ball 0 (1-A₀/k))→
      MapsTo I (ball 0 (1-A₀/k)) (ball 0 1)→I 0=0→
      (∀u∈ball (0:ℂ) (1-A₀/k),(criticalIter d (s:ℂ))^[k*p] (P (I u))=P u)→
      (∀u∈ball (0:ℂ) (1-A₀/k),‖I u-u‖≤A₀/k)→
    ∀{x:ℝ},200000000*A₀≤x→(448*Real.log (1/(1-‖μ‖)))^2≤x→
    ∀v∈ball (0:ℂ) (1-x/k),∀ j>0,P v≠orbitPoint d (s:ℂ) 0 j:=by
  intro W P B hP A₀ hA₀ hε1 hinj hAvoid I hId hIm hI0 hIe hNear x hx hx2 v hv j hj
  have hWf:W.Finite:=(finite_Iio _).image _
  have hWo:IsOpen Wᶜ:=hWf.isClosed.isOpen_compl
  have hWd:MapsTo (criticalIter d (s:ℂ)) W W:=actual_attracting_cycle_invariant F s
  have hε:0<A₀/(k:ℝ):=by positivity
  obtain ⟨J,C,hJd,hJm,hJ0,hJe,hCd,hCm,hComp⟩:=
    actual_buffered_inverse_family (by omega : 0<d) (by omega :0<k) hp
      (s:ℂ) hWo hWd B hP hε hε1 hAvoid hId hIm hI0 hIe
  exact actual_lemma_12_2_from_buffered_inverse hd hk hp F s hμ hMult B hA₀ hε1 hinj
    hJd hJm hJ0 hJe hCd hCm hId hIm hNear hComp hx hx2 v hv j hj

end GeneralMultibrot.UnboundedActualTransport122Scale
