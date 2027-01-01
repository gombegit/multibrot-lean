/- Exact noncenter marked hybrid multiplier preservation on the
actual attracting interior. The local parameter branch is the
true noncenter Multibrot multiplier chart, never a global
one-to-one multiplier assumption for d>2. SOURCE ONLY. -/
module
public import GeneralMultibrot.RigidityLocalQC
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.LocalDegree
public import GeneralMultibrot.LevinAttracting
public import GeneralMultibrot.ActualPrimitiveNoncenterMultiplierGraph
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.RigidityWeyl GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveNoncenterMultiplierGraph
namespace GeneralMultibrot.ActualPrimitiveMarkedHybridMultiplier
set_option autoImplicit false
set_option maxHeartbeats 5500000

/-- The actual QC hybrid map is holomorphic on the interior of
its filled set, regardless of Julia boundary area. -/
theorem actual_hybrid_holomorphic_interior {K:Set ℂ}
    {H:ℂ≃ₜℂ}{β:BeltramiCoeff}(hH:IsQCAnalytic H β)
    (hHybrid:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ H z):
    DifferentiableOn ℂ H (interior K):=by
  have hWeak:WeakActualGradientOn H (interior K):=
    fun φ hφ hc _ v=>qc_weakActualGradient hH φ hφ hc (subset_univ _) v
  exact holomorphicOn_of_weakGradient_ae_complex isOpen_interior
    H.continuous.continuousOn hWeak (hHybrid.mono fun z hz hzK=>hz (interior_subset hzK))

/-- Transfer the actual periodic derivative through an actual
hybrid conjugacy. The iterated conjugacy holds on a true
neighborhood by the finite orbit's membership in the open
return domain, not just at one periodic orbit. -/
theorem actual_marked_hybrid_multiplier_eq
    {K O:Set ℂ}(hO:IsOpen O)
    {H:ℂ≃ₜℂ}{β:BeltramiCoeff}(hH:IsQCAnalytic H β)
    (hHybrid:∀ᵐ z:ℂ,z∈K→DifferentiableAt ℂ H z)
    {f g:ℂ→ℂ}(hf:DifferentiableOn ℂ f O)
    (hConj:∀z∈O,H (f z)=g (H z))
    {p:ℕ}{z:ℂ}(hz:z∈interior K)
    (hOrb:∀i<p,f^[i] z∈O)(hPer:f^[p] z=z)
    (hfD:DifferentiableAt ℂ (f^[p]) z)
    (hgD:DifferentiableAt ℂ (g^[p]) (H z)):
    deriv (f^[p]) z=deriv (g^[p]) (H z):=by
  have hHd:=actual_hybrid_holomorphic_interior hH hHybrid
  have hHz:=hHd.differentiableAt (isOpen_interior.mem_nhds hz)
  have hH0:deriv H z≠0:=TauCeti.deriv_ne_zero_of_injOn hHd isOpen_interior H.injective.injOn hz
  have hCont:∀i≤p,ContinuousAt (f^[i]) z:=by
    intro i
    induction i with
    |zero=>intro _;simpa using continuousAt_id
    |succ i ih=>
      intro hi
      rw[iterate_succ']
      exact (hf.continuousOn.continuousAt
        (hO.mem_nhds (hOrb i (by omega)))).comp (ih (by omega))
  have hEq:∀i≤p,(H∘f^[i])=ᶠ[𝓝 z](g^[i]∘H):=by
    intro i
    induction i with
    |zero=>intro _;exact EventuallyEq.rfl
    |succ i ih=>
      intro hi
      have hNear:∀ᶠ w in 𝓝 z,f^[i] w∈O:=
        (hCont i (by omega)).tendsto.eventually_mem (hO.mem_nhds (hOrb i (by omega)))
      filter_upwards[ih (by omega),hNear] with w hw hW
      simp only[Function.comp_apply,iterate_succ_apply'] at hw ⊢
      rw[hConj _ hW,hw]
  have hF:HasDerivAt (H∘f^[p]) (deriv H z*deriv (f^[p]) z) z:=by
    have hHz' : HasDerivAt H (deriv H z) (f^[p] z) := by rw [hPer]; exact hHz.hasDerivAt
    exact hHz'.comp z hfD.hasDerivAt
  have hG:HasDerivAt (g^[p]∘H) (deriv (g^[p]) (H z)*deriv H z) z:=
    hgD.hasDerivAt.comp z hHz.hasDerivAt
  have hh:deriv H z*deriv (f^[p]) z=deriv (g^[p]) (H z)*deriv H z:=
    (hF.congr_of_eventuallyEq (hEq p le_rfl).symm).unique hG
  exact mul_left_cancel₀ hH0 (by simpa only[mul_comm (deriv (g^[p]) (H z))] using hh)

/-- Local injectivity of the actual noncenter multiplier on one
parameter branch. Does not assert global injectivity for d>2. -/
theorem actual_noncenter_model_multiplier_local_inj
    {d p:ℕ}(hd:2≤d){y:ℂ}(hy:y∈attractingPeriodLocus d p)
    (hNon:attractingMultiplier d p y≠0):
    ∃δ>0,∀b∈ball y δ,
      attractingMultiplier d p b=attractingMultiplier d p y→b=y:=by
  have hA:=analyticAt_attractingMultiplier hd hy
  have hD:=Levin.attractingMultiplier_deriv_ne_zero_off_center hd hy hNon
  obtain ⟨V,hV,hI⟩:=(TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hA).2 hD
  obtain ⟨δ,hδ,hSub⟩:=Metric.mem_nhds_iff.1 hV
  exact ⟨δ,hδ,fun b hb he=>hI (hSub hb) (hSub (mem_ball_self hδ)) he⟩

/-- Exact local criterion when the actual marked straightening
parameters vary continuously in the chosen noncenter branch
and the actual attracting multiplier is transported. These two
geometric inputs must come from the real straightening, not
from an abstract class predicate. -/
theorem actual_marked_multiplier_label_criterion
    {d p:ℕ}(hd:2≤d){y:ℂ}(hy:y∈attractingPeriodLocus d p)
    (hNon:attractingMultiplier d p y≠0)
    {U:Set ℂ}{k:Tan d U}{label m:Tan d U→ℂ}
    (hLabel:ContinuousAt label k)(hY:label k=y)
    (hTransfer:∀ᶠ q in 𝓝 k,m q=attractingMultiplier d p (label q)):
    ∀ᶠ q in 𝓝 k,(m q=m k↔label q=y):=by
  obtain ⟨δ,hδ,hInj⟩:=actual_noncenter_model_multiplier_local_inj hd hy hNon
  have hBase:m k=attractingMultiplier d p y:=by rw[←hY];exact hTransfer.self_of_nhds
  have hNear:∀ᶠ q in 𝓝 k,label q∈ball y δ:=
    hLabel.tendsto.eventually_mem (hY.symm ▸ ball_mem_nhds y hδ)
  filter_upwards[hNear,hTransfer] with q hq hT
  rw[hT,hBase]
  exact ⟨hInj _ hq,fun he=>by rw[he]⟩
end GeneralMultibrot.ActualPrimitiveMarkedHybridMultiplier
