/- Holomorphic actual iterate sections on arbitrary convex open
parameter domains, and holomorphy of any continuous section through
regular fibers. This is the analytic tail continuation interface. -/
module
public import GeneralMultibrot.PrecriticalFreeProfiles
public import GeneralMultibrot.UnboundedActualCapturePersist
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.PrecriticalFreeProfiles
namespace GeneralMultibrot.UnboundedActualTailRootHolo
set_option maxHeartbeats 850000

theorem actual_holomorphic_iterate_root_convex
    {d:ℕ} (hd:0<d) (n:ℕ) {S:Set ℂ} (hS:IsOpen S) (hSc:Convex ℝ S)
    {c g:ℂ→ℂ} (hc:DifferentiableOn ℂ c S) (hg:DifferentiableOn ℂ g S)
    (hAvoid:∀s∈S,g s∉criticalValueSet d (c s) n)
    {a:ℂ} (ha:a∈S) {x:ℂ} (hx:(criticalIter d (c a))^[n] x=g a):
    ∃ R:ℂ→ℂ,DifferentiableOn ℂ R S∧R a=x∧∀s∈S,(criticalIter d (c s))^[n] (R s)=g s:=by
  induction n generalizing g with
  | zero=>exact ⟨g,hg,by simpa using hx.symm,by simp⟩
  | succ n ih=>
    let z₀:ℂ:=(criticalIter d (c a))^[n] x
    have hz:z₀^d=g a-c a:=by
      rw [iterate_succ_apply'] at hx
      change z₀^d+c a=g a at hx
      exact eq_sub_iff_add_eq.2 hx
    have h0:∀s∈S,g s-c s≠0:=fun s hs he=>
      avoids_criticalValue_of_avoids_iterate hd (hAvoid s hs) (sub_eq_zero.1 he)
    haveI:ContractibleSpace S:=hSc.contractibleSpace ⟨a,ha⟩
    have hsim:IsSimplyConnected S:=by unfold IsSimplyConnected;infer_instance
    obtain ⟨q,hqc,hqP,hq0⟩:=exists_holomorphic_root_normalized hd hS hsim (hg.sub hc) h0 ha hz
    have hqEq:∀s∈S,criticalIter d (c s) (q s)=g s:=by
      intro s hs
      change q s^d+c s=g s
      rw [hqP s hs,Pi.sub_apply,sub_add_cancel]
    have hqAvoid:∀s∈S,q s∉criticalValueSet d (c s) n:=
      fun s hs=>preimage_avoids_earlier (hAvoid s hs) (hqEq s hs)
    obtain ⟨R,hRc,hR0,hRP⟩:=ih hqc hqAvoid hq0.symm
    refine ⟨R,hRc,hR0,fun s hs=>?_⟩
    rw [iterate_succ_apply',hRP s hs,hqEq s hs]

/-- A continuous actual root over a convex parameter set is
automatically holomorphic if its target is and all fibers are regular. -/
theorem actual_root_holo_of_continuous {d n:ℕ}(hd:0<d){S:Set ℂ}
    (hS:IsOpen S)(hSc:Convex ℝ S){c g R:ℂ→ℂ}
    (hc:DifferentiableOn ℂ c S)(hg:DifferentiableOn ℂ g S)
    (hR:ContinuousOn R S)
    (hAvoid:∀s∈S,g s∉criticalValueSet d (c s) n)
    (hEq:∀s∈S,(criticalIter d (c s))^[n] (R s)=g s):
    DifferentiableOn ℂ R S:=by
  rcases S.eq_empty_or_nonempty with hE|⟨a,ha⟩
  · rw [hE];exact differentiableOn_empty
  obtain ⟨Q,hQ,hQ0,hQE⟩:=actual_holomorphic_iterate_root_convex hd n hS hSc hc hg hAvoid ha (hEq a ha)
  have he:=moving_iterate_roots_eqOn hd n hSc.isPreconnected hc.continuousOn hR hQ.continuousOn
    hEq hQE hAvoid ha hQ0.symm
  exact hQ.congr he
end GeneralMultibrot.UnboundedActualTailRootHolo
