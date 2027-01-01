/- Actual collision-free holomorphic motion of the full finite
preimage of the marked cap target curve, together with true moving
marks. No presumed quadratic root chart. -/
module
public import GeneralMultibrot.PrecriticalFreeProfiles
public import GeneralMultibrot.ActualMarkedMotionFamily
public import GeneralMultibrot.PolynomialCovering
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.PrecriticalFreeProfiles
open GeneralMultibrot.ActualMarkedMotionFamily GeneralMultibrot.Slod
namespace GeneralMultibrot.UnboundedActualCapMotionLift
set_option maxHeartbeats 2400000

/-- Holomorphic continuation of every prescribed actual iterate
preimage of a moving target throughout a parameter disk. -/
theorem actual_holomorphic_iterate_root {d:ℕ} (hd:0<d) (n:ℕ)
    {c g:ℂ→ℂ} (hc:DifferentiableOn ℂ c (ball 0 1)) (hg:DifferentiableOn ℂ g (ball 0 1))
    (hAvoid:∀ s∈ball (0:ℂ) 1,g s∉criticalValueSet d (c s) n)
    {x:ℂ} (hx:(criticalIter d (c 0))^[n] x=g 0):
    ∃ R:ℂ→ℂ,DifferentiableOn ℂ R (ball 0 1)∧R 0=x∧
      ∀ s∈ball (0:ℂ) 1,(criticalIter d (c s))^[n] (R s)=g s:=by
  induction n generalizing g with
  | zero=>exact ⟨g,hg,by simpa using hx.symm,by simp⟩
  | succ n ih=>
    let z₀:ℂ:=(criticalIter d (c 0))^[n] x
    have hz:z₀^d=g 0-c 0:=by
      rw [iterate_succ_apply'] at hx
      change z₀^d+c 0=g 0 at hx
      exact eq_sub_iff_add_eq.2 hx
    letI:ContractibleSpace (ball (0:ℂ) 1):=(convex_ball _ _).contractibleSpace ⟨0,mem_ball_self one_pos⟩
    have hsim:IsSimplyConnected (ball (0:ℂ) 1):=by unfold IsSimplyConnected;infer_instance
    have h0:∀s∈ball (0:ℂ) 1,g s-c s≠0:=fun s hs he=>avoids_criticalValue_of_avoids_iterate hd (hAvoid s hs) (sub_eq_zero.1 he)
    obtain ⟨q,hqd,hqP,hq0⟩:=exists_holomorphic_root_normalized hd isOpen_ball hsim (hg.sub hc) h0 (mem_ball_self one_pos) hz
    have hqEq:∀s∈ball (0:ℂ) 1,criticalIter d (c s) (q s)=g s:=by
      intro s hs
      change q s^d+c s=g s
      rw [hqP s hs,Pi.sub_apply,sub_add_cancel]
    have hqAvoid:∀s∈ball (0:ℂ) 1,q s∉criticalValueSet d (c s) n:=
      fun s hs=>preimage_avoids_earlier (hAvoid s hs) (hqEq s hs)
    obtain ⟨R,hRd,hR0,hRP⟩:=ih hqd hqAvoid hq0.symm
    refine ⟨R,hRd,hR0,fun s hs=>?_⟩
    rw [iterate_succ_apply',hRP s hs,hqEq s hs]

/-- Full actual marked preimage motion and the simultaneously moving
punctures. The target and marked-family avoidance is explicit:
there is no unidentified geometric preimage class. -/
theorem actual_cap_marked_motion {d:ℕ} (hd:0<d) (n:ℕ) {c:ℂ→ℂ}
    (hc:DifferentiableOn ℂ c (ball 0 1))
    {ι ιW:Type*} (g:ι→ℂ→ℂ) (w:ιW→ℂ→ℂ)
    (hg:∀i,DifferentiableOn ℂ (g i) (ball 0 1))
    (hw:∀i,DifferentiableOn ℂ (w i) (ball 0 1))
    (hgi:∀ i j,∀s∈ball (0:ℂ) 1,g i s=g j s→EqOn (g i) (g j) (ball 0 1))
    (hwi:∀ i j,∀s∈ball (0:ℂ) 1,w i s=w j s→EqOn (w i) (w j) (ball 0 1))
    (hCrit:∀ i,∀s∈ball (0:ℂ) 1,g i s∉criticalValueSet d (c s) n)
    (hMark:∀ i j,∀s∈ball (0:ℂ) 1,(criticalIter d (c s))^[n] (w j s)≠g i s):
    ∃ M:Motion,
      (∀ i x,(criticalIter d (c 0))^[n] x=g i 0→∀s∈ball (0:ℂ) 1,
        (criticalIter d (c s))^[n] (M.H s x)=g i s)∧
      (∀ j,∀s∈ball (0:ℂ) 1,M.H s (w j 0)=w j s):=by
  classical
  let Y:=(i:ι) × {x:ℂ//(criticalIter d (c 0))^[n] x=g i 0}
  choose! R hRd hR0 hRE using fun i x hx=>actual_holomorphic_iterate_root hd n hc (hg i) (hCrit i) (x:=x) hx
  let A:ℂ→(ℂ→ℂ)→ℂ:=fun s f=>if s∈ball (0:ℂ) 1 then f s else 0
  let normF:(ℂ→ℂ)→ℂ→ℂ:=fun f s=>A s f
  have hnF:∀ f,EqOn (normF f) f (ball 0 1):=fun f s hs=>if_pos hs
  let Z:Set (ℂ→ℂ):=(range fun y:Y=>normF (R y.1 y.2.1))∪range (fun j:ιW=>normF (w j))
  have hRnormD:∀y:Y,DifferentiableOn ℂ (normF (R y.1 y.2.1)) (ball 0 1):=
    fun y=>(hRd y.1 y.2.1 y.2.2).congr (hnF _)
  have hWnormD:∀j,DifferentiableOn ℂ (normF (w j)) (ball 0 1):=fun j=>(hw j).congr (hnF _)
  have hEqNorm:∀ f f',EqOn f f' (ball 0 1)→normF f=normF f':=by
    intro f f' he;funext s
    by_cases hs:s∈ball (0:ℂ) 1
    · rw [hnF _ hs,hnF _ hs,he hs]
    · change (if s∈ball (0:ℂ) 1 then f s else 0)=(if s∈ball (0:ℂ) 1 then f' s else 0)
      rw [if_neg hs,if_neg hs]
  have hZD:∀f∈Z,DifferentiableOn ℂ f (ball 0 1):=by
    rintro f (⟨y,rfl⟩|⟨j,rfl⟩)
    · exact hRnormD y
    · exact hWnormD j
  have hZi:∀ f∈Z,∀f'∈Z,∀s∈ball (0:ℂ) 1,f s=f' s→f=f':=by
    intro f hf f' hf' s hs hEq
    rcases hf with ⟨y,rfl⟩|⟨j,rfl⟩
    · rcases hf' with ⟨y',rfl⟩|⟨j,rfl⟩
      · change normF (R y.1 y.2.1) s=normF (R y'.1 y'.2.1) s at hEq
        rw [hnF _ hs,hnF _ hs] at hEq
        change normF (R y.1 y.2.1)=normF (R y'.1 y'.2.1)
        have hgEq:g y.1 s=g y'.1 s:=by rw [←hRE y.1 y.2.1 y.2.2 s hs,hEq,hRE y'.1 y'.2.1 y'.2.2 s hs]
        have hg':=hgi y.1 y'.1 s hs hgEq
        apply hEqNorm
        exact moving_iterate_roots_eqOn hd n (convex_ball (0:ℂ) 1).isPreconnected hc.continuousOn
          (hRd y.1 y.2.1 y.2.2).continuousOn (hRd y'.1 y'.2.1 y'.2.2).continuousOn
          (hRE y.1 y.2.1 y.2.2)
          (fun t ht=>(hRE y'.1 y'.2.1 y'.2.2 t ht).trans (hg' ht).symm) (hCrit y.1) hs hEq
      · change normF (R y.1 y.2.1) s=normF (w j) s at hEq
        rw [hnF _ hs,hnF _ hs] at hEq
        exact False.elim (hMark y.1 j s hs (by rw [←hEq];exact hRE y.1 y.2.1 y.2.2 s hs))
    · rcases hf' with ⟨y,rfl⟩|⟨j',rfl⟩
      · change normF (w j) s=normF (R y.1 y.2.1) s at hEq
        rw [hnF _ hs,hnF _ hs] at hEq
        exact False.elim (hMark y.1 j s hs (by rw [hEq];exact hRE y.1 y.2.1 y.2.2 s hs))
      · change normF (w j) s=normF (w j') s at hEq
        rw [hnF _ hs,hnF _ hs] at hEq
        exact hEqNorm _ _ (hwi j j' s hs hEq)
  obtain ⟨M,hM⟩:=motion_of_marked_functions hZD hZi
  refine ⟨M,?_,?_⟩
  · intro i x hx s hs
    have he:=hM (normF (R i x)) (Or.inl ⟨⟨i,⟨x,hx⟩⟩,rfl⟩) s hs
    rw [hnF _ (mem_ball_self one_pos),hnF _ hs,hR0 i x hx] at he
    rw [he];exact hRE i x hx s hs
  · intro j s hs
    have he:=hM (normF (w j)) (Or.inr ⟨j,rfl⟩) s hs
    rwa [hnF _ (mem_ball_self one_pos),hnF _ hs] at he
end GeneralMultibrot.UnboundedActualCapMotionLift
