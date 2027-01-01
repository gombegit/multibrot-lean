/- Actual time-motion transport of an entire prescribed path lift:
the cumulative hyperbolic cost is linear in the original physical
puncture-relative length. This supplies a true motion stage of §10.5. -/
module
public import GeneralMultibrot.MotionRelativeSubdivision
public import GeneralMultibrot.UnboundedPunctureCharts
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ENNReal
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedPunctureCharts (lift_eq)
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1600000

theorem actual_motion_relative_passage :
    ∃ C:ℝ,0<C∧∀ (M:GeneralMultibrot.Slod.Motion)
      (E:Set ℂ),E.Finite→E.Nonempty→∀ s:ℂ,‖s‖≤1/2→
      ∀ Q:ℂ→ℂ,Univ (M.H s '' E)ᶜ Q→
      ∀ γ:ℝ→ℂ,LocallyLipschitz γ→(∀ t∈Icc (0:ℝ) 1,γ t∉E)→
      ∀ ℓ:ℝ,0≤ℓ→len (ed E) γ 0 1≤ENNReal.ofReal ℓ→
      ∀ U:ℝ→ℂ,ContinuousOn U (Icc (0:ℝ) 1)→
        (∀ t∈Icc (0:ℝ) 1,‖U t‖<1∧Q (U t)=M.H s (γ t))→
      dd (U 0) (U 1)≤C*(1+ℓ):=by
  obtain ⟨δ,hδ,hδ1,hPass⟩:=actual_motion_subdivided_passage
  let C:ℝ:=(1+4/δ)*Real.log 3
  have hLog:0<Real.log 3:=Real.log_pos (by norm_num)
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro M E hEf hEn s hs Q hQ γ hγ hAvoid ℓ hℓ hLen U hUc hU
  obtain ⟨N,hN,t,ht,ht0,htN,hTB,hRel⟩:=relative_subdivision hEf hEn hγ hAvoid hℓ hδ hδ1 hLen
  let v:ℕ→unitInterval→ℝ:=fun i a=>t i+(t (i+1)-t i)*(a:ℝ)
  have hv:∀ i a,v i a∈Icc (t i) (t (i+1)):=by
    intro i a
    have hmono:=ht (Nat.le_succ i)
    dsimp [v]
    constructor <;> nlinarith [a.property.1,a.property.2]
  have hv01:∀ i a,v i a∈Icc (0:ℝ) 1:=fun i a=>
    ⟨(hTB i).1.trans (hv i a).1,(hv i a).2.trans (hTB (i+1)).2⟩
  have hv0:∀ i,v i 0=t i:=by simp [v]
  have hv1:∀ i,v i 1=t (i+1):=by intro i;dsimp [v];ring
  have hvc:∀ i,Continuous (v i):=by intro i;dsimp [v];fun_prop
  let c:ℕ→unitInterval→ℂ:=fun i a=>γ (v i a)
  have hc:∀ i,Continuous (c i):=fun i=>hγ.continuous.comp (hvc i)
  have hc0:∀ i,c i 0∉E:=fun i=>hAvoid _ (hv01 i 0)
  have hCJ:∀ i,c i 1=c (i+1) 0:=by intro i;dsimp [c];rw [hv1,hv0]
  have hsmall:∀ i a,‖c i a-c i 0‖≤δ*infDist (c i 0) E:=by
    intro i a
    dsimp [c]
    rw [hv0]
    exact hRel i _ (hv i a)
  have h0:‖U 0‖<1:=(hU 0 (by simp)).1
  have h0eq:Q (U 0)=M.H s (c 0 0):=by
    dsimp [c]
    rw [hv0,ht0]
    exact (hU 0 (by simp)).2
  obtain ⟨x,l,hx0,hxU,hl,hBound⟩:=hPass M E hEf hEn s hs Q hQ c hc hc0 hCJ hsmall (U 0) h0 h0eq
  have hx:∀ i,x i=U (t i):=by
    intro i
    induction i with
    | zero => rw [hx0,ht0]
    | succ i ih =>
      have huC:Continuous (U∘v i):=hUc.comp_continuous (hvc i) (hv01 i)
      have hE:∀ a:unitInterval,l i a=U (v i a):=by
        intro a
        apply lift_eq (q:=Q) isPreconnected_univ (hl i).1.continuousOn huC.continuousOn
          (fun a _=>hQ.inj_near ((hl i).2.2.2 a).1)
          (fun a _=>(((hl i).2.2.2 a).2).trans ((hU _ (hv01 i a)).2).symm)
          (mem_univ (0:unitInterval)) ?_ a (mem_univ _)
        rw [(hl i).2.1,ih,Function.comp_apply,hv0]
      have hEnd:=hE 1
      rwa [(hl i).2.2.1,hv1] at hEnd
  have hEnd:=hBound N
  rw [hx N,htN] at hEnd
  calc dd (U 0) (U 1)≤(N:ℝ)*Real.log 3:=hEnd
    _≤(4*ℓ/δ+1)*Real.log 3:=mul_le_mul_of_nonneg_right hN hLog.le
    _≤((1+4/δ)*(1+ℓ))*Real.log 3:=by
      apply mul_le_mul_of_nonneg_right _ hLog.le
      rw [show 4*ℓ/δ=(4/δ)*ℓ by ring]
      nlinarith [div_nonneg (show 0≤(4:ℝ) by norm_num) hδ.le,hℓ]
    _=C*(1+ℓ):=by dsimp [C];ring
end GeneralMultibrot.ActualMotionQuasisymmetry
