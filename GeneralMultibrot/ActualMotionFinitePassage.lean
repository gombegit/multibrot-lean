/- The actual motion lifts each relative-ball subdivision of a path
with a uniformly bounded hyperbolic endpoint cost. The subdivision
count is explicit: no fixed bound on the total path is postulated. -/
module
public import GeneralMultibrot.ActualMotionLiftStep
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1500000

theorem actual_motion_subdivided_passage :
    ∃ δ:ℝ,0<δ∧δ≤1∧∀ (M:GeneralMultibrot.Slod.Motion)
      (E:Set ℂ),E.Finite→E.Nonempty→∀ s:ℂ,‖s‖≤1/2→
      ∀ Q:ℂ→ℂ,Univ (M.H s '' E)ᶜ Q→
      ∀ c:ℕ→unitInterval→ℂ,(∀ i,Continuous (c i))→
      (∀ i,c i 0∉E)→(∀ i,c i 1=c (i+1) 0)→
      (∀ i t,‖c i t-c i 0‖≤δ*infDist (c i 0) E)→
      ∀ v:ℂ,‖v‖<1→Q v=M.H s (c 0 0)→
      ∃ x:ℕ→ℂ,∃ l:ℕ→unitInterval→ℂ,
      x 0=v∧(∀ i,‖x i‖<1∧Q (x i)=M.H s (c i 0))∧
      (∀ i,Continuous (l i)∧l i 0=x i∧l i 1=x (i+1)∧
        (∀ t,‖l i t‖<1∧Q (l i t)=M.H s (c i t)))∧
      ∀ k:ℕ,dd v (x k)≤(k:ℝ)*Real.log 3 := by
  obtain ⟨δ,hδ,hδ1,hRel⟩:=actual_motion_relative_ball
  refine ⟨δ,hδ,hδ1,?_⟩
  intro M E hE hEn s hs Q hQ c hc hc0 hjoin hsmall v hv hve
  let W:=M.H s '' E
  have hWc:W.Finite:=hE.image _
  have hWne:W.Nonempty:=hEn.image _
  let a:=fun i=>M.H s (c i 0)
  have ha:∀ i,a i∉W:=by
    intro i he
    obtain ⟨b,hb,hbe⟩:=he
    exact hc0 i ((M.H s).injective hbe.symm ▸ hb)
  let V:=fun i:ℕ=>{z:ℂ // ‖z‖<1∧Q z=a i}
  have hNext:∀ i:ℕ,∀ v:V i,∃ w:V (i+1),∃ l:unitInterval→ℂ,
      Continuous l∧l 0=v.val∧l 1=w.val∧
      (∀ t,‖l t‖<1∧Q (l t)=M.H s (c i t))∧dd v.val w.val≤Real.log 3:=by
    intro i v
    let r:=infDist (a i) W
    have hr:0<r:=(hWc.isClosed.notMem_iff_infDist_pos hWne).1 (ha i)
    have hBall:ball (a i) r⊆Wᶜ:=by
      intro z hz hzW
      exact (not_lt_of_ge (infDist_le_dist_of_mem hzW)) (by rw [dist_comm];exact hz)
    have hCb:∀ t,‖M.H s (c i t)-a i‖≤r/2:=fun t=>hRel M E hEn _ _ (hsmall i t) s hs
    obtain ⟨l,hl,h0,hL,hdd⟩:=actual_half_ball_path_lift hQ hr hBall
      (fun t=>M.H s (c i t)) ((M.H s).continuous.comp (hc i)) rfl hCb v.property.1 v.property.2
    have hw:Q (l 1)=a (i+1):=by rw [(hL 1).2,hjoin i]
    refine ⟨⟨l 1,(hL 1).1,hw⟩,l,hl,h0,rfl,hL,hdd⟩
  choose! next lift hCont hL0 hL1 hLift hDD using hNext
  let x':∀ i,V i:=fun i=>Nat.rec (motive:=V) ⟨v,hv,hve⟩ (fun i u=>next i u) i
  let x:ℕ→ℂ:=fun i=>(x' i).val
  let l:ℕ→unitInterval→ℂ:=fun i=>lift i (x' i)
  refine ⟨x,l,rfl,fun i=>(x' i).property,?_,?_⟩
  · intro i
    exact ⟨hCont i (x' i),hL0 i (x' i),hL1 i (x' i),hLift i (x' i)⟩
  · intro k
    induction k with
    | zero => simp [x,x',dd_self]
    | succ k ih =>
      have h:=dd_tri hv (x' k).property.1 (x' (k+1)).property.1
      have hstep:dd (x k) (x (k+1))≤Real.log 3:=hDD k (x' k)
      have:=h.trans (add_le_add ih hstep)
      push_cast
      linarith
end GeneralMultibrot.ActualMotionQuasisymmetry
