/- The finite-label part of the degree-independent PieceQc argument.
The bounded fiber is finite in the *literal fixed universal cover*;
there is no replacing marks by angular labels or winding numbers. -/
module
public import GeneralMultibrot.UnboundedMotionLiftCompare
public import GeneralMultibrot.ActualB10DiskBridge
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualB10BoundedPathClass
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 3000000

/-- A genuine fixed-cover fiber in a bounded hyperbolic disk is finite. -/
theorem actual_bounded_disk_fiber_finite {O:Set ℂ}{p:ℂ→ℂ}(hp:Univ O p)
    (C:ℝ)(a:ℂ):{u:ℂ|‖u‖<1∧dd 0 u≤C∧p u=a}.Finite:=by
  classical
  obtain ⟨r,hr,hn⟩:=norm_le_of_dd (R:=0) (S:=C) one_pos
  let S:=closedBall (0:ℂ) r∩p⁻¹' {a}
  have hsub:closedBall (0:ℂ) r⊆ball 0 1:=closedBall_subset_ball hr
  have hSclosed:IsClosed S:=(hp.diff.continuousOn.mono hsub).preimage_isClosed_of_isClosed
    isClosed_closedBall isClosed_singleton
  have hScompact:IsCompact S:=(isCompact_closedBall _ _).of_isClosed_subset hSclosed inter_subset_left
  have hU:∀x:S,∃U:Set ℂ,IsOpen U∧(x:ℂ)∈U∧InjOn p U:=by
    intro x
    exact hp.inj_near (mem_ball1.1 (hsub x.2.1))
  choose U hUo hUx hUi using hU
  have hCov:S⊆⋃x:S,U x:=fun x hx=>mem_iUnion.2 ⟨⟨x,hx⟩,hUx ⟨x,hx⟩⟩
  obtain ⟨J,hJ⟩:=hScompact.elim_finite_subcover U hUo hCov
  have hSfin:S.Finite:=(J.finite_toSet.image (fun x:S=>(x:ℂ))).subset (by
    intro x hx
    obtain ⟨y,hy⟩:=mem_iUnion.1 (hJ hx)
    obtain ⟨hyJ,hyU⟩:=mem_iUnion.1 hy
    have he:p y=p x:=(y.2.2.trans hx.2.symm)
    exact ⟨y,hyJ,hUi y (hUx y) hyU he⟩)
  refine hSfin.subset ?_
  intro u hu
  exact ⟨mem_closedBall_zero_iff.2 (hn 0 u (by simp) hu.1 hu.2.1),hu.2.2⟩

/-- A map between genuine disk covers with a uniform bound for
short steps on the prescribed hyperbolic ball preserves bounded
based endpoints. This is the finite-chain part of the blueprint,
reusing the already proved actual B10 chain lemma. -/
theorem actual_bounded_based_lift_of_short_steps (C:ℝ)(hC:0≤C)
    {ε:ℝ}(hε:0<ε)(L:ℝ)(hL:0≤L):∃B:ℝ,∀T:ℂ→ℂ,
    MapsTo T (ball 0 1) (ball 0 1)→T 0=0→
    (∀x y:ℂ,‖x‖<1→‖y‖<1→dd 0 x≤C→dd 0 y≤C→dd x y≤ε→dd (T x) (T y)≤L)→
    ∀u:ℂ,‖u‖<1→dd 0 u≤C→dd 0 (T u)≤B:=by
  obtain ⟨k,hk⟩:=br_chain C hε
  refine ⟨(k:ℝ)*L,?_⟩
  intro T hT h0 hStep u hu huc
  let R:ℂ→ℂ→Prop:=fun x y=>y=T x
  have hR:∀x:ℂ,‖x‖<1→∃x',R x x':=fun x _=>⟨T x,rfl⟩
  have hbr:∀x y x' y':ℂ,‖x‖<1→‖y‖<1→dd 0 x≤C→dd 0 y≤C→dd x y≤ε→R x x'→R y y'→
      Br id (ball 0 1) L x' y':=by
    intro x y x' y' hx hy hxc hyc hxy he hf
    change x'=T x at he
    change y'=T y at hf
    subst x';subst y'
    let g:ℝ→ℂ:=fun t=>T x+(t:ℂ)*(T y-T x)
    have hg:Continuous g:=by dsimp[g];fun_prop
    have hm:MapsTo g (Icc 0 1) (ball 0 1):=segment_maps (hT (mem_ball1.2 hx)) (hT (mem_ball1.2 hy))
    have hg0:g 0=T x:=by simp[g]
    have hg1:g 1=T y:=by simp[g]
    refine ⟨g,⟨hg.continuousOn,hm,hg0,hg1⟩,?_⟩
    apply bp_map differentiableOn_id (mapsTo_id _) hg.continuousOn hm
    rw[hg0,hg1]
    exact hStep x y hx hy hxc hyc hxy
  obtain ⟨g,hg,hgb⟩:=hk id (ball 0 1) R L hL hR hbr 0 u (T 0) (T u)
    (by simp) hu (by simpa only[dd_self] using hC) huc rfl rfl
  have hp:Univ (ball (0:ℂ) 1) id:=⟨differentiableOn_id,mapsTo_id _,by simp,
    fun f hf hm a ha b hb he=>⟨f,hf,hm,by simp,he.symm⟩⟩
  have hLift:LiftPath id (id∘g) g:=⟨hg.1,hg.2.1,by simp⟩
  have H:=hgb.2.2 id hp g hLift
  simpa only[hg.2.2.1,hg.2.2.2,h0] using H

end GeneralMultibrot.ActualB14PieceQc
