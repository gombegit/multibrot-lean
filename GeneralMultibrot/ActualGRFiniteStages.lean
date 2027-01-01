/- Actual finite-type compact parameter family for bounded first three
satellite stages. The proof counts genuine marked angular copies, not
arbitrary sets or merely hyperbolic centers of a common period. -/
module
public import GeneralMultibrot.ActualConsecutiveSatelliteChainFull
public import GeneralMultibrot.ActualEventualPhaseForbidden
public import GeneralMultibrot.ActualSatelliteCenterNarrowMembership
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualSatelliteCenterNarrowMembership
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ActualConsecutiveSatelliteChainFull
namespace GeneralMultibrot.ActualGRFiniteStages
set_option maxHeartbeats 1700000

lemma finite_phase_real_turn {P:Set ℂ}(hP:P.Finite)(a:ℝ):
    {x:ℝ | x∈Ico a (a+1)∧phaseAngle x∈P}.Finite:=by
  apply Set.Finite.of_injOn (f:=phaseAngle) (s:={x:ℝ | x∈Ico a (a+1)∧phaseAngle x∈P}) (t:=P) (fun x hx=>hx.2) _ hP
  intro x hx y hy hxy
  obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 hxy
  have h1:(-1:ℝ)<(j:ℝ):=by linarith [hx.1.1,hx.1.2,hy.1.1,hy.1.2]
  have h2:(j:ℝ)<1:=by linarith [hx.1.1,hx.1.2,hy.1.1,hy.1.2]
  have hj0:j=0:=by
    have h1':(-1:ℤ)<j:=by exact_mod_cast h1
    have h2':j<1:=by exact_mod_cast h2
    omega
  simpa [hj0] using hj

lemma finite_phase_two_turns {P:Set ℂ}(hP:P.Finite):
    {x:ℝ | x∈Ico 0 2∧phaseAngle x∈P}.Finite:=by
  refine ((finite_phase_real_turn hP 0).union (finite_phase_real_turn hP 1)).subset ?_
  intro x hx
  by_cases h:x<1
  · exact Or.inl ⟨⟨hx.1.1,by simpa using h⟩,hx.2⟩
  · exact Or.inr ⟨⟨le_of_not_gt h,by linarith [hx.1.2]⟩,hx.2⟩

/-- All genuine Stage copies at a fixed total return period. -/
def stageCopiesAt {d:ℕ}(hd:2≤d)(E:ExteriorData d)(n:ℕ):Set (Set ℂ):=
  {K|∃ a:ℂ,∃ p q:ℕ,∃ S:Stage hd E a p q,p*q=n∧K=S.copy}

/-- Finite physical copy types, with no MLC, tuning, or marked-family
uniqueness assumed. Integer turn invariance identifies equivalent marks. -/
theorem actual_stage_copies_finite_fixed_period {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    {n:ℕ}(hn:0<n):(stageCopiesAt hd E n).Finite:=by
  let P:=eventualPhaseSet d 0 n
  let R:Set ℝ:={x|x∈Ico 0 2∧phaseAngle x∈P}
  let T:Set ℂ:={c|∃ z:ℂ,PeriodicPointOfPeriod d c z n∧cycleMultiplier d c z n=1}
  have hP:P.Finite:=eventualPhaseSet_finite hd hn
  have hR:R.Finite:=finite_phase_two_turns hP
  have hT:T.Finite:=finite_parameters_of_period_multiplier hd hn 1
  let Kmap:(ℝ × ℝ) × ℂ→Set ℂ:=fun x=>actualNarrowCopy hd E n x.1.1 x.1.2 x.2
  refine (((hR.prod hR).prod hT).image Kmap).subset ?_
  rintro K ⟨a,p,q,S,hN,rfl⟩
  let j:ℤ:= -⌊S.A⌋
  let A:ℝ:=S.A+j
  let B:ℝ:=S.B+j
  have hA:A∈Ico (0:ℝ) 1:=by
    change 0≤A∧A<1
    dsimp [A,j]
    push_cast
    constructor
    · linarith [Int.floor_le S.A]
    · linarith [Int.lt_floor_add_one S.A]
  have hB:B∈Ico (0:ℝ) 2:=by
    have hBA:A<B:=by dsimp [A,B];linarith[S.AB]
    have hBA':B-A<1/2:=by dsimp[A,B];linarith[S.short]
    exact ⟨hA.1.trans hBA.le,by linarith[hA.2]⟩
  have hAp:phaseAngle A∈P:=by
    dsimp [A,P,eventualPhaseSet]
    rw [phaseAngle_add_int]
    exact ⟨norm_phaseAngle S.A,by simpa [hN] using S.AP⟩
  have hBp:phaseAngle B∈P:=by
    dsimp [B,P,eventualPhaseSet]
    rw [phaseAngle_add_int]
    exact ⟨norm_phaseAngle S.B,by simpa [hN] using S.BP⟩
  have hTr:S.r∈T:=by
    refine ⟨S.rootPoint,?_ ,?_⟩
    · rw [←hN]
      exact ⟨S.pos,(show IsPeriodicPt (criticalIter d S.r) p S.rootPoint from S.rootExact.periodic.2).mul_const q⟩
    · rw [←hN,cycleMultiplier_multiple S.rootExact.periodic q]
      exact S.rootPrimitive.pow_eq_one
  refine ⟨((A,B),S.r),⟨⟨⟨⟨hA.1,hA.2.trans (by norm_num)⟩,hAp⟩,⟨hB,hBp⟩⟩,hTr⟩,?_⟩
  change actualNarrowCopy hd E n (S.A+j) (S.B+j) S.r=S.copy
  rw [actualNarrowCopy_int_shift]
  unfold Stage.copy
  rw [hN]

/-- The literal family of all third copies from main in bounded three-step
satellite chains. All three stages are actual marked Stage data at the
same tested parameter. -/
def threeStageCopies {d:ℕ}(hd:2≤d)(E:ExteriorData d)(b:ℕ):Set (Set ℂ):=
  {K|∃ a:ℂ,∃ q₁ q₂ q₃:ℕ,
    q₁≤b∧q₂≤b∧q₃≤b∧∃ S₁:Stage hd E a 1 q₁,
    ∃ S₂:Stage hd E a (1*q₁) q₂,
    ∃ S₃:Stage hd E a ((1*q₁)*q₂) q₃,K=S₃.copy}

theorem actual_three_stage_copies_finite {d:ℕ}(hd:2≤d)(E:ExteriorData d)(b:ℕ):
    (threeStageCopies hd E b).Finite:=by
  have hFin:({n:ℕ|0<n∧n≤b^3}:Set ℕ).Finite:=(finite_Icc 1 (b^3)).subset (by intro n hn;exact ⟨hn.1,hn.2⟩)
  refine (hFin.biUnion (t:=stageCopiesAt hd E) (fun n hn=>actual_stage_copies_finite_fixed_period hd E hn.1)).subset ?_
  rintro K ⟨a,q₁,q₂,q₃,h₁,h₂,h₃,S₁,S₂,S₃,rfl⟩
  let n:=((1*q₁)*q₂)*q₃
  have hN:n≤b^3:=by
    dsimp[n];rw [one_mul,pow_succ,pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃
  exact mem_iUnion₂.2 ⟨n,⟨S₃.pos,hN⟩,a,((1*q₁)*q₂),q₃,S₃,rfl,rfl⟩

/-- Compact parameter universe for the GR three-step reference argument;
its members are actual narrow copies, not the full closed limbs. -/
theorem actual_three_stage_parameter_universe_compact {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c)(b:ℕ):
    IsCompact (⋃K∈threeStageCopies hd E b,K):=by
  apply (actual_three_stage_copies_finite hd E b).isCompact_biUnion
  rintro K ⟨a,q₁,q₂,q₃,_,_,_,S₁,S₂,S₃,rfl⟩
  exact (S₃.compact_root hE).1
/-- Every third copy is compactly contained in both earlier true open
wakes, including at its own root. Thus both earlier Stage.phase returns
are available on this whole compact reference domain. -/
theorem actual_third_copy_avoids_both_earlier_roots {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c)
    {a:ℂ}{p q s t:ℕ}(P:Stage hd E a p q)(C:Stage hd E a (p*q) s)
    (D:Stage hd E a ((p*q)*s) t):
    IsCompact D.copy ∧ D.copy⊆P.wake∩C.wake ∧
      D.copy⊆(P.copy \ {P.r})∩(C.copy \ {C.r}):=by
  obtain ⟨hCP,hCW,_⟩:=actual_consecutive_satellite_copies_nested_full hd E hE P C
  obtain ⟨hDC,hDW,_⟩:=actual_consecutive_satellite_copies_nested_full hd E hE C D
  refine ⟨(D.compact_root hE).1,fun c hc=>⟨hCW (hDC hc),hDW hc⟩,?_⟩
  intro c hc
  refine ⟨⟨hCP (hDC hc),?_⟩,⟨hDC hc,?_⟩⟩
  · intro he
    exact P.root_not_wake ((mem_singleton_iff.1 he) ▸ hCW (hDC hc))
  · intro he
    exact C.root_not_wake ((mem_singleton_iff.1 he) ▸ hDW hc)
end GeneralMultibrot.ActualGRFiniteStages
