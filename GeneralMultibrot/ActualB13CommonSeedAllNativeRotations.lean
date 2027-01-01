/- Choose the SAME zero-residue landing angle and retained raw
rectangle/census at each stage before any access or metric path.
The forward phase determines native labels, independently of
the physical next petal. All true rank comparisons can therefore
use one registry for the common angle (and E_step remains possible).
Source-only. -/
module
public import GeneralMultibrot.ActualB13CommonAngleNativeRankFamily
public import GeneralMultibrot.ActualPhaseAFlowerGrowth
public import GeneralMultibrot.ActualCoLandingPeriod
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
set_option maxHeartbeats 5500000

/-- Finite common seed rotations: one original seed phase
is carried by its true period return. These are not separately
chosen native landing angles. -/
def rotatedCommonSeed {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(A:ℕ→ℝ)(n:ℕ)(v:Fin (T.q (n+1))):ℝ:=
  (d:ℝ)^(T.p (n+1)*v.val)*A n

theorem actual_rotated_common_seed_lands
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(hc:c∈RepellingInfinite d)
    (A:ℕ→ℝ)(hA:∀n,A n∈landingAngles d hd c (T.cell (n+2)).y)
    (n:ℕ)(v:Fin (T.q (n+1))):
    rotatedCommonSeed T A n v∈landingAngles d hd c (T.cell (n+2)).y:=by
  obtain ⟨hPer,_⟩:=actual_next_state_anchor hd (T.qBound (n+1)).1 (T.yPeriod (n+1))
    (T.L (n+1)) (T.L (n+2)) (T.cell (n+1)) (T.cell (n+2))
  have hP:(criticalIter d c)^[T.p (n+1)*v.val] (T.cell (n+2)).y=(T.cell (n+2)).y:=
    (show IsPeriodicPt (criticalIter d c) (T.p (n+1)) (T.cell (n+2)).y from hPer.periodic.2).mul_const v.val
  have hLand:=GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands (k:=T.p (n+1)*v.val) hd hc.1 (hA n)
  exact hP ▸ hLand

/-- A literal global access exponent i decomposes into its
physical child residue e and rotation v. Thus its forward ray
angle comes from the common fixed seed, exactly not merely modulo. -/
theorem actual_common_seed_access_rotation
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(A:ℕ→ℝ)(n:ℕ)(κ:Fin (T.p (n+2))):
    ∃v:Fin (T.q (n+1)),∃e:Fin (T.p (n+1)),
      e.val=κ.val%T.p (n+1)∧v.val=κ.val/T.p (n+1)∧
        (d:ℝ)^e.val*rotatedCommonSeed T A n v=(d:ℝ)^κ.val*A n:=by
  let p:=T.p (n+1)
  have hp:0<p:=T.p_pos (n+1)
  have hκ:κ.val<p*T.q (n+1):=κ.isLt
  have hv:κ.val/p<T.q (n+1):=(Nat.div_lt_iff_lt_mul hp).2 (by simpa only[Nat.mul_comm] using hκ)
  let v:Fin (T.q (n+1)):=⟨κ.val/p,hv⟩
  let e:Fin p:=⟨κ.val%p,Nat.mod_lt _ hp⟩
  refine ⟨v,e,rfl,rfl,?_⟩
  have he:e.val+p*v.val=κ.val:=Nat.mod_add_div _ _
  change (d:ℝ)^e.val*((d:ℝ)^(p*v.val)*A n)=(d:ℝ)^κ.val*A n
  rw[←mul_assoc,←pow_add,he]

theorem actual_common_seed_all_rotation_rank_families
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    (hm:0<m)(hH:0<H)(hC:0≤C)(hCx:0≤Cx)
    (A:ℕ→ℝ)(hA:∀n,A n∈landingAngles d hd c (T.cell (n+2)).y):
    ∃Emax Kshift:ℝ,0≤Emax∧0≤Kshift∧
      Nonempty (∀n (v:Fin (T.q (n+1))),CommonAngleNativeRankStage X Emax Kshift n (rotatedCommonSeed T A n v)):=by
  obtain ⟨δ,hδ,hδAll⟩:=actual_retained_uniform_child_hole_diameter V
  obtain ⟨Emax,hE,hR⟩:=actual_retained_B10_pin_rectangle X hm hH hC
  let Kshift:=max 0 (2*(Real.log 2+1-Real.log (δ/4))*
            Real.exp (C+max (Emax+Emax+2*(max C C')+Real.pi*(d:ℝ)/m) Cx))/Real.pi
  have hK:0≤Kshift:=by dsimp[Kshift];positivity
  have hF(n:ℕ)(v:Fin (T.q (n+1))):Nonempty (CommonAngleNativeRankStage X Emax Kshift n (rotatedCommonSeed T A n v)):=by
    let α:=rotatedCommonSeed T A n v
    have hα:=actual_rotated_common_seed_lands T hc A hA n v
    obtain ⟨R⟩:=hR n α hα
    obtain ⟨Census,hCyc,zret,Base,hzc,hzm,hzP,hzLim,Ord,k,hLU,hUV,hShift,G₀,hG₀Low,hAll⟩:=
      actual_retained_full_partial_child_parent_prescribed_native R hm hC hCx hE hδ hδAll hα
    have hLabel(i:Fin (T.p n))(j:Fin (T.q n)):
        ∃u:Fin (T.q (n+1)),phaseAngle ((d:ℝ)^((T.child n i j).val)*α)=
            phaseAngle ((V.full (n+1) (T.child n i j)).data.outer.Θ u):=by
      let e:=(T.child n i j).val
      let M:=(V.full (n+1) (T.child n i j)).data.outer
      have hLand:((d:ℝ)^e*α)∈landingAngles d hd c ((criticalIter d c)^[e] (T.cell (n+2)).y):=
        GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands (k:=e) hd hc.1 hα
      exact (V.full (n+1) (T.child n i j)).data.hCov _ hLand
    choose label hLabelPhase using hLabel
    have hStep(i:Fin (T.p n))(j:Fin (T.q n)):
        ∃D:SelectedNativeRankStepData X Emax Kshift n i j (label i j),
          D.angle=α∧HEq D.rectangle R∧D.census=Census∧D.rank=k:=by
      obtain ⟨J,Jchild,G,hJd,hJm,hJ0,hReturn,hForward,hChildd,hChildm,hChild0,hSquare,
        ζ,hζm,hζc,hζ0,hζDeck,hζLim,hζP,hSafe,hGd,hGm,hGnear,hSheet,hGphys,hNative,hG1,hLow,r,hr,hProj,η,hη,hParent⟩:=
        hAll i j
      obtain ⟨l,hl,hL⟩:=hNative (label i j) (hLabelPhase i j)
      let D:SelectedNativeRankStepData X Emax Kshift n i j (label i j):=
        ⟨α,hα,R,Census,hCyc,k,hLU,hUV,G,hGd,hGm,hGphys,l,hl,hL,r,hr,hProj,η,hη,hParent⟩
      exact ⟨D,rfl,HEq.rfl,rfl,rfl⟩
    choose D hD using hStep
    exact ⟨⟨R,Census,k,label,hLabelPhase,D,fun _ _=>(hD _ _).1,fun _ _=>(hD _ _).2.1,
      fun _ _=>(hD _ _).2.2.1,fun _ _=>(hD _ _).2.2.2⟩⟩
  exact ⟨Emax,Kshift,hE,hK,⟨fun n v=>Classical.choice (hF n v)⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
