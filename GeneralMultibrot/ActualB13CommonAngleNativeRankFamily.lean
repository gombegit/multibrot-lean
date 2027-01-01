/- Choose the SAME zero-residue landing angle and retained raw
rectangle/census at each stage before any access or metric path.
The forward phase determines native labels, independently of
the physical next petal. All true rank comparisons can therefore
use one registry for the common angle (and E_step remains possible).
Source-only. -/
module
public import GeneralMultibrot.ActualB13NativeRankResidueFamily
public import GeneralMultibrot.ActualB13FullPartialChildParentPrescribedNative
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.LittleReturnGeometry (littleFill)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
set_option maxHeartbeats 5500000

structure CommonAngleNativeRankStage
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    (Emax Kshift:ℝ)(n:ℕ)(α:ℝ) where
  rectangle:RetainedActualB10PinRectangle X n α Emax
  census:RawRankCensus hd c (T.p (n+1)) (T.cell (n+1)).y (T.cell (n+1)).A (T.cell (n+1)).B 1
    (criticalIter d c '' littleFill (T.L (n+1))) ((T.cell (n+1)).W ⟨0,T.p_pos _⟩)
  rank:Fin d
  label:∀i:Fin (T.p n),Fin (T.q n)→Fin (T.q (n+1))
  labelPhase:∀i j,phaseAngle ((d:ℝ)^((T.child n i j).val)*α)=
      phaseAngle ((V.full (n+1) (T.child n i j)).data.outer.Θ (label i j))
  step:∀i j,SelectedNativeRankStepData X Emax Kshift n i j (label i j)
  sameAngle:∀i j,(step i j).angle=α
  sameRectangle:∀i j,HEq (step i j).rectangle rectangle
  sameCensus:∀i j,(step i j).census=census
  sameRank:∀i j,(step i j).rank=rank

theorem actual_common_angle_native_rank_family
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    (hm:0<m)(hH:0<H)(hC:0≤C)(hCx:0≤Cx)
    (A:ℕ→ℝ)(hA:∀n,A n∈landingAngles d hd c (T.cell (n+2)).y):
    ∃Emax Kshift:ℝ,0≤Emax∧0≤Kshift∧
      Nonempty (∀n,CommonAngleNativeRankStage X Emax Kshift n (A n)):=by
  obtain ⟨δ,hδ,hδAll⟩:=actual_retained_uniform_child_hole_diameter V
  obtain ⟨Emax,hE,hR⟩:=actual_retained_B10_pin_rectangle X hm hH hC
  let Kshift:=max 0 (2*(Real.log 2+1-Real.log (δ/4))*
            Real.exp (C+max (Emax+Emax+2*(max C C')+Real.pi*(d:ℝ)/m) Cx))/Real.pi
  have hK:0≤Kshift:=by dsimp[Kshift];positivity
  have hF(n:ℕ):Nonempty (CommonAngleNativeRankStage X Emax Kshift n (A n)):=by
    obtain ⟨R⟩:=hR n (A n) (hA n)
    obtain ⟨Census,hCyc,zret,Base,hzc,hzm,hzP,hzLim,Ord,k,hLU,hUV,hShift,G₀,hG₀Low,hAll⟩:=
      actual_retained_full_partial_child_parent_prescribed_native R hm hC hCx hE hδ hδAll (hA n)
    have hLabel(i:Fin (T.p n))(j:Fin (T.q n)):
        ∃u:Fin (T.q (n+1)),phaseAngle ((d:ℝ)^((T.child n i j).val)*A n)=
            phaseAngle ((V.full (n+1) (T.child n i j)).data.outer.Θ u):=by
      let e:=(T.child n i j).val
      let M:=(V.full (n+1) (T.child n i j)).data.outer
      have hLand:((d:ℝ)^e*A n)∈landingAngles d hd c ((criticalIter d c)^[e] (T.cell (n+2)).y):=
        GeneralMultibrot.ActualRawStripNesting.actual_ray_shift_lands (k:=e) hd hc.1 (hA n)
      exact (V.full (n+1) (T.child n i j)).data.hCov _ hLand
    choose label hLabelPhase using hLabel
    have hStep(i:Fin (T.p n))(j:Fin (T.q n)):
        ∃D:SelectedNativeRankStepData X Emax Kshift n i j (label i j),
          D.angle=A n∧HEq D.rectangle R∧D.census=Census∧D.rank=k:=by
      obtain ⟨J,Jchild,G,hJd,hJm,hJ0,hReturn,hForward,hChildd,hChildm,hChild0,hSquare,
        ζ,hζm,hζc,hζ0,hζDeck,hζLim,hζP,hSafe,hGd,hGm,hGnear,hSheet,hGphys,hNative,hG1,hLow,r,hr,hProj,η,hη,hParent⟩:=
        hAll i j
      obtain ⟨l,hl,hL⟩:=hNative (label i j) (hLabelPhase i j)
      let D:SelectedNativeRankStepData X Emax Kshift n i j (label i j):=
        ⟨A n,hA n,R,Census,hCyc,k,hLU,hUV,G,hGd,hGm,hGphys,l,hl,hL,r,hr,hProj,η,hη,hParent⟩
      exact ⟨D,rfl,HEq.rfl,rfl,rfl⟩
    choose D hD using hStep
    exact ⟨⟨R,Census,k,label,hLabelPhase,D,fun _ _=>(hD _ _).1,fun _ _=>(hD _ _).2.1,
      fun _ _=>(hD _ _).2.2.1,fun _ _=>(hD _ _).2.2.2⟩⟩
  exact ⟨Emax,Kshift,hE,hK,⟨fun n=>Classical.choice (hF n)⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
