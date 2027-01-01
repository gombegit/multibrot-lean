/- A finite primitive/mixed prefix causes no period-normalization
assumption in bounded satellite GR: straighten its genuine last
return once, then transport the complete actual infinite Stage tail
to a period-one model with exactly the same relative denominator
sequence. No symbolic tuning or arbitrary choice of physical center. -/
module
public import GeneralMultibrot.ActualGRBoundedTowerShift
public import GeneralMultibrot.ActualPairedPhysicalStageTower
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualGRModelStageRealization
open GeneralMultibrot.ActualGRStageZeroAnchors GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualGRLocalControlledReturn
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualHybridRepellingInfiniteTransfer
namespace GeneralMultibrot.ActualGRArbitraryBaseTower
set_option maxHeartbeats 2000000

/-- Forget only the auxiliary parent/second-parameter fields of the
actual paired physical tower, without altering any Stage. -/
def boundedTowerOfPhysicalTower {d:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}{b:ℕ}
    (T:PhysicalTower d hd E c e 1)(hB:∀i,T.q i≤b):BoundedTower hd E c b:=
  ⟨towerPeriod 1 T.q,T.q,rfl,fun _=>rfl,fun i=>⟨(T.stage i).S.q_ge,hB i⟩,
    fun i=>(T.stage i).S⟩

lemma towerPeriod_factor (p:ℕ)(q:ℕ→ℕ)(i:ℕ):
    p*towerPeriod 1 q i=towerPeriod p q i:=by
  induction i with
  | zero=>simp[towerPeriod]
  | succ i ih=>simp only [towerPeriod,←mul_assoc,ih]

/-- One fixed arbitrary marked return admits the genuine global
controlled chart from the already verified local construction, by
taking its actual one-point parameter carrier. -/
theorem actual_pointwise_global_return {d p:ℕ}(hd:2≤d)(hp:0<p){c:ℂ}
    (P:MarkedReturnData d p c):
    ∃ Δ≥1,Nonempty (ControlledReturn d p c (littleFill P.L) P.L.V Δ):=by
  let X:Set ℂ:={c}
  let u:X:=⟨c,by simp[X]⟩
  let K:X→Set ℂ:=fun _=>littleFill P.L
  have hReturns:∀x:X,∃ R:MarkedReturnData d p (x:ℂ),littleFill R.L=K x:=by
    rintro ⟨x,hx⟩
    have hx':x=c:=by simpa[X] using hx
    subst x
    exact ⟨P,rfl⟩
  have hN:∀ᶠ x:X in 𝓝 u,K x⊆P.L.U:=Filter.Eventually.of_forall (fun _=>littleFill_subset_U P.L)
  obtain ⟨Δ,hΔ,hA⟩:=actual_local_controlled_return hd hp u P K hReturns hN
  exact ⟨Δ,hΔ,hA.self_of_nhds⟩

/-- The actual critical-zero fills of an arbitrary-base physical
tower are genuinely nested. -/
lemma actual_arbitrary_base_zero_nested {d p:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    (hE:∀c,E.chart c=parameterPhi d hd c)(T:PhysicalTower d hd E c e p):
    Antitone (fun i:ℕ=>stageZeroSurvivor (T.stage i).S c):=by
  apply antitone_nat_of_succ_le
  intro i
  exact actual_consecutive_stage_zero_survivors_nested hd E hE (T.stage i).S (T.stage (i+1)).S

/-- Exact arbitrary-base reduction: the fixed genuine old return
at the end of any finite prefix is straightened only once. ALL
actual descendant marked Stage fills are transported to a true
period-one model and retain their full relative denominators. -/
theorem actual_arbitrary_base_model_tower {d p:ℕ}(hd:2≤d)(hp:0<p)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {c e:ℂ}(hc:c∈RepellingInfinite d){b:ℕ}
    (T:PhysicalTower d hd E c e p)(hB:∀i,T.q i≤b)
    (P:MarkedReturnData d p c)
    (hInit:stageZeroSurvivor (T.stage 0).S c⊆littleFill P.L):
    ∃ Δ≥1,∃G:ControlledReturn d p c (littleFill P.L) P.L.V Δ,
      G.a∈RepellingInfinite d ∧
      ∃ T':BoundedTower hd E G.a b,T'.relative=T.q ∧
        T'.period=towerPeriod 1 T.q ∧
        ∀i,T'.zero i=G.J '' stageZeroSurvivor (T.stage i).S c:=by
  obtain ⟨Δ,hΔ,⟨G⟩⟩:=actual_pointwise_global_return hd hp P
  let Q:=G.R
  let J:=G.J
  let a:=G.a
  have ha:=actual_straightened_parameter_repellingInfinite hd hp hc G.aM Q.L Q.zero G.zero
    J.continuous.continuousOn J.injective.injOn Q.L.Uopen (littleFill_subset_U Q.L) (subset_refl _)
    G.conjugacy (by rw [G.fillEq];exact G.fillImage) (fun W hWo _=>J.isOpenMap W hWo)
  have hNest:=actual_arbitrary_base_zero_nested hE T
  have hAll(i:ℕ):stageZeroSurvivor (T.stage i).S c⊆littleFill Q.L:=by
    rw [G.fillEq]
    exact (hNest (Nat.zero_le i)).trans hInit
  have hPrev(i:ℕ):
    ∃ Old:MarkedReturnData d (p*towerPeriod 1 T.q i) c,
      stageZeroSurvivor (T.stage i).S c⊆littleFill Old.L ∧ littleFill Old.L⊆littleFill Q.L:=by
    cases i with
    | zero =>
      have he:p*towerPeriod 1 T.q 0=p:=by simp[towerPeriod]
      let W:MarkedReturnData d (p*towerPeriod 1 T.q 0) c:=he.symm ▸ Q
      have hW:littleFill W.L=littleFill Q.L:=markedReturn_cast_fill_eq he.symm Q
      refine ⟨W,?_ ,?_⟩
      · rw [hW];exact hAll 0
      · rw [hW]
    | succ k =>
      let S:Stage hd E c (towerPeriod p T.q k) (T.q k):=(T.stage k).S
      obtain ⟨R,hR,_⟩:=actual_stage_zero_return_divider hd E hE S
      have hr:towerPeriod p T.q k*T.q k=p*towerPeriod 1 T.q (k+1):=(towerPeriod_factor p T.q (k+1)).symm
      let W:MarkedReturnData d (p*towerPeriod 1 T.q (k+1)) c:=hr ▸ R
      have hW:littleFill W.L=stageZeroSurvivor S c:=(markedReturn_cast_fill_eq hr R).trans hR
      refine ⟨W,?_ ,?_⟩
      · rw [hW];exact hNest (Nat.le_succ k)
      · rw [hW];exact hAll k
  have hEach(i:ℕ):∃ S:Stage hd E a (towerPeriod 1 T.q i) (T.q i),
    stageZeroSurvivor S a=J '' stageZeroSurvivor (T.stage i).S c:=by
    let m:=towerPeriod 1 T.q i
    let q:=T.q i
    have hpm:p*m=towerPeriod p T.q i:=towerPeriod_factor p T.q i
    have hm:0<m:=by
      have h:=((T.stage i).S.xExact.1)
      rw [←hpm] at h
      exact Nat.pos_of_ne_zero (fun he=>by rw [he,mul_zero] at h;omega)
    let C:Stage hd E c (p*m) q:=hpm.symm ▸ (T.stage i).S
    obtain ⟨Child,hChild,x,hx,hPer,A,B,hA,hB,hNe,hAP,hAM⟩:=actual_stage_zero_return_divider hd E hE C
    have hChildEq:littleFill Child.L=stageZeroSurvivor (T.stage i).S c:=
      hChild.trans (stage_cast_parent_survivor_eq hpm.symm (T.stage i).S)
    obtain ⟨Old,hCO₀,hOQ⟩:=hPrev i
    have hCO:littleFill Child.L⊆littleFill Old.L:=hChildEq.symm ▸ hCO₀
    obtain ⟨_,S,hS⟩:=actual_transport_deeper_stage hd hp hm (T.stage i).S.q_ge E hE hc Q Old Child
      hOQ hCO hx hPer hA hB hNe hAP hAM G.aM J G.zero G.conjugacy (by rw [G.fillEq];exact G.fillImage)
    exact ⟨S,by rwa [hChildEq] at hS⟩
  choose S hS using hEach
  let T':BoundedTower hd E a b:=⟨towerPeriod 1 T.q,T.q,rfl,fun _=>rfl,
    fun i=>⟨(T.stage i).S.q_ge,hB i⟩,S⟩
  exact ⟨Δ,hΔ,G,ha,T',rfl,rfl,hS⟩
end GeneralMultibrot.ActualGRArbitraryBaseTower
