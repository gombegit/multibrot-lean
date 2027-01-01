/- Uniform physical GR constant over the genuine finite collection of
all three-level marked bounded-type parameter carriers, with no
dependence on arbitrary representative centers or normalized phases. -/
module
public import GeneralMultibrot.ActualGRThreeStageUniformTubing
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ActualGRMarkTypes GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualGRThreeStageUniformTubing
namespace GeneralMultibrot.ActualGRAllFiniteTypesUniform
set_option maxHeartbeats 1600000

/-- The whole finite marked type has the same actual survivor sets,
so its selected uniform distortion is intrinsic to that type. -/
theorem actual_marked_type_uniform {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c){b:ℕ}{x:Key × Key × Key}
    (hx:x∈actualThreeMarkTypes hd E b):
    ∃ Δ≥1,∀c∈keyCopy hd E x.2.2,
      Nonempty (GRStep d x.1.1 x.2.1.1 c (keyZeroSurvivor hd x.1 c)
        (keyZeroSurvivor hd x.2.1 c) Δ):=by
  obtain ⟨a,q,s,t,_,_,_,P,C,D,rfl⟩:=hx
  obtain ⟨Δ,hΔ,hAll⟩:=actual_fixed_three_stage_uniform_tubing hd E hE P C D
  refine ⟨Δ,hΔ,?_⟩
  intro c hc
  have hc':c∈D.copy:=by rwa [actual_stage_key_copy_eq] at hc
  have h:=hAll c hc'
  rw [actual_stage_key_survivor_eq,actual_stage_key_survivor_eq]
  exact h

/-- A single finite-type constant works for every actual pure
satellite tower starting at period one whose first three relative
periods satisfy 2≤q,s,t≤b, at every parameter in the full third
actual copy including its own root. -/
theorem actual_all_bounded_three_stage_uniform_tubing
    {d:ℕ}(hd:2≤d)(E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)(b:ℕ):
    ∃ Δ≥1,
      ∀ (a:ℂ)(q s t:ℕ),q≤b→s≤b→t≤b→
      ∀ (P:Stage hd E a 1 q)(C:Stage hd E a (1*q) s)(D:Stage hd E a ((1*q)*s) t),
      ∀c∈D.copy,
        Nonempty (GRStep d (1*q) ((1*q)*s) c (stageZeroSurvivor P c) (stageZeroSurvivor C c) Δ):=by
  let T:=actualThreeMarkTypes hd E b
  letI : Fintype T := (actual_three_mark_types_finite hd E b).fintype
  have hLoc(x:T):∃Δ≥1,∀c∈keyCopy hd E x.val.2.2,
    Nonempty (GRStep d x.val.1.1 x.val.2.1.1 c (keyZeroSurvivor hd x.val.1 c)
        (keyZeroSurvivor hd x.val.2.1 c) Δ):=actual_marked_type_uniform hd E hE x.property
  choose Δ hΔ hAll using hLoc
  let Δ':ℝ:=1+∑ x:T,Δ x
  have hΔ':1≤Δ':=by
    dsimp[Δ']
    have h := Finset.sum_nonneg (s:=Finset.univ) (f:=Δ) (fun x _=>zero_le_one.trans (hΔ x))
    linarith
  refine ⟨Δ',hΔ',?_⟩
  intro a q s t hq hs ht P C D c hc
  let x:T:=⟨(stageKey P,stageKey C,stageKey D),⟨a,q,s,t,hq,hs,ht,P,C,D,rfl⟩⟩
  have hcx:c∈keyCopy hd E x.val.2.2:=by change c∈keyCopy hd E (stageKey D);rw [actual_stage_key_copy_eq];exact hc
  have h:=hAll x c hcx
  change Nonempty (GRStep d (1*q) ((1*q)*s) c (keyZeroSurvivor hd (stageKey P) c)
    (keyZeroSurvivor hd (stageKey C) c) (Δ x)) at h
  rw [actual_stage_key_survivor_eq,actual_stage_key_survivor_eq] at h
  obtain ⟨G⟩:=h
  have hB:Δ x≤Δ':=by
    have h:=Finset.single_le_sum (s:=Finset.univ) (f:=Δ) (fun y _=>zero_le_one.trans (hΔ y))
      (Finset.mem_univ x)
    dsimp[Δ'];linarith
  exact ⟨G.weaken hB⟩
end GeneralMultibrot.ActualGRAllFiniteTypesUniform
