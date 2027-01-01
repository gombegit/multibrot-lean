/-
Private general-degree Multibrot. A simply connected true fan
avoiding domain D has injective physical projection on each
connected lifted component. If D contains a whole small cap at the
coarse ordinary phase of its attached fan tip, any two approaches
to that phase in one lifted D component end at one exact real
ideal point. This is the missing no-essential-piece (r=0) deck
obstruction: two prefixes reaching the same actual lifted fan
component cannot leave at another coarse ideal line or turn.
-/
module
public import GeneralMultibrot.CanonicalActualFanPrefixComplete
public import GeneralMultibrot.CanonicalFanComponent

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ExteriorWinding (exterior)
set_option maxHeartbeats 1800000

/-- Actual component section of a true local-cover over simply
connected D. Any lifted point joined to the chosen base within the
actual inverse D is this section at its physical projection. -/
theorem actual_simply_connected_component_section {Y D : Set ℂ}
    (hY : IsOpen Y) (hD : IsOpen D) (hDs : IsSimplyConnected D) (hDY : D⊆Y)
    {P : ℂ→ℂ} {h : ℝ} {N : Filter ℂ} (A : AF Y N P h)
    {u : S h} (hu : P u∈D) :
    ∃ T : C(D,S h),(∀ w:D,P (T w)=w)∧T ⟨P u,hu⟩=u∧
      ∀ v:S h,∀ hv:P v∈D,
        JoinedIn (Subtype.val ⁻¹' (P⁻¹' D) : Set (S h)) u v→T ⟨P v,hv⟩=v := by
  haveI : SimplyConnectedSpace D := hDs
  haveI : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
  let f : C(D,Y) := ⟨fun z=>⟨z,hDY z.2⟩,continuous_subtype_val.subtype_mk _⟩
  obtain ⟨T,⟨hT0,hT⟩,_⟩ := (A.actual_cover hY).existsUnique_continuousMap_lifts
    f ⟨P u,hu⟩ u rfl
  have hTP (w : D) : P (T w)=w := congrArg Subtype.val (congrFun hT w)
  refine ⟨T,hTP,hT0,?_⟩
  intro v hv hJoin
  obtain ⟨μ,hμ⟩ := hJoin
  let μD : I→D := fun t=>⟨P (μ t),hμ t⟩
  have hμc : Continuous μD := (continuousOn_iff_continuous_domRestrict.mp
      A.diff.continuousOn |>.comp μ.continuous).subtype_mk _
  let ν : I→S h := T∘μD
  have hν : Continuous ν := T.continuous.comp hμc
  have he : A.maps.restrict ∘ ν=A.maps.restrict ∘ μ := by
    funext t
    apply Subtype.ext
    exact hTP (μD t)
  have h0 : ν 0=μ 0 := by
    have he : μD 0=⟨P u,hu⟩ := Subtype.ext (congrArg (fun z:S h=>P z) μ.source)
    change T (μD 0)=μ 0
    rw [he,μ.source]
    exact hT0
  have hh := (A.actual_cover hY).eq_of_comp_eq hν μ.continuous he 0 h0
  have h1 := congrFun hh 1
  change T (μD 1)=μ 1 at h1
  have he : μD 1=⟨P v,hv⟩ := Subtype.ext (congrArg (fun z:S h=>P z) μ.target)
  rwa [he,μ.target] at h1

/-- The actual fan component determines one exact lower ideal
endpoint. One approach ζ pins that endpoint; every other approach
η in the same physical lifted D component at the same ordinary tip
phase converges to the same REAL ideal point x. -/
theorem actual_fan_same_component_tip_limit {K Y D : Set ℂ} {φ θ P : ℂ→ℂ} {h : ℝ} {N : Filter ℂ}
    (E : ExteriorPair K φ θ) (hYK : Y⊆Kᶜ) (hY : IsOpen Y)
    (A : AF Y N P h) (R : ReflectedOrdinaryEnd θ P h)
    (hD : IsOpen D) (hDs : IsSimplyConnected D) (hDY : D⊆Y)
    {x : ℝ} {δ : ℝ} (hδ : 0<δ)
    (hCap : φ '' (ball (R.axisPhase x) δ\closedBall (0:ℂ) 1)⊆D)
    {u : S h} (hu : P u∈D)
    {ζ η : ℝ→ℂ}
    (hζL : Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝[S h] (x:ℂ)))
    (hζ : ∀ᶠ t in 𝓝[>] (0:ℝ),∃ ht : ζ t∈S h,
      JoinedIn (Subtype.val ⁻¹' (P⁻¹' D) : Set (S h)) u ⟨ζ t,ht⟩)
    (hη : ∀ᶠ t in 𝓝[>] (0:ℝ),∃ ht : η t∈S h,
      JoinedIn (Subtype.val ⁻¹' (P⁻¹' D) : Set (S h)) u ⟨η t,ht⟩)
    (hηq : Tendsto (θ∘P∘η) (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase x))) :
    Tendsto η (𝓝[>] (0:ℝ)) (𝓝[S h] (x:ℂ)) := by
  classical
  let q := R.axisPhase x
  obtain ⟨T,hTP,_,hTJoin⟩ := actual_simply_connected_component_section hY hD hDs hDY A hu
  obtain ⟨ε,hε,g,gc,g0,_,_,gP⟩ := actual_local_ordinary_mark_inverse E hYK A R x
  let O := ball q (min ε δ)
  obtain ⟨C,hCc,_,hCO,τ,hτ,hCapC⟩ := circular_cap (isOpen_ball : IsOpen O)
    (mem_ball_self (lt_min hε hδ)) (R.axisPhase_norm x)
  have hCE : C⊆exterior := fun w hw=>not_le.mp fun he=>(hCO hw).2 (mem_closedBall_zero_iff.mpr he)
  have hCε : C⊆ball q ε := fun w hw=>mem_ball.mpr ((mem_ball.mp (hCO hw).1).trans_le (min_le_left _ _))
  have hCδ : C⊆ball q δ := fun w hw=>mem_ball.mpr ((mem_ball.mp (hCO hw).1).trans_le (min_le_right _ _))
  have hCD : MapsTo φ C D := fun w hw=>hCap ⟨w,⟨hCδ hw,(hCO hw).2⟩,rfl⟩
  let zq : ℝ→ℂ := θ∘P∘ζ
  have hzq : Tendsto zq (𝓝[>] (0:ℝ)) (𝓝 q) := (actual_reflected_general_phase R x).comp hζL
  have hzC : ∀ᶠ t in 𝓝[>] (0:ℝ),zq t∈C := by
    filter_upwards [hzq.eventually (ball_mem_nhds q hτ),hζL.eventually self_mem_nhdsWithin] with t ht ht'
    exact hCapC ⟨ht,fun he=>not_le_of_gt (E.theta_maps (hYK (A.maps ht')))
      (mem_closedBall_zero_iff.mp he)⟩
  have hgL : Tendsto g (𝓝 q) (𝓝 (x:ℂ)) := by
    have he := (gc.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hε))).tendsto
    rwa [g0] at he
  have hGζ : Tendsto (g∘zq) (𝓝[>] (0:ℝ)) (𝓝[S h] (x:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hgL.comp hzq,?_⟩
    exact hzC.mono fun t ht=>(gP _ (hCε ht) (hCE ht)).1
  have hEq : ∀ᶠ t in 𝓝[>] (0:ℝ),P (ζ t)=P ((g∘zq) t) := by
    filter_upwards [hzC,hζL.eventually self_mem_nhdsWithin] with t ht hs
    change P (ζ t)=P (g (zq t))
    rw [(gP _ (hCε ht) (hCE ht)).2]
    exact (E.right _ (hYK (A.maps hs))).symm
  have hGerm := actual_same_lower_lift_germ A hζL hGζ hEq
  obtain ⟨t,htC,htJoin,htEq⟩ := (hzC.and (hζ.and hGerm)).exists
  obtain ⟨htS,htJoin⟩ := htJoin
  let f : ℂ→ℂ := fun w=>if hw:w∈C then (T ⟨φ w,hCD hw⟩:ℂ) else u
  have hf (w : ℂ) (hw : w∈C) : f w=T ⟨φ w,hCD hw⟩ := dif_pos hw
  have fc : ContinuousOn f C := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcφ : Continuous (fun w:C=>(⟨φ w,hCD w.2⟩:D)) :=
      (continuousOn_iff_continuous_domRestrict.mp (E.phi_diff.continuousOn.mono hCE)).subtype_mk _
    exact ((continuous_subtype_val.comp T.continuous).comp hcφ).congr fun w=>(hf w w.2).symm
  have hfm : MapsTo f C (S h) := fun w hw=>by rw [hf w hw];exact (T _).2
  have hfg (w : ℂ) (hw : w∈C) : P (f w)=P (g w) := by
    rw [hf w hw,hTP,(gP _ (hCε hw) (hCE hw)).2]
  have hAnchor : f (zq t)=g (zq t) := by
    have huD : P (ζ t)∈D := by
      obtain ⟨μ,hμ⟩ := htJoin
      have he : P (μ 1)∈D := hμ 1
      simpa only [μ.target] using he
    rw [hf _ htC]
    have he : φ (zq t)=P (ζ t) := E.right _ (hYK (A.maps htS))
    have he' : (⟨φ (zq t),hCD htC⟩:D)=⟨P (ζ t),huD⟩ := Subtype.ext he
    rw [he',hTJoin _ huD htJoin]
    exact htEq
  have hAll := A.uniq hCc fc (gc.mono hCε) hfm hfg htC hAnchor
  let ηq : ℝ→ℂ := θ∘P∘η
  have hηC : ∀ᶠ t in 𝓝[>] (0:ℝ),ηq t∈C := by
    filter_upwards [hηq.eventually (ball_mem_nhds q hτ),hη] with t ht ⟨htS,htD⟩
    exact hCapC ⟨ht,fun he=>not_le_of_gt (E.theta_maps (hYK (A.maps htS)))
      (mem_closedBall_zero_iff.mp he)⟩
  have hEqη : ∀ᶠ t in 𝓝[>] (0:ℝ),η t=g (ηq t) := by
    filter_upwards [hηC,hη] with t ht ⟨htS,htJ⟩
    have heD : P (η t)∈D := by
      obtain ⟨μ,hμ⟩ := htJ
      have he : P (μ 1)∈D := hμ 1
      simpa only [μ.target] using he
    rw [←hAll _ ht,hf _ ht]
    have he : φ (ηq t)=P (η t) := E.right _ (hYK (A.maps htS))
    have he' : (⟨φ (ηq t),hCD ht⟩:D)=⟨P (η t),heD⟩ := Subtype.ext he
    rw [he',hTJoin _ heD htJ]
  refine tendsto_nhdsWithin_iff.mpr ⟨(hgL.comp hηq).congr' (hEqη.mono fun _ h=>h.symm),?_⟩
  exact hη.mono fun _ h=>h.choose

end GeneralMultibrot.CanonicalFullContinuum
