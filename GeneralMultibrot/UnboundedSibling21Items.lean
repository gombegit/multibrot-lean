/- General-degree actual marked return transport, Kurik Sibling21 §§1–3 (Apache-2.0). -/
module
public import GeneralMultibrot.UnboundedSibling21Fields
public import GeneralMultibrot.ActualHolomorphicMotion
public import GeneralMultibrot.SatelliteTwoCoordsLoc
public import GeneralMultibrot.UnboundedSibling20Final
public import GeneralMultibrot.SatelliteActualRootAssembly
public import GeneralMultibrot.ParamRayConnector
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open UnboundedNearRoot (f)
open GeneralMultibrot.SibP
open GeneralMultibrot.Passage (Comp Est C0 cw Nn)
open GeneralMultibrot.ActualSibling20
open GeneralMultibrot.FiniteRootSheets
variable [Deg:CuspDegree]
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
open GeneralMultibrot.Passage (C0 cw)
open GeneralMultibrot.SatelliteTwoCoords (Loc Big Om cOm Root)
open GeneralMultibrot.SatelliteChains (JJ ll At Near)
open GeneralMultibrot.ElementarySchottkyConsequences
open GeneralMultibrot.ParamRays (rayG rayPt dp Full)
open GeneralMultibrot.ActualParamRayExterior
open GeneralMultibrot.ActualLogRayDepth
open GeneralMultibrot.ActualSibling19 (Sb)
open GeneralMultibrot.UnboundedNearRoot.Cyc (Sat Disks InjDisks Entry)
open GeneralMultibrot.ParamRays (coord)
open GeneralMultibrot.SatelliteChains (UU Consts)
open GeneralMultibrot.SatelliteActualRootAssembly (rt cm)
open GeneralMultibrot.ActualSibling19 (CenterSeed)
lemma ev_comap_iff {ι : Type*} {g : ι → ℕ} {P : ι → Prop} : (∀ᶠ i in comap g atTop, P i) ↔ ∃ N : ℕ, ∀ i, N ≤ g i → P i := by
  rw [eventually_comap, eventually_atTop]
  exact ⟨fun ⟨N, h⟩ => ⟨N, fun i hi => h _ hi i rfl⟩, fun ⟨N, h⟩ => ⟨N, fun b hb i hi => h i (hi ▸ hb)⟩⟩

/-- **The function `ε` of `Chains.Consts`** from bounds `≤ κ` that hold for large `q`, for every `κ > 0` (a diagonal choice). -/
lemma exists_eps {ι : Type*} {g : ι → ℕ} {P : ι → ℝ → Prop}
    (h : ∀ κ > 0, ∃ N : ℕ, ∀ i, N ≤ g i → P i κ) :
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∃ N : ℕ, ∀ i, N ≤ g i → P i (ε (g i)) := by
  classical
  choose N hN using fun k : ℕ => h (1 / ((k : ℝ) + 1)) (by positivity)
  set M : ℕ → ℕ := fun k => (Finset.range (k + 1)).sup N with hM
  have hNM : ∀ k, N k ≤ M k := fun k => Finset.le_sup (Finset.self_mem_range_succ k)
  set K : ℝ → ℕ := fun x => Nat.findGreatest (fun k => (M k : ℝ) ≤ x) ⌊x⌋₊ with hK
  refine ⟨fun x => 1 / ((K x : ℝ) + 1), ?_, M 0, fun i hi => ?_⟩
  · rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
    refine ⟨max (M k) k, fun x hx => ?_⟩
    have h1 : (M k : ℝ) ≤ x := le_trans (by exact_mod_cast le_max_left _ _) hx
    have h2 : k ≤ ⌊x⌋₊ := Nat.le_floor (le_trans (by exact_mod_cast le_max_right _ _) hx)
    have h3 : k ≤ K x := Nat.le_findGreatest h2 h1
    have h4 : (k : ℝ) ≤ K x := by exact_mod_cast h3
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hk
    nlinarith
  · have hx : (M 0 : ℝ) ≤ (g i : ℝ) := by exact_mod_cast hi
    have hspec : (M (K (g i)) : ℝ) ≤ (g i : ℝ) :=
      Nat.findGreatest_spec (P := fun k => (M k : ℝ) ≤ (g i : ℝ)) (Nat.zero_le _) hx
    have : N (K (g i)) ≤ g i := by
      have := hNM (K (g i)); exact_mod_cast (show ((N (K (g i)) : ℕ) : ℝ) ≤ g i by
        exact le_trans (by exact_mod_cast this) hspec)
    exact hN _ i this

/-- `Lg` along `q → ∞`, for `q = ⌊p^{θ/2}⌋` -/
lemma lg_comap {ι : Type*} {S : ι → Rec} {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hq : ∀ i, (S i).q = ⌊((S i).p : ℝ) ^ (θ / 2)⌋₊) :
    Lg S (comap (fun i => (S i).q) atTop) := by
  refine Lg.of_theta hθ hq (tendsto_atTop_mono (fun i => ?_) tendsto_comap)
  rw [hq i]
  rcases Nat.eq_zero_or_pos (S i).p with h | h
  · rw [h]; simp [Real.zero_rpow (by positivity : θ / 2 ≠ 0)]
  · refine Nat.floor_le_of_le ?_
    have h1 : (1 : ℝ) ≤ (S i).p := by exact_mod_cast h
    calc ((S i).p : ℝ) ^ (θ / 2) ≤ ((S i).p : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ = (S i).p := Real.rpow_one _


/-- Physical satellite and its positive sibling. The parameter-side
metric fields are separate from all §19–21 orbit-side arguments. -/
structure Item {C Λ:ℝ}(𝓒:Set (Sat C Λ))(D:∀X∈𝓒,Disks X)(θ:ℝ)(Φ:ℂ→ℂ)
    (RT C₀ C₁₇ C₈ C₁' C₂₄ B₀:ℝ) where
  X:Full C Λ
  hX:X.sat∈𝓒
  W:Sb X (D _ hX)
  ψS:ℂ→ℂ
  cycle:∃ p b,X.Y.n=X.Y.k*p∧ExactPeriodicPoint Deg.d (X.Y.ψ 1) b p∧
    IsPrimitiveRoot (cycleMultiplier Deg.d (X.Y.ψ 1) b p) X.Y.k
  q_def:W.q=⌊(W.p:ℝ)^(θ/2)⌋₊
  cen:∃ v τ:ℂ,Tq W.toRec.q v τ∧‖τ‖≤B₀∧W.toRec.comp.u W.toRec.q v=0
  inj:InjOn (coord X.Y.ψ) {T|RT<‖T‖}
  diff:DifferentiableOn ℂ (coord X.Y.ψ) {T|RT<‖T‖}
  im_tau:∀ d,(W.q:ℝ)-4≤d→∀ τ,At RT W.q (coord X.Y.ψ) (rayPt Φ X.n (W.ga W.q)) d τ→0≤τ.im ∧ τ.im≤C₀
  start:∃ τ,At RT W.q (coord X.Y.ψ) (rayPt Φ X.n (W.ga W.q)) ((W.q:ℝ)-4) τ ∧ ‖τ‖≤C₁₇*UU W.p
  tail:∀ d,C₈*UU W.p*W.q≤d→∃ w:ℂ,‖w‖≤(π+1/4)/⌊d/W.q/2⌋₊∧rayPt Φ X.n (W.ga W.q) d=ψS (exp w)
  lem24:∀ ν:ℂ,‖ν‖<1+1/C₁'→∃ T,RT<‖T‖∧ψS ν=coord X.Y.ψ T∧‖T-W.q‖≤C₂₄

namespace Item
variable {C Λ:ℝ}{𝓒:Set (Sat C Λ)}{D:∀X∈𝓒,Disks X}{θ:ℝ}{Φ:ℂ→ℂ}{RT C₀ C₁₇ C₈ C₁' C₂₄ B₀:ℝ}
noncomputable def c (i:Item 𝓒 D θ Φ RT C₀ C₁₇ C₈ C₁' C₂₄ B₀):ℝ→ℂ:=rayPt Φ i.X.n (i.W.ga i.W.q)
lemma hchart (i:Item 𝓒 D θ Φ RT C₀ C₁₇ C₈ C₁' C₂₄ B₀)(T:ℂ):
    coord i.X.Y.ψ T=i.W.toRec.c (2*π*I/T):=rfl
lemma honray (hΦ:ExtMap Deg.hd Φ)(i:Item 𝓒 D θ Φ RT C₀ C₁₇ C₈ C₁' C₂₄ B₀)
    (t:ℝ)(v:ℂ)(h:i.c t=i.W.toRec.c v):i.W.toRec.OnRay v t:=onRay_of i.W hΦ h.symm
lemma continuous_c (hΦ:ExtMap Deg.hd Φ)(i:Item 𝓒 D θ Φ RT C₀ C₁₇ C₈ C₁' C₂₄ B₀):Continuous i.c:=by
  have hBase:0<(Deg.d:ℝ):=by exact_mod_cast (show 0<Deg.d by have:=Deg.hd;omega)
  unfold c rayPt rayG
  refine hΦ.diff.continuousOn.comp_continuous ?_ (fun s=>?_ )
  · have h:Continuous (fun s:ℝ=>(Deg.d:ℝ)^(1-i.X.n*s)):=(Real.continuous_const_rpow hBase.ne').comp (by fun_prop)
    exact Complex.continuous_exp.comp ((continuous_ofReal.comp h).add continuous_const)
  · change 1<‖exp ((((Deg.d:ℝ)^(1-i.X.n*s):ℝ):ℂ)+2*π*I*(i.W.ga i.W.q))‖
    rw [norm_exp];simp
    exact Real.rpow_pos_of_pos hBase _
end Item

variable {Cδ Λ:ℝ}{𝓒:Set (Sat Cδ Λ)}{D:∀X∈𝓒,Disks X}{θ:ℝ}{Φ:ℂ→ℂ}
    {RT C₀ C₁₇ C₈ C₁' C₂₄ B₀:ℝ}
theorem ray_items (hC:0<Cδ)(hS:Schottky)(hSeed:CenterSeed D)
    (hI:InjDisks 𝓒 D)(hE:Entry 𝓒)(hΦ:ExtMap Deg.hd Φ)
    (hθ:0<θ)(hθ1:θ<1)(hRT:0≤RT)(hC₀:0≤C₀)(hC₁₇:0≤C₁₇)(hC₈:1≤C₈)(hC₁':0<C₁'):
    ∃ K:Consts,K.θ=θ∧K.RT=RT∧K.C₀=C₀∧K.C₁₇=C₁₇∧K.C₈=C₈∧K.C₁=C₁'∧K.C₂₄=C₂₄∧
      ∃ N:ℕ,∀ i:Item 𝓒 D θ Φ RT C₀ C₁₇ C₈ C₁' C₂₄ B₀, N ≤ i.W.q →
        SatelliteChains.Ray K i.W.p i.W.q (f (i.X.Y.ψ 1)) i.X.n (cm i.X.Y 0).psi (cm i.X.Y 0).phi
          (fun a r => Om ((rt i.X.Y).D 0) (cm i.X.Y 0) a.toNat r) cOm (coord i.X.Y.ψ) i.ψS i.c (coord i.X.Y.ψ i.W.q)
          (posF i.W.toRec RT (coord i.X.Y.ψ) i.c) (AJF i.W.toRec RT (coord i.X.Y.ψ) i.c) (bF i.W.toRec RT (coord i.X.Y.ψ) i.c):=by
  set ι := Item 𝓒 D θ Φ RT C₀ C₁₇ C₈ C₁' C₂₄ B₀
  have hX : ∀ i : ι, i.X.sat ∈ 𝓒 := fun i => i.hX
  set W : ∀ i : ι, Sb i.X (D _ (hX i)) := fun i => i.W
  set R : ι → Rec := fun i => (W i).toRec
  set L : Filter ι := comap (fun i => (R i).q) atTop
  have hL : Lg R L := lg_comap hθ hθ1 fun i => i.q_def
  have H : Fam R (Visits.rad Λ) := ActualSiblingFam.actual_fam hC hE hX (fun i=>(W i).toData)
  have hcen : ∃ B : ℝ, ∀ i, ∃ v τ : ℂ, Tq (W i).toRec.q v τ ∧ ‖τ‖ ≤ B ∧ (W i).toRec.comp.u (W i).toRec.q v = 0 := ⟨B₀, fun i => i.cen⟩
  obtain ⟨η₅, hη₅, -, hη₅1, h205⟩ := ActualSibling20.lemma_20_5_act hX W hC hS hSeed hI hE hL hcen
  obtain ⟨η₆, hη₆, hη₆1, C₆, -, h206⟩ := ActualSibling20.lemma_20_6_act hX W hC hS hSeed hI hE hL hcen
  set chart : ι → ℂ → ℂ := fun i => coord i.X.Y.ψ
  set c : ι → ℝ → ℂ := fun i => i.c
  have hi : ∀ i, InjOn (chart i) {T | RT < ‖T‖} := fun i => i.inj
  have hd : ∀ i, DifferentiableOn ℂ (chart i) {T | RT < ‖T‖} := fun i => i.diff
  have hc : ∀ i, ContinuousOn (c i) (Ici (((R i).q : ℝ) - 4)) := fun i => (i.continuous_c hΦ).continuousOn
  have hchart : ∀ i T, chart i T = (R i).c (2 * π * I / T) := fun i T => i.hchart T
  have honray : ∀ i (d : ℝ) (v : ℂ), c i d = (R i).c v → (R i).OnRay v d := fun i => i.honray hΦ
  have hη : min η₅ η₆ ≤ 1 := (min_le_left _ _).trans (hη₅1.trans (by norm_num))
  -- passage
  obtain ⟨c₂, C₁₆, hc₂, hC₁₆, hpass⟩ := f_passage H hL (RT := RT) (chart := chart) (c := c) hi
  -- Lemma 20.5 and the function `ε`
  have h205' := f_lem205 hL hi hchart honray (η := η₅) (hη₅1.trans (by norm_num)) h205 (η' := min η₅ η₆) (min_le_left _ _)
  obtain ⟨ε, hε, N₅, hN₅⟩ := exists_eps (g := fun i => (R i).q) fun κ hκ => ev_comap_iff.1 (h205' κ hκ)
  -- Lemma 20.6
  have h206' := f_lem206 H hL hRT hi hd hc hchart honray (η := η₆) (hη₆1.trans (by norm_num)) (by
    filter_upwards [h206 1 one_pos] with i a m ρ' ρ s₁ v τ hm h1 h2 h3 h4 h5 h6 t ht
    obtain ⟨b1, -, -, b4, b5⟩ := a m ρ' ρ s₁ v τ hm h1 h2 h3 h4 h5 h6 t ht
    exact ⟨b1, b4, b5⟩) (η' := min η₅ η₆) (min_le_right _ _)
  -- Lemma 20.2
  have hloc := (SatelliteActualRootAssembly.actual_rootHyp_from_cycles hC (fun i:ι=>i.X.Y) (fun i=>i.cycle)).loc
  have h202 := f_lem202 H hL hRT hi hd hc hchart honray hS (fun i => ActualSibling20.toRec_c_diff (W i)) (fun i => ActualSibling20.toRec_hh (W i))
    (Rt := fun i => rt i.X.Y) (cc := fun i => cm i.X.Y 0) hloc (fun i => rfl) (fun i => rfl) (fun i => rfl)
    (F := fun i => (f (i.X.Y.ψ 1))^[i.X.n]) (fun i => rfl)
  have hpc := f_pos_cont H hL hRT hi hd hc
  have hAc := f_AJ_cont H hL hRT hi hd hc
  have hAl := f_AJ_lower H hL (RT := RT) (chart := chart) (c := c)
  obtain ⟨N, hN⟩ := ev_comap_iff.1 (hpass.and (h206'.and (h202.and (hpc.and (hAc.and hAl)))))
  let K : Consts := ⟨θ, min η₅ η₆, C₀, 2, 1, C₈, C₁', c₂, C₁₆, C₁₇, C₂₄, RT, ε, hθ, hθ1, lt_min hη₅ hη₆, hη, hC₀,
    by norm_num, le_rfl, hC₈, hC₁', hc₂, hC₁₆.le, hC₁₇, hε⟩
  refine ⟨K, rfl, rfl, rfl, rfl, rfl, rfl, rfl, max N N₅, fun i hiq => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hN i (le_of_max_le_left hiq)
  have a7 := hN₅ i (le_of_max_le_right hiq)
  exact
  { q_def := i.q_def
    chart_inj := i.inj
    chart_diff := i.diff
    c_cont := hc i
    im_tau := i.im_tau
    start := i.start
    passage := a1
    lem205 := a7
    lem206 := a2
    lem202 := a3
    pos_cont := a4
    pos_zero := fun d => posF_zero _ d
    AJ_zero := fun d => AJF_zero _ d
    AJ_cont := a5
    AJ_lower := a6
    tail := i.tail
    lem24 := i.lem24
    land_eq := rfl }

end GeneralMultibrot.ActualSibling21
