module

public import GeneralMultibrot.RepellingLandingMotion
public import GeneralMultibrot.MovingGraphSeparation
public import GeneralMultibrot.TauCeti.Analysis.Complex.PlaneSeparation.Basic

@[expose] public section

/-! Compact moving graphs made from the actual equipotential circle and
finitely many rational dynamical rays. Landing and equality persistence
come from the verified repelling landing motion, not assumed
homeomorphic parameter spaces. -/

open Set Filter Topology Metric Complex Function
open scoped unitInterval

namespace GeneralMultibrot.RepellingRayGraph
open DynamicalBoettcherGlobal DynamicalRays RepellingLandingMotion

set_option maxHeartbeats 1000000

variable {d : ℕ} {φ χ : ℂ × ℂ → ℂ}
variable {N : Set ℂ}

noncomputable def rayWithEnd (χ : ℂ × ℂ → ℂ) (u : ℂ) (Y : N→ℂ)
    (p : N × unitInterval) : ℂ :=
  if (p.2:ℝ)=0 then Y p.1 else rayPt χ p.1 u p.2

/-- Actual joint continuity of a compact ray segment including its moving
landing point. Uniform stability controls the corner at zero potential. -/
theorem continuous_rayWithEnd (hd : 2≤d) (C : GlobalChart d φ χ)
    (hN : N⊆RepellingInfinite d) {u : ℂ} (hu : ‖u‖=1)
    {m n : ℕ} (hn : 0<n) (hphase : (u^(d^m))^(d^n)=u^(d^m))
    {Y : N→ℂ} (hY : Continuous Y)
    (hland : ∀ c : N,Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 (Y c))) :
    Continuous (rayWithEnd χ u Y) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : (p.2:ℝ)=0
  · rw [ContinuousAt,Metric.tendsto_nhds]
    intro ε hε
    have hp0 : p.1.1∈RepellingInfinite d := hN p.1.2
    obtain ⟨T,hT,hnear⟩ := persistent_tail_of_repelling_landing hd C hp0 hu hn hphase (hland p.1) ε hε
    have hnearC : ∀ᶠ x : N × unitInterval in 𝓝 p,
        ∀ t∈Ioc (greenPotential d x.1 0) T,‖rayPt χ x.1 u t-Y p.1‖<ε :=
      (continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.eventually hnear
    have hnearY : ∀ᶠ x : N × unitInterval in 𝓝 p,‖Y x.1-Y p.1‖<ε := by
      simpa only [dist_eq_norm,Function.comp_def] using (hY.comp continuous_fst).continuousAt.tendsto.eventually (ball_mem_nhds _ hε)
    have hnearT : ∀ᶠ x : N × unitInterval in 𝓝 p,(x.2:ℝ)<T := by
      have hcont := continuous_subtype_val.comp (continuous_snd : Continuous (Prod.snd : N × unitInterval→unitInterval))
      have hv : (p.2:ℝ)<T := hp.symm ▸ hT
      exact hcont.continuousAt.eventually (Iio_mem_nhds hv)
    filter_upwards [hnearC,hnearY,hnearT] with x hx hxY hxT
    rw [dist_eq_norm]
    simp only [rayWithEnd,hp,ite_true]
    split_ifs with hx0
    · exact hxY
    · have hg0 := greenPotential_zero_of_mem hd (hN x.1.2).1
      apply hx (x.2:ℝ)
      rw [hg0]
      exact ⟨lt_of_le_of_ne x.2.2.1 (Ne.symm hx0),hxT.le⟩
  · have ht : 0<(p.2:ℝ) := lt_of_le_of_ne p.2.2.1 (Ne.symm hp)
    have hD := PeriodicParameterExclusion.target_any hu
      (show greenPotential d p.1 0<(p.2:ℝ) by rw [greenPotential_zero_of_mem hd (hN p.1.2).1]; exact ht)
    have hgcont : Continuous (fun c:ℂ=>greenPotential d c 0) := continuous_parameterPotential d hd
    have hDopen : IsOpen (dynamicalRound d) := by
      change IsOpen {q : ℂ × ℂ | Real.exp (greenPotential d q.1 0)<‖q.2‖}
      exact isOpen_lt (Real.continuous_exp.comp (hgcont.comp continuous_fst)) continuous_snd.norm
    have hinput : Continuous (fun x : N × unitInterval=>((x.1:ℂ),(Real.exp (x.2:ℝ):ℂ)*u)) := by fun_prop
    have hχ : ContinuousAt χ ((p.1:ℂ),(Real.exp (p.2:ℝ):ℂ)*u) :=
      C.chi_cont.continuousAt (hDopen.mem_nhds hD)
    have hr : ContinuousAt (fun x : N × unitInterval=>rayPt χ x.1 u x.2) p := by
      change ContinuousAt (χ ∘ fun x : N × unitInterval=>((x.1:ℂ),(Real.exp (x.2:ℝ):ℂ)*u)) p
      exact ContinuousAt.comp_of_eq (f:=fun x : N × unitInterval=>((x.1:ℂ),(Real.exp (x.2:ℝ):ℂ)*u)) (x:=p) hχ hinput.continuousAt rfl
    apply hr.congr
    have hcont := continuous_subtype_val.comp (continuous_snd : Continuous (Prod.snd : N × unitInterval→unitInterval))
    filter_upwards [hcont.continuousAt.eventually (Ioi_mem_nhds ht)] with x hx
    simp [rayWithEnd,(show (x.2:ℝ)≠0 from (show 0<(x.2:ℝ) from hx).ne')]

/-- Indices of the compact graph: the full unit circle at height one,
and a finite family of closed radial segments. -/
abbrev RayGraphIndex (k : ℕ) := (sphere (0:ℂ) 1) ⊕ (Fin k × unitInterval)

instance (k : ℕ) : CompactSpace (RayGraphIndex k) := by infer_instance

noncomputable def graphPoint {k : ℕ} (χ : ℂ × ℂ → ℂ) (u : Fin k→ℂ)
    (Y : Fin k→N→ℂ) (p : N × RayGraphIndex k) : ℂ :=
  match p.2 with
  | Sum.inl w => rayPt χ p.1 w 1
  | Sum.inr a => rayWithEnd χ (u a.1) (Y a.1) (p.1,a.2)

def labelHeight {k : ℕ} : RayGraphIndex k → ℝ
  | Sum.inl _ => 1
  | Sum.inr a => a.2

def labelPhase {k : ℕ} (u : Fin k→ℂ) : RayGraphIndex k → ℂ
  | Sum.inl w => w
  | Sum.inr a => u a.1

theorem labelHeight_nonneg {k : ℕ} (x : RayGraphIndex k) : 0≤labelHeight x := by
  cases x with
  | inl => exact zero_le_one
  | inr a => exact a.2.2.1

theorem labelHeight_le_one {k : ℕ} (x : RayGraphIndex k) : labelHeight x≤1 := by
  cases x with
  | inl => exact le_rfl
  | inr a => exact a.2.2.2

theorem norm_labelPhase {k : ℕ} {u : Fin k→ℂ} (hu : ∀ i,‖u i‖=1) (x : RayGraphIndex k) :
    ‖labelPhase u x‖=1 := by
  cases x with
  | inl w => exact by simp [labelPhase]
  | inr a => exact hu a.1

theorem graphPoint_of_positive {k : ℕ} (χ : ℂ × ℂ→ℂ) (u : Fin k→ℂ) (Y : Fin k→N→ℂ)
    (c : N) {x : RayGraphIndex k} (hx : 0<labelHeight x) :
    graphPoint χ u Y (c,x)=rayPt χ c (labelPhase u x) (labelHeight x) := by
  cases x with
  | inl => rfl
  | inr a => simp [graphPoint,rayWithEnd,labelHeight,labelPhase,(show (a.2:ℝ)≠0 from hx.ne')]

theorem continuous_graphPoint {k : ℕ} (hd : 2≤d) (C : GlobalChart d φ χ)
    (hN : N⊆RepellingInfinite d) {u : Fin k→ℂ} (hu : ∀ i,‖u i‖=1)
    {m n : Fin k→ℕ} (hn : ∀ i,0<n i)
    (hphase : ∀ i,(u i^(d^m i))^(d^n i)=u i^(d^m i))
    {Y : Fin k→N→ℂ} (hY : ∀ i,Continuous (Y i))
    (hland : ∀ i,∀ c : N,Tendsto (rayPt χ c (u i)) (𝓝[>] 0) (𝓝 (Y i c))) :
    Continuous (graphPoint χ u Y) := by
  let A := sphere (0:ℂ) 1
  have hEquip : Continuous (fun p : N × A=>rayPt χ p.1 p.2 1) := by
    have hi : Continuous (fun p : N × A=>((p.1:ℂ),(Real.exp 1:ℂ)*(p.2:ℂ))) := by fun_prop
    have hm : ∀ p : N × A,((p.1:ℂ),(Real.exp 1:ℂ)*(p.2:ℂ))∈dynamicalRound d := fun p=>
      PeriodicParameterExclusion.target_any (show ‖(p.2:ℂ)‖=1 by simp [A])
        (by rw [greenPotential_zero_of_mem hd (hN p.1.2).1]; norm_num)
    exact C.chi_cont.comp_continuous hi hm
  have hArc₀ : Continuous (fun p : Fin k × (N × unitInterval)=>rayWithEnd χ (u p.1) (Y p.1) p.2) :=
    continuous_prod_of_discrete_left.mpr fun i=>continuous_rayWithEnd hd C hN (hu i) (hn i) (hphase i) (hY i) (hland i)
  have hreorder : Continuous (fun p : N × (Fin k × unitInterval)=>(p.2.1,(p.1,p.2.2))) := by fun_prop
  have hArc := hArc₀.comp hreorder
  have hsum : Continuous (Sum.elim (fun p : N × A=>rayPt χ p.1 p.2 1)
      (fun p : N × (Fin k × unitInterval)=>rayWithEnd χ (u p.2.1) (Y p.2.1) (p.1,p.2.2))) :=
    continuous_sumElim.2 ⟨hEquip,hArc⟩
  let H : (N × (A ⊕ (Fin k × unitInterval))) ≃ₜ ((N × A) ⊕ (N × (Fin k × unitInterval))) := Homeomorph.prodSumDistrib
  have hcomp := hsum.comp H.continuous
  convert hcomp using 1
  funext p
  obtain ⟨c,x⟩ := p
  cases x <;> rfl

/-- Every labelled point has exactly its label height as actual Green
potential, including the moving zero-height landing endpoints. -/
theorem graphPoint_green {k : ℕ} (hd : 2≤d) (C : GlobalChart d φ χ)
    (hN : N⊆RepellingInfinite d) {u : Fin k→ℂ} (hu : ∀ i,‖u i‖=1)
    {Y : Fin k→N→ℂ} (hland : ∀ i,∀ c : N,Tendsto (rayPt χ c (u i)) (𝓝[>] 0) (𝓝 (Y i c)))
    (c : N) (x : RayGraphIndex k) :
    greenPotential d c (graphPoint χ u Y (c,x))=labelHeight x := by
  rcases lt_or_eq_of_le (labelHeight_nonneg x) with h|h
  · rw [graphPoint_of_positive χ u Y c h,ray_green hd C (hN c.2).1 (norm_labelPhase hu x) h]
  · cases x with
    | inl => norm_num [labelHeight] at h
    | inr a =>
        have he : (a.2:ℝ)=0 := h.symm
        change greenPotential d c (rayWithEnd χ (u a.1) (Y a.1) (c,a.2))=(a.2:ℝ)
        rw [he]
        simp only [rayWithEnd,he,ite_true]
        have hj := landing_mem_boundary hd C (hN c.2).1 (hu a.1) (hland a.1 c)
        have hmem : Y a.1 c∈filledJuliaSet d c := by rw [← (isClosed_filledJuliaSet hd c).closure_eq]; exact frontier_subset_closure hj
        exact greenPotential_zero_of_mem_filled hd hmem

/-- Constant identifications of the actual moving compact graph.
Positive-height identifications are exact chart phase identities;
zero-height identifications are the verified landing coincidence theorem. -/
theorem graphPoint_identification_constant {k : ℕ} (hd : 2≤d) (C : GlobalChart d φ χ)
    (hcon : IsPreconnected N) (hN : N⊆RepellingInfinite d)
    {u : Fin k→ℂ} (hu : ∀ i,‖u i‖=1)
    {m n : Fin k→ℕ} (hn : ∀ i,0<n i)
    {Y : Fin k→N→ℂ} (hY : ∀ i,Continuous (Y i))
    (hland : ∀ i,∀ c : N,Tendsto (rayPt χ c (u i)) (𝓝[>] 0) (𝓝 (Y i c)))
    (hper : ∀ i,∀ c : N,orbitPoint d c (orbitPoint d c (Y i c) (m i)) (n i)=orbitPoint d c (Y i c) (m i))
    (hmiss : ∀ i,∀ c : N,∀ j,orbitPoint d c (Y i c) j≠0)
    {c c' : N} {x y : RayGraphIndex k}
    (h : graphPoint χ u Y (c,x)=graphPoint χ u Y (c,y)) :
    graphPoint χ u Y (c',x)=graphPoint χ u Y (c',y) := by
  have ht : labelHeight x=labelHeight y := by
    rw [← graphPoint_green hd C hN hu hland c x,← graphPoint_green hd C hN hu hland c y,h]
  rcases lt_or_eq_of_le (labelHeight_nonneg x) with hp|hp
  · have hp' : 0<labelHeight y := ht ▸ hp
    rw [graphPoint_of_positive χ u Y c hp,graphPoint_of_positive χ u Y c hp'] at h
    have he := congrArg (fun z=>φ (c,z)) h
    rw [ray_phi hd C (hN c.2).1 (norm_labelPhase hu x) hp,
      ray_phi hd C (hN c.2).1 (norm_labelPhase hu y) hp',ht] at he
    have hphase := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') he
    rw [graphPoint_of_positive χ u Y c' hp,graphPoint_of_positive χ u Y c' hp',hphase,ht]
  · have hy : labelHeight y=0 := ht.symm.trans hp.symm
    have hx : labelHeight x=0 := hp.symm
    cases x with
    | inl x => norm_num [labelHeight] at hx
    | inr x =>
      cases y with
      | inl y => norm_num [labelHeight] at hy
      | inr y =>
        have ex : (x.2:ℝ)=0 := hx
        have ey : (y.2:ℝ)=0 := hy
        change rayWithEnd χ (u x.1) (Y x.1) (c,x.2)=rayWithEnd χ (u y.1) (Y y.1) (c,y.2) at h
        change rayWithEnd χ (u x.1) (Y x.1) (c',x.2)=rayWithEnd χ (u y.1) (Y y.1) (c',y.2)
        simp only [rayWithEnd,ex,ey,ite_true] at h ⊢
        exact landing_coincidence_constant hd hcon hN (hY x.1) (hY y.1) (hn x.1) (hn y.1)
          (hper x.1) (hper y.1) (hmiss x.1) h c'


/-- The actual compact ray graph moves with constant identifications,
without assuming that the connected parameter set itself is locally
connected. -/
theorem exists_actual_graph_motion {k : ℕ} (hd : 2≤d) (C : GlobalChart d φ χ)
    (hcon : IsPreconnected N) (hN : N⊆RepellingInfinite d)
    {u : Fin k→ℂ} (hu : ∀ i,‖u i‖=1)
    {m n : Fin k→ℕ} (hn : ∀ i,0<n i)
    (hphase : ∀ i,(u i^(d^m i))^(d^n i)=u i^(d^m i)) :
    ∃ Y : Fin k→N→ℂ, Continuous (graphPoint χ u Y) ∧
      (∀ i,∀ c : N,Tendsto (rayPt χ c (u i)) (𝓝[>] 0) (𝓝 (Y i c))) ∧
      (∀ i,∀ c : N,∀ j,criticalOrbit d c j≠Y i c) ∧
      ∀ c c' : N,∀ x y : RayGraphIndex k,
        graphPoint χ u Y (c,x)=graphPoint χ u Y (c,y) →
        graphPoint χ u Y (c',x)=graphPoint χ u Y (c',y) := by
  have hYex : ∀ i : Fin k,∃ Y : N→ℂ,Continuous Y ∧
    ∀ c : N,Tendsto (rayPt χ c (u i)) (𝓝[>] 0) (𝓝 (Y c)) ∧
      orbitPoint d c (orbitPoint d c (Y c) (m i)) (n i)=orbitPoint d c (Y c) (m i) ∧
      (∀ j,orbitPoint d c (Y c) j≠0) ∧ (∀ j,criticalOrbit d c j≠Y c) :=
    fun i=>exists_continuous_landing hd C hN (hu i) (hn i) (hphase i)
  choose Y hY hprops using hYex
  have hland : ∀ i,∀ c : N,Tendsto (rayPt χ c (u i)) (𝓝[>] 0) (𝓝 (Y i c)) :=
    fun i c=>(hprops i c).1
  have hper : ∀ i,∀ c : N,orbitPoint d c (orbitPoint d c (Y i c) (m i)) (n i)=orbitPoint d c (Y i c) (m i) :=
    fun i c=>(hprops i c).2.1
  have hmiss : ∀ i,∀ c : N,∀ j,orbitPoint d c (Y i c) j≠0 :=
    fun i c=>(hprops i c).2.2.1
  have hcrit : ∀ i,∀ c : N,∀ j,criticalOrbit d c j≠Y i c :=
    fun i c=>(hprops i c).2.2.2
  refine ⟨Y,continuous_graphPoint hd C hN hu hn hphase hY hland,hland,hcrit,fun c c' x y h=>?_⟩
  exact graphPoint_identification_constant hd C hcon hN hu hn hY hland hper hmiss h

/-- The actual critical orbit cannot meet any labelled graph point on the
repelling infinite-orbit class. -/
theorem criticalOrbit_notMem_graph {k : ℕ} (hd : 2≤d) (C : GlobalChart d φ χ)
    (hN : N⊆RepellingInfinite d) {u : Fin k→ℂ} (hu : ∀ i,‖u i‖=1)
    {Y : Fin k→N→ℂ} (hland : ∀ i,∀ c : N,Tendsto (rayPt χ c (u i)) (𝓝[>] 0) (𝓝 (Y i c)))
    (hcrit : ∀ i,∀ c : N,∀ j,criticalOrbit d c j≠Y i c)
    (c : N) (j : ℕ) :
    criticalOrbit d c j∉range (fun x=>graphPoint χ u Y (c,x)) := by
  rintro ⟨x,hx⟩
  change graphPoint χ u Y (c,x)=criticalOrbit d c j at hx
  have hG : greenPotential d c (criticalOrbit d c j)=0 := by
    change greenPotential d c ((criticalIter d c)^[j] 0)=0
    rw [greenPotential_iterate d hd,greenPotential_zero_of_mem hd (hN c.2).1,mul_zero]
  have hheight := graphPoint_green hd C hN hu hland c x
  rw [hx,hG] at hheight
  cases x with
  | inl x => norm_num [labelHeight] at hheight
  | inr a =>
    have he : (a.2:ℝ)=0 := hheight.symm
    change rayWithEnd χ (u a.1) (Y a.1) (c,a.2)=criticalOrbit d c j at hx
    simp only [rayWithEnd,he,ite_true] at hx
    exact hcrit a.1 c j hx.symm

/-- A ray point of height 1/2 and a phase not among the selected rays is
outside the entire compact graph. -/
theorem base_notMem_graph {k : ℕ} (hd : 2≤d) (C : GlobalChart d φ χ)
    (hN : N⊆RepellingInfinite d) {u : Fin k→ℂ} (hu : ∀ i,‖u i‖=1)
    {Y : Fin k→N→ℂ} (hland : ∀ i,∀ c : N,Tendsto (rayPt χ c (u i)) (𝓝[>] 0) (𝓝 (Y i c)))
    {s : ℂ} (hs : ‖s‖=1) (hsu : ∀ i,s≠u i) (c : N) :
    rayPt χ c s (1/2)∉range (fun x=>graphPoint χ u Y (c,x)) := by
  rintro ⟨x,hx⟩
  change graphPoint χ u Y (c,x)=rayPt χ c s (1/2) at hx
  have hh := graphPoint_green hd C hN hu hland c x
  rw [hx,ray_green hd C (hN c.2).1 hs (by norm_num)] at hh
  have ht : 0<labelHeight x := by linarith [hh]
  have h1 := graphPoint_of_positive χ u Y c ht
  have h2 : φ (c,rayPt χ c (labelPhase u x) (labelHeight x))=φ (c,rayPt χ c s (1/2)) :=
    congrArg (fun z=>φ (c,z)) (h1.symm.trans hx)
  rw [ray_phi hd C (hN c.2).1 (norm_labelPhase hu x) ht,ray_phi hd C (hN c.2).1 hs (by norm_num),← hh] at h2
  have hphase := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') h2
  cases x with
  | inl a=> norm_num [labelHeight] at hh
  | inr a=> exact hsu a.1 hphase.symm

/-- The actual closed puzzle piece at one sample ray, for the compact
moving graph. -/
noncomputable def piece {k : ℕ} (χ : ℂ × ℂ→ℂ) (u : Fin k→ℂ) (Y : Fin k→N→ℂ)
    (s : ℂ) (c : N) : Set ℂ :=
  connectedComponentIn (range (fun x=>graphPoint χ u Y (c,x)))ᶜ (rayPt χ c s (1/2))

/-- Genuine combinatorial position of every critical-orbit point is
constant on a connected set of repelling infinite-orbit parameters.
Uses the fully proved moving-graph separation criterion and actual
Böttcher motion and landing. -/
theorem critical_position_constant {k : ℕ} (hd : 2≤d) (C : GlobalChart d φ χ)
    (hcon : IsPreconnected N) (hN : N⊆RepellingInfinite d)
    {u : Fin k→ℂ} (hu : ∀ i,‖u i‖=1)
    {Y : Fin k→N→ℂ} (hmove : Continuous (graphPoint χ u Y))
    (hrel : ∀ c c' : N,∀ x y : RayGraphIndex k,graphPoint χ u Y (c,x)=graphPoint χ u Y (c,y) →
      graphPoint χ u Y (c',x)=graphPoint χ u Y (c',y))
    (hland : ∀ i,∀ c : N,Tendsto (rayPt χ c (u i)) (𝓝[>] 0) (𝓝 (Y i c)))
    (hcrit : ∀ i,∀ c : N,∀ j,criticalOrbit d c j≠Y i c)
    {s : ℂ} (hs : ‖s‖=1) (hsu : ∀ i,s≠u i) (j : ℕ) {c c' : N}
    (h : criticalOrbit d c j∈closure (piece χ u Y s c)) :
    criticalOrbit d c' j∈closure (piece χ u Y s c') := by
  have : PreconnectedSpace N := Subtype.preconnectedSpace hcon
  have hU : Continuous (fun a : N=>rayPt χ a s (1/2)) := by
    have hin : Continuous (fun a : N=>((a:ℂ),(Real.exp (1/2):ℂ)*s)) := by fun_prop
    have hm : ∀ a : N,((a:ℂ),(Real.exp (1/2):ℂ)*s)∈dynamicalRound d :=
      fun a=>PeriodicParameterExclusion.target_any hs
        (by rw [greenPotential_zero_of_mem hd (hN a.2).1]; norm_num)
    exact C.chi_cont.comp_continuous hin hm
  have hV : Continuous (fun a : N=>criticalOrbit d a j) := (continuous_criticalOrbit d j).comp continuous_subtype_val
  have hUavoid : ∀ a x,graphPoint χ u Y (a,x)≠rayPt χ a s (1/2) :=
    fun a x h=>base_notMem_graph hd C hN hu hland hs hsu a ⟨x,h⟩
  have hVavoid : ∀ a x,graphPoint χ u Y (a,x)≠criticalOrbit d a j :=
    fun a x h=>criticalOrbit_notMem_graph hd C hN hu hland hcrit a j ⟨x,h⟩
  have hGc : IsClosed (range fun x=>graphPoint χ u Y (c,x)) :=
    (isCompact_range (hmove.comp (continuous_const.prodMk continuous_id))).isClosed
  have hc := (GeneralMultibrot.MovingGraphSeparation.closure_comp hGc _ h).resolve_right
    (criticalOrbit_notMem_graph hd C hN hu hland hcrit c j)
  apply subset_closure
  by_contra hne
  exact (GeneralMultibrot.MovingGraphSeparation.separated_const hmove hrel hU hV hUavoid hVavoid
    (s₀:=c') hne c) hc

end GeneralMultibrot.RepellingRayGraph
