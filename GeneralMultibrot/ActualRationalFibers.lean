module

public import GeneralMultibrot.RepellingRayGraph

@[expose] public section

/-! Actual rational parameter ray fibers and genuine ray-portrait stability.
The topological reduction uses the actual parameter and dynamical charts,
all rational ray landings, and the proved moving-graph constancy. The
identification of a particular renormalization copy with its finite
portrait description is a separate geometric theorem, not assumed
unconditionally by the definitions below. -/

open Set Filter Topology Metric Complex Function
open scoped unitInterval

namespace GeneralMultibrot.ActualRationalFibers
open DynamicalBoettcherGlobal DynamicalRays RepellingLandingMotion RepellingRayGraph
open GeneralMultibrot.CutTopology

set_option maxHeartbeats 1000000

/-- The actual landing function where the ray lands; values on unavailable
nonlanding phases are irrelevant to the rational graph. -/
noncomputable def landingPoint (χ : ℂ × ℂ→ℂ) (c u : ℂ) : ℂ := by
  classical
  exact if h : ∃ z : ℂ,Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 z)
    then Classical.choose h else 0

theorem landingPoint_spec {χ : ℂ × ℂ→ℂ} {c u z : ℂ}
    (h : Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 z)) :
    Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 (landingPoint χ c u)) := by
  have he : ∃ z : ℂ,Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 z) := ⟨z,h⟩
  classical
  unfold landingPoint
  simp only [he,dite_true]
  exact Classical.choose_spec he

theorem landingPoint_eq {χ : ℂ × ℂ→ℂ} {c u z : ℂ}
    (h : Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 z)) :
    landingPoint χ c u=z :=
  tendsto_nhds_unique (landingPoint_spec h) h

noncomputable def canonicalGraphPoint {k : ℕ} (χ : ℂ × ℂ→ℂ) (u : Fin k→ℂ)
    (c : ℂ) : RayGraphIndex k→ℂ
  | Sum.inl w => rayPt χ c w 1
  | Sum.inr a => if (a.2:ℝ)=0 then landingPoint χ c (u a.1)
                 else rayPt χ c (u a.1) a.2

noncomputable def canonicalGraph {k : ℕ} (χ : ℂ × ℂ→ℂ) (u : Fin k→ℂ) (c : ℂ) : Set ℂ :=
  range (canonicalGraphPoint χ u c)

noncomputable def canonicalPiece {k : ℕ} (χ : ℂ × ℂ→ℂ) (u : Fin k→ℂ) (s c : ℂ) : Set ℂ :=
  connectedComponentIn (canonicalGraph χ u c)ᶜ (rayPt χ c s (1/2))

theorem canonicalGraph_eq {k : ℕ} {χ : ℂ × ℂ→ℂ} {N : Set ℂ} {u : Fin k→ℂ}
    {Y : Fin k→N→ℂ} (hland : ∀ i,∀ c : N,Tendsto (rayPt χ c (u i)) (𝓝[>] 0) (𝓝 (Y i c)))
    (c : N) : canonicalGraph χ u c = range (fun x=>graphPoint χ u Y (c,x)) := by
  have he : canonicalGraphPoint χ u c = fun x=>graphPoint χ u Y (c,x) := by
    funext x
    cases x with
    | inl a=>rfl
    | inr a =>
      change (if (a.2:ℝ)=0 then landingPoint χ c (u a.1) else rayPt χ c (u a.1) a.2) =
        (if (a.2:ℝ)=0 then Y a.1 c else rayPt χ c (u a.1) a.2)
      rw [landingPoint_eq (hland a.1 c)]
  exact congrArg range he

/-- The genuine parameter cuts made of two rational rays landing together.
Only cuts avoiding the base point are included in its closed-cut fiber. -/
noncomputable def actualRationalCuts {d : ℕ} (E : ParameterRaysCore.ExteriorData d) (c : ℂ) : Set (Set ℂ) :=
  {L | ∃ u v r : ℂ, (∃ q : ℕ,0<q∧u^q=1) ∧ (∃ q : ℕ,0<q∧v^q=1) ∧
      ‖u‖=1 ∧ ‖v‖=1 ∧
      Tendsto (ParameterRaysCore.rayPt E u) (𝓝[>] 0) (𝓝 r) ∧
      Tendsto (ParameterRaysCore.rayPt E v) (𝓝[>] 0) (𝓝 r) ∧
      L=ParameterRaysCore.closedRay E u r∪ParameterRaysCore.closedRay E v r ∧ c∉L}

noncomputable def actualRationalFiber {d : ℕ} (E : ParameterRaysCore.ExteriorData d) (c : ℂ) : Set ℂ :=
  closedCutFiber (multibrotSet d) (actualRationalCuts E c) c

theorem actualRationalCuts_line {d : ℕ} (hd : 2≤d) (E : ParameterRaysCore.ExteriorData d) (c : ℂ) :
    ∀ L∈actualRationalCuts E c, c∉L ∧ ∃ r,Line (multibrotSet d) L r := by
  rintro L ⟨u,v,r,huq,hvq,hu,hv,h1,h2,rfl,hc⟩
  exact ⟨hc, r,ParameterRaysCore.actual_ray_pair_line hd E hu hv h1 h2⟩

theorem actualRationalFiber_connected {d : ℕ} (hd : 2≤d)
    (E : ParameterRaysCore.ExteriorData d) (hM : IsConnected (multibrotSet d))
    {c : ℂ} (hc : c∈multibrotSet d) :
    IsPreconnected (actualRationalFiber E c) :=
  fiber_conn hM.isPreconnected (isCompact_multibrotSet_of_two_le hd) hc _ (actualRationalCuts_line hd E c)

/-- On the repelling infinite-orbit class, the entire true critical orbit
has constant finite rational ray portrait position throughout a connected
parameter set. The graph is canonical, independent of how its landing
point functions were selected during the proof. -/
theorem canonical_piece_position_constant {d k : ℕ} (hd : 2≤d)
    {φ χ : ℂ × ℂ→ℂ} (C : GlobalChart d φ χ)
    {N : Set ℂ} (hcon : IsPreconnected N) (hN : N⊆RepellingInfinite d)
    {u : Fin k→ℂ} (hu : ∀ i,‖u i‖=1) {m n : Fin k→ℕ} (hn : ∀ i,0<n i)
    (hphase : ∀ i,(u i^(d^m i))^(d^n i)=u i^(d^m i))
    {s : ℂ} (hs : ‖s‖=1) (hsu : ∀ i,s≠u i) (j : ℕ) {c c' : ℂ}
    (hc : c∈N) (hc' : c'∈N)
    (h : criticalOrbit d c j∈closure (canonicalPiece χ u s c)) :
    criticalOrbit d c' j∈closure (canonicalPiece χ u s c') := by
  obtain ⟨Y,hmove,hland,hcrit,hrel⟩ := exists_actual_graph_motion hd C hcon hN hu hn hphase
  have hcEq : canonicalPiece χ u s c=piece χ u Y s ⟨c,hc⟩ := by
    unfold canonicalPiece piece
    rw [canonicalGraph_eq hland ⟨c,hc⟩]
  have hc'Eq : canonicalPiece χ u s c'=piece χ u Y s ⟨c',hc'⟩ := by
    unfold canonicalPiece piece
    rw [canonicalGraph_eq hland ⟨c',hc'⟩]
  rw [hcEq] at h
  rw [hc'Eq]
  exact critical_position_constant hd C hcon hN hu hmove hrel hland hcrit hs hsu j h

/-- A finite portrait definition of a candidate small copy: wake side of
an actual closed parameter ray pair, and the critical-value return orbit
stays in the closure of the actual marked dynamical puzzle piece. -/
noncomputable def portraitSet {d k : ℕ} (χ : ℂ × ℂ→ℂ) (u : Fin k→ℂ) (s : ℂ)
    (L : Set ℂ) (a r : ℂ) (p : ℕ) : Set ℂ :=
  {c | c∈multibrotSet d ∧
    (c=r ∨ (c∉L ∧ c∉connectedComponentIn Lᶜ a ∧
      ∀ j : ℕ,criticalOrbit d c (j*p+1)∈closure (canonicalPiece χ u s c)))}

/-- A connected set of actual repelling infinite-orbit parameters meeting
this finite portrait stays in that portrait. This is the degree-independent
fiber/copied-portrait transport, not a claim of the missing tuning theorem
identifying every actual renormalization with the portrait. -/
theorem portrait_stable {d k : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ→ℂ} (C : GlobalChart d φ χ)
    {N : Set ℂ} (hcon : IsPreconnected N) (hN : N⊆RepellingInfinite d)
    {u : Fin k→ℂ} (hu : ∀ i,‖u i‖=1) {m n : Fin k→ℕ} (hn : ∀ i,0<n i)
    (hphase : ∀ i,(u i^(d^m i))^(d^n i)=u i^(d^m i))
    {s : ℂ} (hs : ‖s‖=1) (hsu : ∀ i,s≠u i)
    {L : Set ℂ} {a r : ℂ} (hL : Line (multibrotSet d) L r)
    (hr : r∉RepellingInfinite d) {p : ℕ} {c : ℂ} (hc : c∈N)
    (h : c∈portraitSet (d:=d) χ u s L a r p) :
    N⊆portraitSet (d:=d) χ u s L a r p := by
  have hne : ∀ y∈N,y≠r := fun y hy he=>hr (he ▸ hN hy)
  have hcut : N⊆Lᶜ := by
    intro y hy hyL
    have h1 : y∈multibrotSet d ∩ L := ⟨(hN hy).1,hyL⟩
    rw [hL.2] at h1
    exact hne y hy h1
  have hcc := h.2.resolve_left (hne c hc)
  intro y hy
  refine ⟨(hN hy).1,Or.inr ⟨hcut hy,?_,fun j=>?_⟩⟩
  · intro hyW
    have hsub := hcon.subset_connectedComponentIn hy hcut hc
    rw [← connectedComponentIn_eq hyW] at hsub
    exact hcc.2.1 hsub
  · exact canonical_piece_position_constant hd C hcon hN hu hn hphase hs hsu (j*p+1) hc hy (hcc.2.2 j)

/-- Actual rational-ray fiber containment in a finite marked portrait
whenever the fiber belongs to the repelling infinite-orbit class.
This reduces the genuine small-copy containment to the renormalization
portrait identification and exclusion of exceptional parameters. -/
theorem rationalFiber_subset_portrait {d k : ℕ} (hd : 2≤d)
    (E : ParameterRaysCore.ExteriorData d) (hM : IsConnected (multibrotSet d))
    {φ χ : ℂ × ℂ→ℂ} (C : GlobalChart d φ χ)
    {u : Fin k→ℂ} (hu : ∀ i,‖u i‖=1) {m n : Fin k→ℕ} (hn : ∀ i,0<n i)
    (hphase : ∀ i,(u i^(d^m i))^(d^n i)=u i^(d^m i))
    {s : ℂ} (hs : ‖s‖=1) (hsu : ∀ i,s≠u i)
    {L : Set ℂ} {a r : ℂ} (hL : Line (multibrotSet d) L r)
    (hr : r∉RepellingInfinite d) {p : ℕ} {c : ℂ} (hc : c∈multibrotSet d)
    (hF : actualRationalFiber E c⊆RepellingInfinite d)
    (h : c∈portraitSet (d:=d) χ u s L a r p) :
    actualRationalFiber E c⊆portraitSet (d:=d) χ u s L a r p :=
  portrait_stable hd C (actualRationalFiber_connected hd E hM hc) hF hu hn hphase hs hsu hL hr
    (mem_closedCutFiber hc (fun L hL=>(actualRationalCuts_line hd E c L hL).1)) h

end GeneralMultibrot.ActualRationalFibers
