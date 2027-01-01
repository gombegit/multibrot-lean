/-
Private general-degree Multibrot. A finite family of actual
landed paired dynamical rays in the one genuine compact fine
island. Each pair is physically two-sided and supplies two
distinct actual ordinary phases. All chosen pair-cut rays are
closed and intersect the global filled Julia exactly at their
physical common landing cusp. Compact actual path-contact sets
avoiding those cusps therefore admit a genuine common positive
neighborhood avoiding EVERY actual paired cut.
-/
module
public import GeneralMultibrot.CanonicalActualSmallSameSideComplete

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.PrimitiveExteriorAccess.ExteriorStrip (shifted_fundamental)

structure ActualOrdinaryPairedCut {d:ℕ} (hd:2≤d) (c:ℂ) (K:Set ℂ) (θ:ℂ→ℂ) where
  A : ℝ
  B : ℝ
  p : ℂ
  AB : A<B
  B1 : B<A+1
  pK : p∈K
  landA : Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 p)
  landB : Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 p)
  occupiedU : (K∩connectedComponentIn (actualClosedRay hd c A p∪actualClosedRay hd c B p)ᶜ
      (physicalStrip hd c (1,(A+B)/2))).Nonempty
  occupiedV : (K∩connectedComponentIn (actualClosedRay hd c A p∪actualClosedRay hd c B p)ᶜ
      (physicalStrip hd c (1,(B+A+1)/2))).Nonempty
  qA : ℂ
  qB : ℂ
  qAN : ‖qA‖=1
  qBN : ‖qB‖=1
  qAB : qA≠qB
  limitA : Tendsto (θ∘completedRay hd c A p) (𝓝[>] 0) (𝓝 qA)
  limitB : Tendsto (θ∘completedRay hd c B p) (𝓝[>] 0) (𝓝 qB)

namespace ActualOrdinaryPairedCut
variable {d:ℕ} {hd:2≤d} {c:ℂ} {K:Set ℂ} {θ:ℂ→ℂ}
def cut (M:ActualOrdinaryPairedCut hd c K θ) : Set ℂ :=
  actualClosedRay hd c M.A M.p∪actualClosedRay hd c M.B M.p

theorem line (M:ActualOrdinaryPairedCut hd c K θ) (hc:c∈multibrotSet d) :
    CutTopology.Line (filledJuliaSet d c) M.cut M.p :=
  actual_closed_pair_line hd hc M.landA M.landB

/-- Each actual ordinary marked cusp phase admits a genuine
distinct companion from its actual pair, normalized to the exact
next real turn interval after the chosen original a. -/
theorem real_companion (M:ActualOrdinaryPairedCut hd c K θ) {P:ℂ→ℂ}
    {h:ℝ} (R:ReflectedOrdinaryEnd θ P h) {a:ℝ}
    (ha:R.axisPhase a=M.qA∨R.axisPhase a=M.qB) :
    ∃ b:ℝ,a<b∧b<a+1∧(R.axisPhase b=M.qA∨R.axisPhase b=M.qB)∧
      ((Tendsto (θ∘completedRay hd c M.A M.p) (𝓝[>] 0) (𝓝 (R.axisPhase a))∧
        Tendsto (θ∘completedRay hd c M.B M.p) (𝓝[>] 0) (𝓝 (R.axisPhase b)))∨
       (Tendsto (θ∘completedRay hd c M.A M.p) (𝓝[>] 0) (𝓝 (R.axisPhase b))∧
        Tendsto (θ∘completedRay hd c M.B M.p) (𝓝[>] 0) (𝓝 (R.axisPhase a)))) := by
  have hNorm {q:ℂ} (hq:‖q‖=1) (hne:R.axisPhase a≠q) :
      ∃ b:ℝ,a<b∧b<a+1∧R.axisPhase b=q := by
    obtain ⟨x,hx⟩ := R.axisPhase_onto_sphere hq
    obtain ⟨n,hn,hn'⟩ := shifted_fundamental a x
    let b:=x-(n:ℝ)
    have hb : R.axisPhase b=q := by
      have he:=R.axisPhase_period b n
      rw [show b+(n:ℝ)=x by dsimp [b];ring,hx] at he
      exact he.symm
    have hab : a<b := by
      have hle:a≤b := by dsimp [b];linarith
      refine lt_of_le_of_ne hle ?_
      intro he;exact hne (he.symm ▸ hb)
    exact ⟨b,hab,by dsimp [b];push_cast at hn';linarith,hb⟩
  rcases ha with ha|ha
  · obtain ⟨b,hb,hb1,hq⟩:=hNorm M.qBN (by rw [ha];exact M.qAB)
    exact ⟨b,hb,hb1,Or.inr hq,Or.inl ⟨ha.symm ▸ M.limitA,hq.symm ▸ M.limitB⟩⟩
  · obtain ⟨b,hb,hb1,hq⟩:=hNorm M.qAN (by rw [ha];exact M.qAB.symm)
    exact ⟨b,hb,hb1,Or.inl hq,Or.inr ⟨hq.symm ▸ M.limitA,ha.symm ▸ M.limitB⟩⟩

end ActualOrdinaryPairedCut

/-- The actual complete finite pair-cut family: no formal topological
choice of arbitrary circle endpoints. The entire finite marked
phase set consists exactly of real landed ordinary pair limits. -/
structure ActualPairedCutSystem {d:ℕ} (hd:2≤d) (c:ℂ) (K:Set ℂ) (θ:ℂ→ℂ) (C:Set ℂ) where
  m : ℕ
  pair : Fin m→ActualOrdinaryPairedCut hd c K θ
  phase : ∀ q:ℂ,q∈C↔∃ j:Fin m,q=(pair j).qA∨q=(pair j).qB

namespace ActualPairedCutSystem
variable {d:ℕ} {hd:2≤d} {c:ℂ} {K:Set ℂ} {θ:ℂ→ℂ} {C:Set ℂ}
variable (S₀:ActualPairedCutSystem hd c K θ C)

def cuts : Set ℂ := ⋃ j,(S₀.pair j).cut

theorem cuts_closed (hc:c∈multibrotSet d) : IsClosed S₀.cuts :=
  isClosed_iUnion_of_finite fun j=>(S₀.pair j).line hc |>.1

/-- Uniform physical cut-free neighborhood of the ACTUAL compact
contact set of a cusp-free path. It suffices to avoid the marked
physical cusp landing points, since the rest of all actual rays
are outside the filled Julia. -/
theorem contact_uniform_avoids_cuts (hc:c∈multibrotSet d)
    {D:Set ℂ} (hD:IsCompact D) (hDF:D⊆filledJuliaSet d c)
    (hNo:∀ j:Fin S₀.m,(S₀.pair j).p∉D) :
    ∃ δ>0,∀ z∈D,ball z δ⊆S₀.cutsᶜ := by
  have hSub : D⊆S₀.cutsᶜ := by
    intro z hz hCuts
    obtain ⟨j,hj⟩:=mem_iUnion.mp hCuts
    have he : z∈{(S₀.pair j).p} := ((S₀.pair j).line hc).2 ▸ (show z∈filledJuliaSet d c∩(S₀.pair j).cut from ⟨hDF hz,hj⟩)
    exact hNo j ((mem_singleton_iff.mp he) ▸ hz)
  obtain ⟨δ,hδ,hth⟩:=hD.exists_thickening_subset_open (S₀.cuts_closed hc).isOpen_compl hSub
  exact ⟨δ,hδ,fun z hz x hx=>hth (Metric.mem_thickening_iff.mpr ⟨z,hz,mem_ball.mp hx⟩)⟩


/-- Once actual real mark list and paired cut family are chosen,
all sufficiently small actual lower-lower excursions from a
compact cusp-free physical contact set lie on the EXACT SAME
translated side. The proof derives companion-side matching from
actual cut avoidance; no matching assumption remains. -/
theorem actual_small_contact_same_side (hc:c∈multibrotSet d)
    {Y:Set ℂ} {φ P:ℂ→ℂ} {h:ℝ}
    (E:ExteriorPair K φ θ) (hK:IsCompact K) (hKF:K⊆filledJuliaSet d c)
    (hYK:Y⊆Kᶜ) (A:UniversalEnd Y (𝓝ˢ K) θ P h) (R:ReflectedOrdinaryEnd θ P h)
    (hC:C.Finite) {m:ℕ} (r:ℕ→ℝ)
    (hCover : ∀ x:ℝ,R.axisPhase x∈C↔∃ i:Fin m,∃ n:ℤ,x=r i+n)
    (hSide : ∀ x:ℝ,R.axisPhase x∉C→∃ i:Fin m,∃ n:ℤ,x∈Ioo (r i+n) (r (i+1)+n))
    (hNext:∀ i:Fin m,∀ n:ℤ,R.axisPhase (r (i+1)+n)∈C)
    {D:Set ℂ} (hD:IsCompact D) (hDK:D⊆K) (hNo:∀ j:Fin S₀.m,(S₀.pair j).p∉D) :
    ∃ δ>0,∀ p∈D,∀ {J L:Set ℝ} (β:ProperIdealPath h 0 0 J L),
      (∀ t∈Ioo (0:I) 1,P (β.path t)∈ball p δ)→
      R.axisPhase (β.path 0).re∉C→R.axisPhase (β.path 1).re∉C→
      ∃ i:Fin m,∃ n:ℤ,(β.path 0).re∈Ioo (r i+n) (r (i+1)+n)∧
        (β.path 1).re∈Ioo (r i+n) (r (i+1)+n) := by
  obtain ⟨ε,hε,hExact⟩ := actual_uniform_small_gap_same_exact_side E hK hYK A R hC r hCover hSide hNext
  obtain ⟨η,hη,hAvoid⟩ := S₀.contact_uniform_avoids_cuts hc hD (hDK.trans hKF) hNo
  refine ⟨min ε η,lt_min hε hη,fun p hp J L β hβ hx hy=>?_⟩
  apply hExact p (hDK hp) β (fun t ht=>ball_subset_ball (min_le_left _ _) (hβ t ht)) hx hy
  intro a ha
  obtain ⟨j,hj⟩ := (S₀.phase _).mp ha
  let M:=S₀.pair j
  obtain ⟨b,hab,hb1,hbC,hMark⟩ := M.real_companion R hj
  have hbC' : R.axisPhase b∈C := (S₀.phase _).mpr ⟨j,hbC⟩
  refine ⟨b,hab,hb1,hbC',?_⟩
  apply actual_physical_ray_pair_same_ordinary_side hd hc M.AB M.B1 M.landA M.landB
    E hK hKF M.pK A.af hYK R hab hb1 hMark M.occupiedU M.occupiedV β
  · intro t ht hCut
    have h : P (β.path t)∉S₀.cuts := hAvoid p hp (ball_subset_ball (min_le_right _ _) (hβ t ht))
    exact h (mem_iUnion.mpr ⟨j,hCut⟩)
  · rintro (h|h)
    · exact hx (h ▸ ha)
    · exact hx (h ▸ hbC')
  · rintro (h|h)
    · exact hy (h ▸ ha)
    · exact hy (h ▸ hbC')

end ActualPairedCutSystem

end GeneralMultibrot.CanonicalFullContinuum
