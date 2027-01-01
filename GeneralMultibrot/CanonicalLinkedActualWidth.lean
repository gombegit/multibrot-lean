/-
Private general-degree Multibrot.
Actual canonical universal-cover rectangles with alternating marked ideal sides
have width product at most one (AL §5.1.4). The crossing is derived from an
actual Jordan separation of proper leaves, not assumed as a crossing axiom.
-/
module
public import GeneralMultibrot.CanonicalAlternatingCrosscuts
public import GeneralMultibrot.CanonicalRectangleCrossing
public import GeneralMultibrot.TauCeti.Topology.Path.Extend.Ioo
public import GeneralMultibrot.TauCeti.Order.Interval.Set.Injective

@[expose] public section
open Set Filter Topology Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.FoliatedRectangleFlow (Bx)

/-- Actual ideal-side rectangles: all leaves have endpoint limits in
the marked intervals of the real boundary of one genuine upper half-plane. -/
structure MarkedHPRectangle (W : ℝ) (A B : Set ℝ) (F G : ℂ→ℂ) : Prop where
  pos : 0<W
  d : DifferentiableOn ℂ F (Bx W)
  d' : DifferentiableOn ℂ G upperHP
  m : MapsTo F (Bx W) upperHP
  m' : MapsTo G upperHP (Bx W)
  l : ∀ z∈Bx W,G (F z)=z
  r : ∀ w∈upperHP,F (G w)=w
  start : ∀ s∈Ioo 0 W,∃ a∈A,Tendsto (fun y : ℝ=>F (s+y*Complex.I)) (𝓝[>] 0) (𝓝 (a:ℂ))
  fin : ∀ s∈Ioo 0 W,∃ b∈B,Tendsto (fun y : ℝ=>F (s+y*Complex.I)) (𝓝[<] 1) (𝓝 (b:ℂ))

lemma MarkedHPRectangle.leaf_path {W : ℝ} {A B : Set ℝ} {F G : ℂ→ℂ}
    (H : MarkedHPRectangle W A B F G) {s a b : ℝ} (hs : s∈Ioo 0 W)
    (ha : Tendsto (fun y : ℝ=>F (s+y*Complex.I)) (𝓝[>] 0) (𝓝 (a:ℂ)))
    (hb : Tendsto (fun y : ℝ=>F (s+y*Complex.I)) (𝓝[<] 1) (𝓝 (b:ℂ)))
    (hab : a≠b) :
    ∃ α : Path (a:ℂ) (b:ℂ), Injective α ∧
      (∀ y∈Ioo (0:I) 1,α y=F (s+(y:ℝ)*Complex.I)) ∧
      ∀ y∈Ioo (0:I) 1,0<(α y).im := by
  let f : ℝ→ℂ := fun y=>F (s+y*Complex.I)
  have hf : ContinuousOn f (Ioo 0 1) := H.d.continuousOn.comp (by fun_prop)
    (fun y hy=>bx_pt hs hy)
  let α := Path.ofContinuousOnIoo (a:=0) (b:=1) zero_lt_one hf ha hb
  have hval : ∀ y∈Ioo (0:I) 1, α y=f y := by
    intro y hy
    rw [Path.ofContinuousOnIoo_apply_of_mem_Ioo _ _ _ _ hy]
    congr 1
    simp [AffineMap.lineMap_apply_ring]
  have hmem : ∀ y∈Ioo (0:I) 1,α y∈upperHP := by
    intro y hy
    rw [hval y hy]
    exact H.m (bx_pt hs (show (y:ℝ)∈Ioo 0 1 from hy))
  have hi : InjOn α (Ioo 0 1) := by
    intro x hx y hy e
    rw [hval x hx,hval y hy] at e
    have ee := congrArg G e
    change G (F (s+(x:ℝ)*Complex.I))=G (F (s+(y:ℝ)*Complex.I)) at ee
    rw [H.l _ (bx_pt hs (show (x:ℝ)∈Ioo 0 1 from hx)),
      H.l _ (bx_pt hs (show (y:ℝ)∈Ioo 0 1 from hy))] at ee
    apply Subtype.ext
    simpa using congrArg Complex.im ee
  have h0 : α 0∉upperHP := by rw [α.source]; simp [upperHP]
  have h1 : α 1∉upperHP := by rw [α.target]; simp [upperHP]
  refine ⟨α,?_,hval,fun y hy=>hmem y hy⟩
  intro x y e
  rcases TauCeti.eq_or_eq_endpoints_of_notMem_of_forall_mem_Ioo h0 h1 hmem hi
      ⟨unitInterval.nonneg x,unitInterval.le_one x⟩
      ⟨unitInterval.nonneg y,unitInterval.le_one y⟩ e with h|⟨hx,hy⟩|⟨hx,hy⟩
  · exact h
  · rw [hx,hy,α.source,α.target] at e
    exact False.elim (hab (ofReal_injective e))
  · rw [hx,hy,α.source,α.target] at e
    exact False.elim (hab (ofReal_injective e.symm))

/-- The exact geometric width exclusion for two alternating pairs of
actual ideal boundary sides. Every pair of vertical leaves crosses, by
the Jordan crosscut theorem; the length-area bound then yields A*B≤1. -/
theorem actual_linked_rectangle_width {W V : ℝ} {A B C D : Set ℝ}
    {F G P Q : ℂ→ℂ}
    (H : MarkedHPRectangle W A B F G)
    (K : MarkedHPRectangle V C D P Q)
    (horder : ∀ a∈A,∀ b∈B,∀ c∈C,∀ d∈D,
      a<c ∧ c<b ∧ d∉Icc a b) :
    W*V≤1 := by
  let T := Q ∘ F
  let R := G ∘ P
  have L : BI W V T R := ⟨K.d'.comp H.d H.m,K.m'.comp H.m,
    H.d'.comp K.d K.m,H.m'.comp K.m,
    (fun z hz=>by dsimp [T,R]; rw [K.r _ (H.m hz),H.l z hz]),
    (fun z hz=>by dsimp [T,R]; rw [H.r _ (K.m hz),K.l z hz])⟩
  have hc : ∀ s∈Ioo 0 W,∀ t∈Ioo 0 V,
      ∃ y∈Ioo (0:ℝ) 1,(T (s+y*Complex.I)).re=t := by
    intro s hs t ht
    obtain ⟨a,ha,ha'⟩ := H.start s hs
    obtain ⟨b,hb,hb'⟩ := H.fin s hs
    obtain ⟨c,hc,hc'⟩ := K.start t ht
    obtain ⟨d,hd,hd'⟩ := K.fin t ht
    obtain ⟨hac,hcb,hdab⟩ := horder a ha b hb c hc d hd
    have hab := hac.trans hcb
    have hcd : c≠d := fun e=>hdab (e ▸ (show c∈Icc a b from ⟨hac.le,hcb.le⟩))
    obtain ⟨α,hαi,hα,hαH⟩ := H.leaf_path hs ha' hb' hab.ne
    obtain ⟨β,hβi,hβ,hβH⟩ := K.leaf_path ht hc' hd' hcd
    obtain ⟨x,hx,y,hy,e⟩ := alternating_halfplane_crosscuts hab hac hcb hdab α β hαi hαH hβH
    rw [hα x hx,hβ y hy] at e
    refine ⟨x,hx,?_⟩
    change (Q (F (s+(x:ℝ)*Complex.I))).re=t
    rw [e,K.l _ (bx_pt ht (show (y:ℝ)∈Ioo 0 1 from hy))]
    simp
  have he := L.ab (a:=V) (b:=W) K.pos H.pos le_rfl hc
  simpa [mul_comm] using he

end GeneralMultibrot.CanonicalIdeal
