/- Degree-independent finite covering sections from pinned Kurik RootCont, Apache-2.0, 1927e00ddc59c199d6968d699b3ab8f20c5e8296. -/
module
public import GeneralMultibrot.UnboundedPLYReturn
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.FiniteRootSheets
set_option maxHeartbeats 2500000
/-- A finite set that depends continuously on a point of a convex open set has a continuous selection through every point. -/
theorem exists_section {Pm : Type*} [NormedAddCommGroup Pm] [NormedSpace ℝ Pm] {D : Set Pm} (hD : IsOpen D) (hDc : Convex ℝ D) {n : ℕ} {V : Pm → Set ℂ}
    (hloc : ∀ x ∈ D, ∃ (U : Set Pm) (u : Fin n → Pm → ℂ), IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧ (∀ i, ContinuousOn (u i) U) ∧
      (∀ s ∈ U, V s = range fun i => u i s) ∧ ∀ s ∈ U, ∀ i j, u i s = u j s → i = j)
    {x₀ : Pm} {z₀ : ℂ} (hx₀ : x₀ ∈ D) (hz₀ : z₀ ∈ V x₀) : ∃ w : Pm → ℂ, ContinuousOn w D ∧ w x₀ = z₀ ∧ ∀ s ∈ D, w s ∈ V s := by
  set E := {e : D × ℂ // e.2 ∈ V e.1}
  set p : E → D := fun e => e.1.1 with hp
  have hpc : Continuous p := continuous_fst.comp continuous_subtype_val
  have hzc : Continuous fun e : E => e.1.2 := continuous_snd.comp continuous_subtype_val
  -- the sheets are open
  have hsheet : ∀ (U : Set Pm) (u : Fin n → Pm → ℂ), IsOpen U → (∀ i, ContinuousOn (u i) U) → (∀ s ∈ U, V s = range fun i => u i s) →
      (∀ s ∈ U, ∀ i j, u i s = u j s → i = j) → ∀ i, IsOpen {e : E | (p e : Pm) ∈ U ∧ e.1.2 = u i (p e)} := by
    intro U u hU hc hV hinj i
    rw [isOpen_iff_mem_nhds]
    rintro e ⟨he, hei⟩
    have h1 : ∀ᶠ e' in 𝓝 e, (p e' : Pm) ∈ U := (continuous_subtype_val.comp hpc).continuousAt.eventually (hU.mem_nhds he)
    have h2 : ∀ j, j ≠ i → ∀ᶠ e' in 𝓝 e, e'.1.2 ≠ u j (p e') := fun j hj => by
      have hcj : ContinuousAt (fun e' : E => u j (p e')) e :=
        ContinuousAt.comp (g := u j) (f := fun e' : E => ((p e' : D) : Pm)) ((hc j).continuousAt (hU.mem_nhds he)) (continuous_subtype_val.comp hpc).continuousAt
      exact ((hzc.continuousAt.sub hcj).eventually_ne (sub_ne_zero.2 fun h => hj (hinj _ he _ _ (by beta_reduce at h; rw [← h, hei])))).mono fun _ h => sub_ne_zero.1 h
    have h3 : ∀ᶠ e' in 𝓝 e, ∀ j, j ≠ i → e'.1.2 ≠ u j (p e') := eventually_all.2 fun j => by
      by_cases hj : j = i
      · exact Eventually.of_forall fun _ h => absurd hj h
      · exact (h2 j hj).mono fun _ h _ => h
    filter_upwards [h1, h3] with e' a b
    refine ⟨a, ?_⟩
    have h4 := e'.2
    rw [hV _ a] at h4
    obtain ⟨j, hj⟩ := h4
    by_cases hji : j = i
    · rw [← hji]; exact hj.symm
    · exact absurd hj.symm (b j hji)
  -- `p` is a covering
  have hcov : IsCoveringMap p := by
    rw [isCoveringMap_iff_isCoveringMapOn_univ]
    refine IsClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn ?_ ?_ ?_
    · rw [isClosedMap_iff_comap_nhds_le]
      intro x O hO
      rw [mem_nhdsSet_iff_forall] at hO
      obtain ⟨U, u, hU, hxU, hUD, hc, hV, hinj⟩ := hloc x x.2
      have h1 : ∀ i, ∀ᶠ y : D in 𝓝 x, ∃ hy : (y : Pm) ∈ U, (⟨(y, u i y), by rw [hV y hy]; exact ⟨i, rfl⟩⟩ : E) ∈ O := fun i => by
        have h2 : (x : Pm) ∈ U := hxU
        set σ : {y : D // (y : Pm) ∈ U} → E := fun y => ⟨(y.1, u i y.1), by rw [hV _ y.2]; exact ⟨i, rfl⟩⟩
        have hσ : Continuous σ := by
          refine Continuous.subtype_mk (continuous_subtype_val.prodMk ?_) _
          exact (hc i).comp_continuous (continuous_subtype_val.comp continuous_subtype_val) fun y => y.2
        have hopen : IsOpen {y : D | (y : Pm) ∈ U} := hU.preimage continuous_subtype_val
        have h3 : σ ⁻¹' O ∈ 𝓝 (⟨x, h2⟩ : {y : D // (y : Pm) ∈ U}) := hσ.continuousAt.preimage_mem_nhds (hO _ rfl)
        have h4 := hopen.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds h3
        filter_upwards [h4] with y hy
        obtain ⟨y', hy', rfl⟩ := hy
        exact ⟨y'.2, hy'⟩
      have h2 : ∀ᶠ y : D in 𝓝 x, ∀ i, ∃ hy : (y : Pm) ∈ U, (⟨(y, u i y), by rw [hV y hy]; exact ⟨i, rfl⟩⟩ : E) ∈ O := eventually_all.2 h1
      have h3 : ∀ᶠ y : D in 𝓝 x, (y : Pm) ∈ U := continuous_subtype_val.continuousAt.eventually (hU.mem_nhds hxU)
      refine mem_comap.2 ⟨_, h2.and h3, ?_⟩
      rintro ⟨⟨y, z⟩, hz⟩ ⟨hy, hyU⟩
      have hz' : z ∈ V y := hz
      rw [hV y hyU] at hz'
      obtain ⟨i, rfl⟩ := hz'
      obtain ⟨_, h4⟩ := hy i
      exact h4
    · intro x _
      obtain ⟨U, u, hU, hxU, hUD, hc, hV, hinj⟩ := hloc x x.2
      refine Set.Finite.subset (Set.finite_range fun i : Fin n => (⟨(x, u i x), by rw [hV x hxU]; exact ⟨i, rfl⟩⟩ : E)) ?_
      rintro ⟨⟨y, z⟩, hz⟩ rfl
      have hz' : z ∈ V y := hz
      rw [hV y hxU] at hz'
      obtain ⟨i, rfl⟩ := hz'
      exact ⟨i, rfl⟩
    · refine IsLocalHomeomorphOn.mk _ _ fun e _ => ?_
      obtain ⟨U, u, hU, hxU, hUD, hc, hV, hinj⟩ := hloc (p e) (p e).2
      have h1 := e.2
      rw [hV _ hxU] at h1
      obtain ⟨i, hi⟩ := h1
      classical
      refine ⟨{
        toFun := p
        invFun := fun y => if hy : (y : Pm) ∈ U then ⟨(y, u i y), by rw [hV y hy]; exact ⟨i, rfl⟩⟩ else e
        source := {e : E | (p e : Pm) ∈ U ∧ e.1.2 = u i (p e)}
        target := {y : D | (y : Pm) ∈ U}
        map_source' := fun e he => he.1
        map_target' := fun y hy => by simp only [mem_ofPred_eq] at hy; simp only [hy, dite_true]; exact ⟨hy, rfl⟩
        left_inv' := fun e he => by
          rw [dite_eq_left he.1]
          exact Subtype.ext (Prod.ext rfl he.2.symm)
        right_inv' := fun y hy => by simp only [mem_ofPred_eq] at hy; simp only [hy, dite_true]; rfl
        open_source := hsheet U u hU hc hV hinj i
        open_target := hU.preimage continuous_subtype_val
        continuousOn_toFun := hpc.continuousOn
        continuousOn_invFun := by
          rw [continuousOn_iff_continuous_domRestrict]
          have : ({y : D | (y : Pm) ∈ U}.domRestrict fun y => if hy : (y : Pm) ∈ U then (⟨(y, u i y), by rw [hV y hy]; exact ⟨i, rfl⟩⟩ : E) else e) =
              fun y => ⟨(y.1, u i y.1), by rw [hV _ y.2]; exact ⟨i, rfl⟩⟩ := by
            funext y; exact dite_eq_left y.2
          rw [this]
          refine Continuous.subtype_mk (continuous_subtype_val.prodMk ?_) _
          exact (hc i).comp_continuous (continuous_subtype_val.comp continuous_subtype_val) fun y => y.2 }, ⟨hxU, hi.symm⟩, fun _ _ => rfl⟩
  have hct : ContractibleSpace D := hDc.contractibleSpace ⟨x₀, hx₀⟩
  have : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
  obtain ⟨F, ⟨h1, h2⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id D) ⟨x₀, hx₀⟩ ⟨(⟨x₀, hx₀⟩, z₀), hz₀⟩ rfl
  classical
  refine ⟨fun s : Pm => if hs : s ∈ D then (F ⟨s, hs⟩).1.2 else 0, ?_, ?_, fun s hs => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (D.domRestrict fun s : Pm => if hs : s ∈ D then (F ⟨s, hs⟩).1.2 else 0) = fun s => (F s).1.2 := by
      funext s; exact dite_eq_left s.2
    rw [this]; exact hzc.comp F.continuous
  · simp only [hx₀, dite_true, h1]
  · simp only [hs, dite_true]
    have h3 := (F ⟨s, hs⟩).2
    have h4 : (F ⟨s, hs⟩).1.1 = ⟨s, hs⟩ := congrFun h2 ⟨s, hs⟩
    rwa [h4] at h3

/-- the local description of a finite set that depends continuously on `s ∈ D` -/
def Sheets {Pm : Type*} [TopologicalSpace Pm] (D : Set Pm) (n : ℕ) (V : Pm → Set ℂ) : Prop := ∀ x ∈ D, ∃ (U : Set Pm) (u : Fin n → Pm → ℂ), IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧
  (∀ i, ContinuousOn (u i) U) ∧ (∀ s ∈ U, V s = range fun i => u i s) ∧ ∀ s ∈ U, ∀ i j, u i s = u j s → i = j

lemma sheet_near {U : Set ℂ} {n : ℕ} {V : ℂ → Set ℂ} {u : Fin n → ℂ → ℂ} (hU : IsOpen U) (hc : ∀ i, ContinuousOn (u i) U)
    (hV : ∀ s ∈ U, V s = range fun i => u i s) (hinj : ∀ s ∈ U, ∀ i j, u i s = u j s → i = j) {w : ℂ → ℂ} {x : ℂ} (hx : x ∈ U)
    (hw : ContinuousAt w x) (hwV : ∀ᶠ s in 𝓝 x, w s ∈ V s) {i : Fin n} (hi : w x = u i x) : ∀ᶠ s in 𝓝 x, w s = u i s := by
  have h3 : ∀ᶠ s in 𝓝 x, ∀ j, j ≠ i → w s ≠ u j s := eventually_all.2 fun j => by
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h => absurd hj h
    · exact ((hw.sub ((hc j).continuousAt (hU.mem_nhds hx))).eventually_ne (sub_ne_zero.2 fun h => hj (hinj _ hx _ _ (by rw [← h, hi])))).mono
        fun _ h _ => sub_ne_zero.1 h
  filter_upwards [h3, hwV, hU.mem_nhds hx] with s a b c
  rw [hV s c] at b
  obtain ⟨j, hj⟩ := b
  by_cases hji : j = i
  · rw [← hji]; exact hj.symm
  · exact absurd hj.symm (a j hji)

/-- selections that agree at a point agree -/
theorem section_unique {D S : Set ℂ} {n : ℕ} {V : ℂ → Set ℂ} (hloc : Sheets D n V) (hS : IsOpen S) (hSc : IsPreconnected S) (hSD : S ⊆ D)
    {w w' : ℂ → ℂ} (hw : ContinuousOn w S) (hw' : ContinuousOn w' S) (h : ∀ s ∈ S, w s ∈ V s) (h' : ∀ s ∈ S, w' s ∈ V s) {x₀ : ℂ}
    (hx₀ : x₀ ∈ S) (h0 : w x₀ = w' x₀) : EqOn w w' S := by
  have hA : IsOpen {s | s ∈ S ∧ w s = w' s} := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, hxe⟩
    obtain ⟨U, u, hU, hxU, -, hc, hV, hinj⟩ := hloc x (hSD hx)
    have h1 := h x hx
    rw [hV x hxU] at h1
    obtain ⟨i, hi⟩ := h1
    have hSx := hS.mem_nhds hx
    filter_upwards [hSx, sheet_near hU hc hV hinj hxU (hw.continuousAt hSx) (by filter_upwards [hSx] with s hs using h s hs) hi.symm,
      sheet_near hU hc hV hinj hxU (hw'.continuousAt hSx) (by filter_upwards [hSx] with s hs using h' s hs) (hxe ▸ hi.symm)] with s a b c
    exact ⟨a, by rw [b, c]⟩
  have hB : IsOpen {s | s ∈ S ∧ w s ≠ w' s} := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, hxe⟩
    have hSx := hS.mem_nhds hx
    filter_upwards [hSx, ((hw.continuousAt hSx).sub (hw'.continuousAt hSx)).eventually_ne (sub_ne_zero.2 hxe)] with s a b
    exact ⟨a, sub_ne_zero.1 b⟩
  have h1 := hSc.subset_left_of_subset_union hA hB (Set.disjoint_left.2 fun s a b => b.2 a.2)
    (fun s hs => by by_cases e : w s = w' s; exacts [Or.inl ⟨hs, e⟩, Or.inr ⟨hs, e⟩]) ⟨x₀, hx₀, hx₀, h0⟩
  exact fun s hs => (h1 hs).2

end GeneralMultibrot.FiniteRootSheets
