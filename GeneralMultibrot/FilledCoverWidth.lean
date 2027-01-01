/-
Private general-degree Multibrot filled-cover width comparison.
Reference/adaptation: Kaarel Kurik, mandelbrot-mlc pinned revision
1927e00ddc59c199d6968d699b3ab8f20c5e8296, `MLC/WdD.lean` (filled-cover
width upper half, no_stuck/low_back/top), Apache-2.0. This file derives the
actual covering/compactness part from a marked-fiber injectivity datum,
exact marked lower collar, and a physical filled-domain map. It does not
postulate the final additive width inequality.
-/
module
public import GeneralMultibrot.ExteriorWinding
public import GeneralMultibrot.BoundedWidth
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open Set Filter Topology Function Complex Metric
open unitInterval
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.BoundedLocalBranches
open GeneralMultibrot.AnnularTurnLift GeneralMultibrot.AnnularMarking GeneralMultibrot.AnnularCollarCover

namespace GeneralMultibrot.FilledCoverWidth

section CoveringPairs
variable {E F X Y : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [TopologicalSpace X] [TopologicalSpace Y]
variable {p : E → X} {q : F → Y} {ρ : X → Y} {T : E → F}

/-- The lift separates every source fiber if it separates just one marked
    fiber and the physical base is path-connected. This follows from actual
    path lifting through both coverings, rather than a presumed globally
    injective immersion. -/
theorem fiberwise_injective_of_marked_fiber [PathConnectedSpace X]
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) (hT : Continuous T)
    (hcomm : ∀ a, q (T a) = ρ (p a)) (x₀ : X)
    (hinj : ∀ a b, p a = x₀ → p b = x₀ → T a = T b → a = b) :
    ∀ a b, p a = p b → T a = T b → a = b := by
  intro a b heq hT_eq
  let γ := PathConnectedSpace.somePath (p a) x₀
  obtain ⟨α, hα, hα0⟩ := hp.exists_path_lifts γ.toContinuousMap a γ.source
  obtain ⟨β, hβ, hβ0⟩ := hp.exists_path_lifts γ.toContinuousMap b (γ.source.trans heq)
  have hα' : ∀ t, p (α t) = γ t := fun t => congrFun hα t
  have hβ' : ∀ t, p (β t) = γ t := fun t => congrFun hβ t
  have hSame : (fun t => T (α t)) = fun t => T (β t) :=
    hq.eq_of_comp_eq (hT.comp α.continuous) (hT.comp β.continuous)
      (funext fun t => by
        change q (T (α t)) = q (T (β t))
        rw [hcomm, hcomm, hα' t, hβ' t]) 0 (by simpa [hα0, hβ0] using hT_eq)
  have ha1 : p (α 1) = x₀ := (hα' 1).trans γ.target
  have hb1 : p (β 1) = x₀ := (hβ' 1).trans γ.target
  have hlast : α 1 = β 1 := hinj _ _ ha1 hb1 (congrFun hSame 1)
  have hlifts := hp.eq_of_comp_eq α.continuous β.continuous (hα.trans hβ.symm) 1 hlast
  simpa [hα0, hβ0] using congrFun hlifts 0

/-- If both physical projection and lifted target converge at interior
    points, the source points cannot run away through different covering
    sheets. The conclusion is derived from actual local sections and the
    fiberwise injectivity just proved. -/
theorem cover_pair_convergence [LocallyPathConnectedSpace X] [T2Space Y]
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) (hρ : Continuous ρ) (hT : Continuous T)
    (hcomm : ∀ a, q (T a) = ρ (p a))
    (hinj : ∀ a b, p a = p b → T a = T b → a = b)
    {u : ℕ → E} {x : X} {b : F}
    (hU : Tendsto (fun n => p (u n)) atTop (𝓝 x))
    (hV : Tendsto (fun n => T (u n)) atTop (𝓝 b)) :
    ∃ a : E, p a = x ∧ T a = b ∧ Tendsto u atTop (𝓝 a) := by
  have hqb : q b = ρ x := tendsto_nhds_unique (hq.continuous.continuousAt.tendsto.comp hV)
    ((hρ.continuousAt.tendsto.comp hU).congr fun n => (hcomm (u n)).symm)
  obtain ⟨τ, hbτ, hτ⟩ := hq.isLocalHomeomorph b
  have hxt : ρ x ∈ τ.target := by rw [← hqb, hτ]; exact τ.map_source hbτ
  let C := pathComponentIn (ρ ⁻¹' τ.target) x
  have hCopen : IsOpen C := (τ.open_target.preimage hρ).pathComponentIn x
  have hxC : x ∈ C := mem_pathComponentIn_self hxt
  obtain ⟨n, hn, hnτ⟩ := ((hU.eventually (hCopen.mem_nhds hxC)).and
    (hV.eventually (τ.open_source.mem_nhds hbτ))).exists
  -- One source point sufficiently near the limit is joined to the base
  -- limit inside the actual neighborhood mapped into the target chart.
  obtain ⟨γ, hγ⟩ := (show JoinedIn (ρ ⁻¹' τ.target) x (p (u n)) from hn).symm
  obtain ⟨α, hα, hα0⟩ := hp.exists_path_lifts γ.toContinuousMap (u n) γ.source
  have hα' : ∀ t, p (α t) = γ t := fun t => congrFun hα t
  let V : ↑unitInterval → F := fun t => τ.symm (ρ (γ t))
  have hVc : Continuous V := continuousOn_univ.mp
    (τ.continuousOn_symm.comp (hρ.comp γ.continuous).continuousOn fun t _ => hγ t)
  have hVq : ∀ t, q (V t) = ρ (γ t) := fun t => by
    change q (τ.symm (ρ (γ t))) = ρ (γ t)
    rw [hτ]
    exact τ.right_inv (hγ t)
  have hstart : T (α 0) = V 0 := by
    dsimp [V]
    rw [hα0, γ.source, ← hcomm, hτ]
    exact (τ.left_inv hnτ).symm
  have hSame : (fun t => T (α t)) = V := hq.eq_of_comp_eq (hT.comp α.continuous)
    hVc (funext fun t => by
      change q (T (α t)) = q (V t)
      rw [hcomm, hα' t, hVq t]) 0 hstart
  let a := α 1
  have hpa : p a = x := (hα' 1).trans γ.target
  have hTa : T a = b := by
    have he := congrFun hSame 1
    change T a = τ.symm (ρ (γ 1)) at he
    rw [γ.target, ← hqb, hτ, τ.left_inv hbτ] at he
    exact he
  -- Once the actual source point over x is identified, a local inverse
  -- chart at that point gives the eventual sequence itself.
  obtain ⟨sig, hasig, hsig⟩ := hp.isLocalHomeomorph a
  have hxsig : x ∈ sig.target := by rw [← hpa, hsig]; exact sig.map_source hasig
  have hsiglim : Tendsto (fun n => sig.symm (p (u n))) atTop (𝓝 a) := by
    have H := (sig.continuousAt_symm hxsig).tendsto.comp hU
    have h0 : sig.symm x = a := by rw [← hpa, hsig, sig.left_inv hasig]
    rwa [h0] at H
  have hTsiglim : Tendsto (fun n => T (sig.symm (p (u n)))) atTop (𝓝 b) := by
    have H := hT.continuousAt.tendsto.comp hsiglim
    rwa [hTa] at H
  refine ⟨a, hpa, hTa, hsiglim.congr' ?_⟩
  filter_upwards [hU.eventually (sig.open_target.mem_nhds hxsig),
    hV.eventually (τ.open_source.mem_nhds hbτ), hTsiglim.eventually (τ.open_source.mem_nhds hbτ)]
    with n hnsig hnτ hsnτ
  have hpx : p (sig.symm (p (u n))) = p (u n) :=
    (congrFun hsig _).trans (sig.right_inv hnsig)
  have hqeq : q (T (sig.symm (p (u n)))) = q (T (u n)) := by
    rw [hcomm, hcomm, hpx]
  have hTe : T (sig.symm (p (u n))) = T (u n) := τ.injOn hsnτ hnτ (by rwa [← hτ])
  exact hinj _ _ hpx hTe

end CoveringPairs


section StripPairs
variable {h k : ℝ} {X Y : Set ℂ} {P Q T ρ : ℂ → ℂ}

/-- The covering-space fiber propagation theorem applied to the actual
    annular covers and the lift of the physical immersion. -/
theorem strip_fiber_injective_of_marked
    (A : AnnularStripCover h X P) (B : AnnularStripCover k Y Q)
    (hX : IsPathConnected X)
    (hρm : MapsTo ρ X Y) (hTc : ContinuousOn T (verticalStrip h))
    (hTm : MapsTo T (verticalStrip h) (verticalStrip k))
    (hEq : ∀ z ∈ verticalStrip h, Q (T z) = ρ (P z))
    {x₀ : ℂ} (hx₀ : x₀ ∈ X)
    (hinj : ∀ a ∈ verticalStrip h, ∀ b ∈ verticalStrip h,
      P a = x₀ → P b = x₀ → T a = T b → a = b) :
    ∀ a ∈ verticalStrip h, ∀ b ∈ verticalStrip h,
      P a = P b → T a = T b → a = b := by
  have : PathConnectedSpace X := isPathConnected_iff_pathConnectedSpace.mp hX
  let p' : verticalStrip h → X := A.maps.restrict
  let q' : verticalStrip k → Y := B.maps.restrict
  let T' : verticalStrip h → verticalStrip k := hTm.restrict
  let ρ' : X → Y := hρm.restrict
  have hTc' : Continuous T' := (continuousOn_iff_continuous_domRestrict.1 hTc).subtype_mk _
  have hcomm : ∀ a : verticalStrip h, q' (T' a) = ρ' (p' a) :=
    fun a => Subtype.ext (hEq a a.2)
  have hmarked (a b : verticalStrip h) (hPa : p' a = ⟨x₀, hx₀⟩)
      (hPb : p' b = ⟨x₀, hx₀⟩) (he : T' a = T' b) : a = b :=
    Subtype.ext (hinj a a.2 b b.2 (congrArg Subtype.val hPa) (congrArg Subtype.val hPb) (congrArg Subtype.val he))
  have H := fiberwise_injective_of_marked_fiber A.cover B.cover hTc' hcomm ⟨x₀, hx₀⟩ hmarked
  exact fun a ha b hb he ht => congrArg Subtype.val (H ⟨a, ha⟩ ⟨b, hb⟩ (Subtype.ext he) (Subtype.ext ht))

/-- Interior no-stuck lemma for the actual annular lifts modulo integer
    deck period. Escape to the source upper end is impossible if both the
    physical projection and the target lift converge to interior points. -/
theorem no_upper_stuck_interior
    (A : AnnularStripCover h X P) (B : AnnularStripCover k Y Q)
    (hXo : IsOpen X) (hρ : ContinuousOn ρ X) (hρm : MapsTo ρ X Y)
    (hTc : ContinuousOn T (verticalStrip h)) (hTm : MapsTo T (verticalStrip h) (verticalStrip k))
    (hEq : ∀ z ∈ verticalStrip h, Q (T z) = ρ (P z))
    (hTp : ∀ z ∈ verticalStrip h, T (z + Complex.I) = T z + Complex.I)
    (hinj : ∀ a ∈ verticalStrip h, ∀ b ∈ verticalStrip h,
      P a = P b → T a = T b → a = b)
    {u : ℕ → ℂ} (hu : ∀ n, u n ∈ verticalStrip h) (l : ℕ → ℤ)
    {ζ w : ℂ} (hζ : ζ ∈ X) (hw : w ∈ verticalStrip k)
    (hU : Tendsto (fun n => (u n).re) atTop (𝓝 h))
    (hP : Tendsto (fun n => P (u n)) atTop (𝓝 ζ))
    (hT : Tendsto (fun n => T (u n) + (l n : ℂ) * Complex.I) atTop (𝓝 w)) : False := by
  have : LocallyPathConnectedSpace X := hXo.locallyPathConnectedSpace
  let p' : verticalStrip h → X := A.maps.restrict
  let q' : verticalStrip k → Y := B.maps.restrict
  let T' : verticalStrip h → verticalStrip k := hTm.restrict
  let ρ' : X → Y := hρm.restrict
  have hTc' : Continuous T' := (continuousOn_iff_continuous_domRestrict.1 hTc).subtype_mk _
  have hρ' : Continuous ρ' := (continuousOn_iff_continuous_domRestrict.1 hρ).subtype_mk _
  have hcomm : ∀ a : verticalStrip h, q' (T' a) = ρ' (p' a) :=
    fun a => Subtype.ext (hEq a a.2)
  have hinj' (a b : verticalStrip h) (hP : p' a = p' b) (hT : T' a = T' b) : a = b :=
    Subtype.ext (hinj a a.2 b b.2 (congrArg Subtype.val hP) (congrArg Subtype.val hT))
  let u' : ℕ → verticalStrip h := fun n => ⟨u n + (l n : ℂ) * Complex.I, strip_add_int_deck (hu n) (l n)⟩
  have hP' : Tendsto (fun n => p' (u' n)) atTop (𝓝 (⟨ζ, hζ⟩ : X)) :=
    tendsto_subtype_rng.mpr (hP.congr fun n => (strip_period_int A.period (hu n) (l n)).symm)
  have hT' : Tendsto (fun n => T' (u' n)) atTop (𝓝 (⟨w, hw⟩ : verticalStrip k)) :=
    tendsto_subtype_rng.mpr (hT.congr fun n => (extend_log_deck_int hTp (hu n) (l n)).symm)
  obtain ⟨a, _, _, hconv⟩ := cover_pair_convergence A.cover B.cover hρ' hTc' hcomm hinj' hP' hT'
  have hRe : Tendsto (fun n => (u n).re) atTop (𝓝 (a : ℂ).re) := by
    have H := ((continuous_re.comp continuous_subtype_val).continuousAt.tendsto.comp hconv)
    exact H.congr fun n => by
      change (u n + (l n : ℂ) * Complex.I).re = (u n).re
      simp
  exact a.2.2.ne (tendsto_nhds_unique hRe hU)

/-- A low physical collar supplying actual lifts of small height, together
    with target low-collar uniqueness modulo integer deck and a verified
    marked-fiber injective lift, implies lower-back. In particular one does
    not need to assume that the global annular lift is injective on all pairs
    of source points, only on coincident physical fibers. -/
theorem lower_back_from_marked_collars
    (A : AnnularStripCover h X P) (_B : AnnularStripCover k Y Q)
    (_hρm : MapsTo ρ X Y) (hTm : MapsTo T (verticalStrip h) (verticalStrip k))
    (hEq : ∀ z ∈ verticalStrip h, Q (T z) = ρ (P z))
    (hTp : ∀ z ∈ verticalStrip h, T (z + Complex.I) = T z + Complex.I)
    (hinj : ∀ a ∈ verticalStrip h, ∀ b ∈ verticalStrip h,
      P a = P b → T a = T b → a = b)
    {K₁ : Set ℂ}
    (honto : ∀ ε > 0, ∃ O : Set ℂ, IsOpen O ∧ K₁ ⊆ O ∧
      ∀ x ∈ O ∩ X, ∃ z ∈ verticalStrip h, z.re < ε ∧ P z = x)
    (hTlow : ∀ η > 0, ∃ ε > 0, ∀ z ∈ verticalStrip h, z.re < ε → (T z).re < η)
    (hQlocal : ∃ η > 0, ∀ a ∈ verticalStrip k, ∀ b ∈ verticalStrip k,
      a.re < η → b.re < η → Q a = Q b → ∃ n : ℤ, b = a + (n : ℂ) * Complex.I) :
    ∀ ε > 0, ∃ O : Set ℂ, IsOpen O ∧ K₁ ⊆ O ∧ ∃ δ > 0,
      ∀ z ∈ verticalStrip h, P z ∈ O → (T z).re < δ → z.re < ε := by
  intro ε hε
  obtain ⟨η, hη, hlocal⟩ := hQlocal
  obtain ⟨ε', hε', hlow⟩ := hTlow η hη
  obtain ⟨O, hO, hK, hsurj⟩ := honto (min ε ε') (lt_min hε hε')
  refine ⟨O, hO, hK, η, hη, fun z hz hPO hTz => ?_⟩
  obtain ⟨v, hv, hvlow, hvP⟩ := hsurj (P z) ⟨hPO, A.maps hz⟩
  have hTv : (T v).re < η := hlow v hv (hvlow.trans_le (min_le_right _ _))
  have hQeq : Q (T v) = Q (T z) := by rw [hEq v hv, hEq z hz, hvP]
  obtain ⟨n, hn⟩ := hlocal (T v) (hTm hv) (T z) (hTm hz) hTv hTz hQeq
  have e : v + (n : ℂ) * Complex.I = z := hinj _ (strip_add_int_deck hv n) z hz
    ((strip_period_int A.period hv n).trans hvP) ((extend_log_deck_int hTp hv n).trans hn.symm)
  have hre : v.re = z.re := by simpa using congrArg Complex.re e
  exact hre ▸ (hvlow.trans_le (min_le_left _ _))

/-- A strip sequence that does not tend to its upper end admits an actual
    subsequential limit modulo peripheral integer deck at a nonupper height. -/
theorem strip_nonupper_subseq {v : ℕ → ℂ} (hv : ∀ n, v n ∈ verticalStrip k)
    (hn : ¬ Tendsto (fun n => (v n).re) atTop (𝓝 k)) :
    ∃ (f : ℕ → ℕ) (l : ℕ → ℤ) (w : ℂ), StrictMono f ∧ 0 ≤ w.re ∧ w.re < k ∧
      Tendsto (fun n => v (f n) + (l n : ℂ) * Complex.I) atTop (𝓝 w) := by
  obtain ⟨δ, hδ, hf⟩ : ∃ δ < k, ∃ᶠ n in atTop, (v n).re ≤ δ := by
    by_contra! hcon
    refine hn (tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun n => (hv n).2.trans ha⟩)
    exact hcon a ha
  obtain ⟨f, hfm, hf'⟩ := extraction_of_frequently_atTop hf
  have red (z : ℂ) : ∃ n : ℤ, (z + (n : ℂ) * Complex.I).im ∈ Icc (0 : ℝ) 1 := by
    refine ⟨-⌊z.im⌋, ?_, ?_⟩
    · simp [← sub_eq_add_neg]
    · simpa [← sub_eq_add_neg] using (Int.fract_lt_one z.im).le
  choose l hl using fun n => red (v (f n))
  obtain ⟨w, hw, g, hgm, hg⟩ := (isCompact_Icc.reProdIm isCompact_Icc :
    IsCompact (Icc (0 : ℝ) δ ×ℂ Icc (0 : ℝ) 1)).tendsto_subseq
      (x := fun n => v (f n) + (l n : ℂ) * Complex.I)
      (fun n => mem_reProdIm.mpr ⟨⟨by simpa using le_of_lt (hv (f n)).1, by simpa using hf' n⟩, hl n⟩)
  exact ⟨f ∘ g, l ∘ g, w, hfm.comp hgm, (mem_reProdIm.mp hw).1.1,
    (mem_reProdIm.mp hw).1.2.trans_lt hδ, hg⟩

end StripPairs


/-! Exact marked filled-domain interface. The removed source compact is K₁,
its matched target compact is K₂, and X is the actual punctured filled
region on which the source annular cover maps. `D` additionally contains the
filled compacta. `ρ` is continuous throughout D. -/

structure FilledLiftGeometry (h k : ℝ) (D X Y K₁ K₂ : Set ℂ) (P Q ρ T : ℂ → ℂ) : Prop where
  src : AnnularStripCover h X P
  tgt : AnnularStripCover k Y Q
  D_open : IsOpen D
  X_open : IsOpen X
  X_pc : IsPathConnected X
  XD : X ⊆ D
  ρcont : ContinuousOn ρ D
  ρmaps : MapsTo ρ X Y
  Tholo : DifferentiableOn ℂ T (verticalStrip h)
  Tmaps : MapsTo T (verticalStrip h) (verticalStrip k)
  eq : ∀ z ∈ verticalStrip h, Q (T z) = ρ (P z)
  period : ∀ z ∈ verticalStrip h, T (z + Complex.I) = T z + Complex.I
  marked_inj : ∃ x₀ ∈ X, ∀ a ∈ verticalStrip h, ∀ b ∈ verticalStrip h,
    P a = x₀ → P b = x₀ → T a = T b → a = b
  exact_X : ∀ z ∈ D, ρ z ∈ Y → z ∈ X
  exact_K : ∀ z ∈ D, ρ z ∈ K₂ → z ∈ K₁
  K₂_closed : IsClosed K₂
  low_onto : ∀ ε > 0, ∃ O : Set ℂ, IsOpen O ∧ K₁ ⊆ O ∧
    ∀ x ∈ O ∩ X, ∃ z ∈ verticalStrip h, z.re < ε ∧ P z = x
  Tlow : ∀ η > 0, ∃ ε > 0, ∀ z ∈ verticalStrip h, z.re < ε → (T z).re < η
  Qlocal : ∃ η > 0, ∀ a ∈ verticalStrip k, ∀ b ∈ verticalStrip k,
    a.re < η → b.re < η → Q a = Q b → ∃ n : ℤ, b = a + (n : ℂ) * Complex.I
  target_low : ∀ O : Set ℂ, IsOpen O → K₂ ⊆ O → ∃ δ > 0,
    ∀ z ∈ verticalStrip k, z.re < δ → Q z ∈ O

variable {h k : ℝ} {D X Y K₁ K₂ : Set ℂ} {P Q ρ T : ℂ → ℂ}

lemma FilledLiftGeometry.fiber_inj (G : FilledLiftGeometry h k D X Y K₁ K₂ P Q ρ T) :
    ∀ a ∈ verticalStrip h, ∀ b ∈ verticalStrip h,
      P a = P b → T a = T b → a = b := by
  obtain ⟨x₀, hx₀, hmark⟩ := G.marked_inj
  exact strip_fiber_injective_of_marked G.src G.tgt G.X_pc G.ρmaps G.Tholo.continuousOn
    G.Tmaps G.eq hx₀ hmark

lemma FilledLiftGeometry.low_back (G : FilledLiftGeometry h k D X Y K₁ K₂ P Q ρ T) :
    ∀ ε > 0, ∃ O : Set ℂ, IsOpen O ∧ K₁ ⊆ O ∧ ∃ δ > 0,
      ∀ z ∈ verticalStrip h, P z ∈ O → (T z).re < δ → z.re < ε :=
  lower_back_from_marked_collars G.src G.tgt G.ρmaps G.Tmaps G.eq G.period G.fiber_inj
    G.low_onto G.Tlow G.Qlocal

/-- Upper-limit theorem for actual filled-cover lifts, with exact marked
    preimage data. Interior target limits are excluded by actual covering
    pair convergence, and zero-height target limits by the marked lower
    collar argument. This supplies the nontrivial geometric-to-analytic
    dichotomy used in the additive width comparison. -/
theorem filled_upper_limit (G : FilledLiftGeometry h k D X Y K₁ K₂ P Q ρ T)
    {u : ℕ → ℂ} (hu : ∀ n, u n ∈ verticalStrip h)
    (hU : Tendsto (fun n => (u n).re) atTop (𝓝 h))
    {ζ : ℂ} (hζ : ζ ∈ D) (hP : Tendsto (fun n => P (u n)) atTop (𝓝 ζ)) :
    Tendsto (fun n => (T (u n)).re) atTop (𝓝 k) := by
  by_contra hn
  obtain ⟨f, l, w, hfm, hw0, hwk, hT⟩ := strip_nonupper_subseq (fun n => G.Tmaps (hu n)) hn
  let v := u ∘ f
  have hv : ∀ n, v n ∈ verticalStrip h := fun n => hu _
  have hVr : Tendsto (fun n => (v n).re) atTop (𝓝 h) := hU.comp hfm.tendsto_atTop
  have hPV : Tendsto (fun n => P (v n)) atTop (𝓝 ζ) := hP.comp hfm.tendsto_atTop
  have hTV : Tendsto (fun n => T (v n) + (l n : ℂ) * Complex.I) atTop (𝓝 w) := hT
  have hρlim : Tendsto (fun n => ρ (P (v n))) atTop (𝓝 (ρ ζ)) :=
    ((G.ρcont.continuousWithinAt hζ).tendsto).comp (tendsto_nhdsWithin_iff.mpr
      ⟨hPV, Eventually.of_forall fun n => G.XD (G.src.maps (hv n))⟩)
  have hTre : Tendsto (fun n => (T (v n)).re) atTop (𝓝 w.re) :=
    (continuous_re.continuousAt.tendsto.comp hTV).congr fun n => by simp
  rcases hw0.eq_or_lt with hwz | hwpos
  · have hTK : Tendsto (fun n => (T (v n)).re) atTop (𝓝 0) := by rwa [← hwz] at hTre
    have hρK : ρ ζ ∈ K₂ := by
      by_contra hnK
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp G.K₂_closed.isOpen_compl _ hnK
      have hO : K₂ ⊆ (closedBall (ρ ζ) (r / 2))ᶜ := fun x hx hx' =>
        (hball (closedBall_subset_ball (half_lt_self hr) hx')) hx
      obtain ⟨δ, hδ, hlow⟩ := G.target_low _ isClosed_closedBall.isOpen_compl hO
      obtain ⟨n, hnT, hnρ⟩ := ((hTK.eventually (gt_mem_nhds hδ)).and
        (hρlim.eventually (closedBall_mem_nhds _ (half_pos hr)))).exists
      exact (hlow _ (G.Tmaps (hv n)) hnT) (by rwa [G.eq _ (hv n)])
    have hK₁ : ζ ∈ K₁ := G.exact_K ζ hζ hρK
    obtain ⟨O, hO, hKO, δ, hδ, hb⟩ := G.low_back (h / 2) (half_pos G.src.pos)
    obtain ⟨n, hnO, hnT, hnU⟩ := ((hPV.eventually (hO.mem_nhds (hKO hK₁))).and
      ((hTK.eventually (gt_mem_nhds hδ)).and (hVr.eventually (lt_mem_nhds (half_lt_self G.src.pos))))).exists
    exact (not_lt_of_ge hnU.le) (hb _ (hv n) hnO hnT)
  · have hw : w ∈ verticalStrip k := ⟨hwpos, hwk⟩
    have hq' : Tendsto (fun n => ρ (P (v n))) atTop (𝓝 (Q w)) :=
      ((G.tgt.holo.continuousOn.continuousAt ((strip_open k).mem_nhds hw)).tendsto.comp hTV).congr fun n => by
        change Q (T (v n) + (l n : ℂ) * Complex.I) = ρ (P (v n))
        rw [strip_period_int G.tgt.period (G.Tmaps (hv n)), G.eq _ (hv n)]
    have heq : Q w = ρ ζ := tendsto_nhds_unique hq' hρlim
    have hζX : ζ ∈ X := G.exact_X ζ hζ (heq ▸ G.tgt.maps hw)
    exact no_upper_stuck_interior G.src G.tgt G.X_open (G.ρcont.mono G.XD) G.ρmaps
      G.Tholo.continuousOn G.Tmaps G.eq G.period G.fiber_inj hv l hζX hw hVr hPV hTV


/-- Physical annular parametrization R of D minus the marked inner compact.
    Every bounded-below-upper-height portion is relatively compact in D.
    Near the lower end this is derived from a genuine compact inner end in D;
    elsewhere it follows by reducing the deck coordinate to one period. -/
theorem compact_image_below_upper {a b : ℝ} {D K : Set ℂ} {R : ℂ → ℂ}
    (ha : 0 < a) (hb : b < a) (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    (hR : ContinuousOn R (verticalStrip a)) (hm : MapsTo R (verticalStrip a) D)
    (hp : ∀ s ∈ verticalStrip a, R (s + Complex.I) = R s)
    (hl : ∀ O : Set ℂ, IsOpen O → K ⊆ O → ∃ δ > 0,
      ∀ s ∈ verticalStrip a, s.re < δ → R s ∈ O) :
    ∃ C : Set ℂ, IsCompact C ∧ C ⊆ D ∧
      ∀ s ∈ verticalStrip a, s.re ≤ b → R s ∈ C := by
  obtain ⟨r, hr, hC₀⟩ := hK.exists_cthickening_subset_open hD hKD
  obtain ⟨δ, hδ, hlow⟩ := hl (thickening r K) isOpen_thickening (self_subset_thickening hr K)
  let c := min (δ / 2) (a / 2)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  let M : Set ℂ := Icc c b ×ℂ Icc (0 : ℝ) 1
  have hM : IsCompact M := isCompact_Icc.reProdIm isCompact_Icc
  have hMsub : M ⊆ verticalStrip a := fun w hw =>
    ⟨hc.trans_le (mem_reProdIm.mp hw).1.1, (mem_reProdIm.mp hw).1.2.trans_lt hb⟩
  let C := cthickening r K ∪ R '' M
  have hC : IsCompact C := hK.cthickening.union (hM.image_of_continuousOn (hR.mono hMsub))
  have hCD : C ⊆ D := union_subset hC₀ (fun w ⟨z, hz, he⟩ => he ▸ hm (hMsub hz))
  refine ⟨C, hC, hCD, fun z hz hzb => ?_⟩
  by_cases hzl : z.re < δ
  · exact Or.inl (thickening_subset_cthickening _ _ (hlow z hz hzl))
  · have hzc : c ≤ z.re := by
      dsimp [c]
      exact (min_le_left _ _).trans (by linarith)
    let n : ℤ := -⌊z.im⌋
    have hn : (z + (n : ℂ) * Complex.I).im ∈ Icc (0 : ℝ) 1 := by
      constructor
      · simp [n, ← sub_eq_add_neg]
      · simpa [n, ← sub_eq_add_neg] using (Int.fract_lt_one z.im).le
    have hN : z + (n : ℂ) * Complex.I ∈ M := mem_reProdIm.mpr
      ⟨⟨by simpa using hzc, by simpa using hzb⟩, hn⟩
    exact Or.inr ⟨_, hN, strip_period_int hp hz n⟩

/-- Physical second ring used to separate an actual interior limit from
    escape to the exterior boundary of D. The low-end compactification is
    stated directly, without assuming any desired additive width estimate. -/
structure FilledOuterRing (h a : ℝ) (D K : Set ℂ) (P R S : ℂ → ℂ) : Prop where
  pos : 0 < a
  compact : IsCompact K
  KD : K ⊆ D
  Rcont : ContinuousOn R (verticalStrip a)
  Rmaps : MapsTo R (verticalStrip a) D
  Rperiod : ∀ s ∈ verticalStrip a, R (s + Complex.I) = R s
  Rlow : ∀ O : Set ℂ, IsOpen O → K ⊆ O → ∃ δ > 0,
    ∀ s ∈ verticalStrip a, s.re < δ → R s ∈ O
  Sholo : DifferentiableOn ℂ S (verticalStrip h)
  Smaps : MapsTo S (verticalStrip h) (verticalStrip a)
  eq : ∀ s ∈ verticalStrip h, R (S s) = P s
  Speriod : ∀ s ∈ verticalStrip h, S (s + Complex.I) = S s + Complex.I
  Slow : ∀ η > 0, ∃ δ > 0, ∀ s ∈ verticalStrip h, s.re < δ → (S s).re < η

/-- Uniform upper-end inequality for the two actual lifts. It is proved by
    contradiction and compactness of the physical second annulus below its
    upper end, followed by the actual filled-cover upper-limit theorem. -/
theorem filled_upper_sum_uniform {a : ℝ} {K : Set ℂ} {R S : ℂ → ℂ}
    (G : FilledLiftGeometry h k D X Y K₁ K₂ P Q ρ T)
    (B : FilledOuterRing h a D K P R S) :
    ∀ ε > 0, ∃ δ > 0, ∀ z ∈ verticalStrip h, h - δ < z.re →
      1 - ε ≤ (T z).re / k + (S z).re / a := by
  by_contra! hnot
  obtain ⟨ε, hε, hb⟩ := hnot
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  choose u hu huH huSum using fun n : ℕ => hb (δ n) (by dsimp [δ]; positivity)
  have hTbound : ∀ n, (T (u n)).re ≤ k * (1 - ε) := fun n => by
    have hsp : 0 < (S (u n)).re / a := div_pos (B.Smaps (hu n)).1 B.pos
    have he : (T (u n)).re / k < 1 - ε := by linarith [huSum n]
    rw [mul_comm]
    exact ((div_lt_iff₀ G.tgt.pos).mp he).le
  have hSbound : ∀ n, (S (u n)).re ≤ a * (1 - ε) := fun n => by
    have htp : 0 < (T (u n)).re / k := div_pos (G.Tmaps (hu n)).1 G.tgt.pos
    have he : (S (u n)).re / a < 1 - ε := by linarith [huSum n]
    rw [mul_comm]
    exact ((div_lt_iff₀ B.pos).mp he).le
  have hb₀ : a * (1 - ε) < a := by nlinarith [mul_pos B.pos hε]
  obtain ⟨C, hC, hCD, hComp⟩ := compact_image_below_upper B.pos hb₀ G.D_open B.compact B.KD
    B.Rcont B.Rmaps B.Rperiod B.Rlow
  have hpComp : ∀ n, P (u n) ∈ C := fun n => by
    rw [← B.eq _ (hu n)]
    exact hComp _ (B.Smaps (hu n)) (hSbound n)
  obtain ⟨ζ, hζ, f, hfm, hf⟩ := hC.tendsto_subseq hpComp
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hUlim : Tendsto (fun n => (u n).re) atTop (𝓝 h) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub hδ0)
      tendsto_const_nhds (fun n => (huH n).le) (fun n => (hu n).2.le)
  have hTlim := filled_upper_limit G (u := u ∘ f) (fun n => hu (f n))
    (hUlim.comp hfm.tendsto_atTop) (hCD hζ) hf
  have hbK : k * (1 - ε) < k := by nlinarith [mul_pos G.tgt.pos hε]
  obtain ⟨n, hn⟩ := (hTlim.eventually (lt_mem_nhds hbK)).exists
  exact not_lt_of_ge (hTbound (f n)) hn


/-- The real mean of a positive-strip degree-one lift is exactly the source
    height, provided it sends the lower end uniformly to the lower end.
    This follows from the Cauchy integral identity proved in BoundedCoverWidth
    and needs no boundary extension. -/
theorem mean_real_eq_height {h k : ℝ} {G : ℂ → ℂ} (hh : 0 < h)
    (hG : DifferentiableOn ℂ G (verticalStrip h))
    (hm : MapsTo G (verticalStrip h) (verticalStrip k))
    (hp : ∀ z ∈ verticalStrip h, G (z + Complex.I) = G z + Complex.I)
    (hl : ∀ η > 0, ∃ δ > 0, ∀ z ∈ verticalStrip h, z.re < δ → (G z).re < η)
    {x : ℝ} (hx : x ∈ Ioo 0 h) : meanReal G x = x := by
  have hp' : ∀ z ∈ verticalStrip h,
      G (z + Complex.I) = G z + (((1 : ℝ) : ℂ)) * Complex.I := by simpa using hp
  have H : ∀ ε > 0, -ε ≤ meanReal G x - x ∧ meanReal G x - x ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, hlow⟩ := hl ε hε
    let y := min δ (min h ε) / 2
    have hy0 : 0 < y := div_pos (lt_min hδ (lt_min hh hε)) (by positivity)
    have hyδ : y < δ := by dsimp [y]; linarith [min_le_left δ (min h ε)]
    have hyh : y < h := by dsimp [y]; linarith [(min_le_right δ (min h ε)).trans (min_le_left h ε)]
    have hyε : y ≤ ε := by dsimp [y]; linarith [(min_le_right δ (min h ε)).trans (min_le_right h ε)]
    have hy : y ∈ Ioo 0 h := ⟨hy0, hyh⟩
    have hM0 := (mean_real_bounds hG hm hy).1
    have hMe : meanReal G y ≤ ε := by
      have H := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) (μ := MeasureTheory.volume)
        zero_le_one (mean_real_integrable hG hy) (intervalIntegrable_const (c := ε))
        fun t _ => (hlow ((y : ℂ) + t * Complex.I) (by simpa [verticalStrip] using hy) (by simpa using hyδ)).le
      simpa [meanReal] using H
    have hs := mean_real_shift hG hp' hy hx
    norm_num at hs
    constructor <;> linarith
  apply le_antisymm
  · exact le_of_forall_pos_le_add fun ε hε => by linarith [(H ε hε).2]
  · exact le_of_forall_pos_le_add fun ε hε => by linarith [(H ε hε).1]

/-- Additive filled-cover width comparison. Both inequalities are proved
    from the checked actual covering and physical compactness interfaces;
    the upper inequality is obtained by the affine means, not by assuming
    an extremal-length estimate or by bounding an ad hoc scalar model.

    With h the actual filled annular-cover height, k the original-domain
    annular-cover height, and a the surrounding physical ring height, this
    is exactly 1/k ≤ 1/h ≤ 1/k+1/a. -/
theorem filled_cover_width_comparison {a : ℝ} {K : Set ℂ} {R S : ℂ → ℂ}
    (G : FilledLiftGeometry h k D X Y K₁ K₂ P Q ρ T)
    (B : FilledOuterRing h a D K P R S) :
    1 / k ≤ 1 / h ∧ 1 / h ≤ 1 / k + 1 / a := by
  have h0 : 0 < h := G.src.pos
  have hk : 0 < k := G.tgt.pos
  have ha : 0 < a := B.pos
  have hhk : h ≤ k := by
    simpa using strip_degree_bound h0 (show (0 : ℝ) < 1 by norm_num)
      G.Tholo G.Tmaps (by simpa using G.period)
  refine ⟨one_div_le_one_div_of_le h0 hhk, ?_⟩
  have hOne : 1 ≤ h / k + h / a := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨δ, hδ, hUpper⟩ := filled_upper_sum_uniform G B ε hε
    let x := h - min (δ / 2) (h / 2)
    have hx0 : 0 < x := by dsimp [x]; linarith [min_le_right (δ / 2) (h / 2)]
    have hxh : x < h := by dsimp [x]; linarith [lt_min (half_pos hδ) (half_pos h0)]
    have hδx : h - δ < x := by dsimp [x]; linarith [min_le_left (δ / 2) (h / 2)]
    have hx : x ∈ Ioo 0 h := ⟨hx0, hxh⟩
    have hTmean := mean_real_eq_height h0 G.Tholo G.Tmaps G.period G.Tlow hx
    have hSmean := mean_real_eq_height h0 B.Sholo B.Smaps B.Speriod B.Slow hx
    have hiT := (mean_real_integrable G.Tholo hx).div_const k
    have hiS := (mean_real_integrable B.Sholo hx).div_const a
    have hi := hiT.add hiS
    have hI : 1 - ε ≤ ∫ t in (0 : ℝ)..1,
        (T ((x : ℂ) + t * Complex.I)).re / k + (S ((x : ℂ) + t * Complex.I)).re / a := by
      have H := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) (μ := MeasureTheory.volume)
        zero_le_one (intervalIntegrable_const (c := 1 - ε)) hi
        fun t _ => hUpper ((x : ℂ) + t * Complex.I) (by simpa [verticalStrip] using hx) (by simpa using hδx)
      simpa using H
    rw [intervalIntegral.integral_add hiT hiS, intervalIntegral.integral_div,
      intervalIntegral.integral_div] at hI
    change 1 - ε ≤ meanReal T x / k + meanReal S x / a at hI
    rw [hTmean, hSmean] at hI
    have hTK : x / k ≤ h / k := div_le_div_of_nonneg_right hxh.le hk.le
    have hSA : x / a ≤ h / a := div_le_div_of_nonneg_right hxh.le ha.le
    linarith
  calc
    1 / h ≤ (h / k + h / a) / h := div_le_div_of_nonneg_right hOne h0.le
    _ = 1 / k + 1 / a := by field_simp

/-- Replace the surrounding-ring height a by the old filled collar height g,
    using g ≤ a from the actual degree-one turn comparison. The upper addend
    is exactly the old collar width 1/g. -/
theorem filled_cover_width_with_old_collar {a g : ℝ} {K : Set ℂ} {R S : ℂ → ℂ}
    (G : FilledLiftGeometry h k D X Y K₁ K₂ P Q ρ T)
    (B : FilledOuterRing h a D K P R S) (hg : 0 < g) (hga : g ≤ a) :
    1 / k ≤ 1 / h ∧ 1 / h ≤ 1 / k + 1 / g := by
  obtain ⟨hl, hu⟩ := filled_cover_width_comparison G B
  exact ⟨hl, hu.trans (add_le_add_right (one_div_le_one_div_of_le hg hga) (1 / k))⟩

end GeneralMultibrot.FilledCoverWidth
