/-
Private general-degree Multibrot.
Canonical measured lamination construction from a genuine universal
annular end system and a finite inequivalent ideal-arc family. Each
marked strip quadrilateral is given by the checked elliptic-integral
theorem; each width-1 margin is removed. The remaining images are
actual embedded disjoint holomorphic rectangles, their leaves approach
the prescribed two physical ends, and their measured vertical flow
is actual. The finite family selection and global core-area upper
bound are separate inputs to the full canonical diagram theorem.
-/
module
public import GeneralMultibrot.CanonicalIdealRectangle
public import GeneralMultibrot.CanonicalAF

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.FoliatedRectangleFlow

variable {ι : Type*} {Y : Set ℂ} {N : ι → Filter ℂ} {P : ι → ℂ → ℂ} {h : ι → ℝ}

/-- The actual finite holomorphic canonical family with width-1
margins removed and with the correct physical end filters. -/
structure MeasuredCanonicalFamily (H : Sys Y N P h) {m : ℕ} (a : Fin m → Arc P h) where
  R : ∀ i, Rec (a i)
  X : Fin m → ℝ
  q : Fin m → ℂ → ℂ
  width_eq : ∀ i, X i = max 0 ((R i).W - 2)
  chart_eq : ∀ i z, q i z = P (a i).e ((R i).Φ (z+1))
  rect : Rects Y X q
  start : ∀ i x, x ∈ Ioo 0 (X i) → ∀ O ∈ N (a i).e,
    ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ), q i (x+y*I) ∈ O
  finish : ∀ i x, x ∈ Ioo 0 (X i) → ∀ O ∈ N (a i).f,
    ∀ᶠ y : ℝ in 𝓝[<] (1:ℝ), q i (x+y*I) ∈ O

/-- Width-one trimming embeds the canonical rectangles disjointly.
No homotopy-class nonoverlap, injectivity, or actual boundary
approach of the output is assumed: all follow from the exact ideal
interval and quadrilateral geometry. -/
theorem exists_measured_canonical_family (H : Sys Y N P h) {m : ℕ}
    (a : Fin m → Arc P h) (hneq : ∀ i j, i ≠ j → ¬ (a i).Rel H.pos (a j)) :
    Nonempty (MeasuredCanonicalFamily H a) := by
  classical
  let R : ∀ i, Rec (a i) := fun i =>
    Classical.choice (exists_rec H GeneralMultibrot.CanonicalQuadIntegral.quadMap (a i))
  let X : Fin m → ℝ := fun i => max 0 ((R i).W - 2)
  let q : Fin m → ℂ → ℂ := fun i z => P (a i).e ((R i).Φ (z+1))
  have hbox (i : Fin m) (z : ℂ) (hz : z ∈ Bx (X i)) :
      (z+1 : ℂ) ∈ Bx (R i).W ∧ (z+1).re ∈ Ioo 1 ((R i).W-1) := by
    have hp : 0 < (R i).W - 2 := by
      by_contra hp
      have h0 : X i = 0 := max_eq_left (not_lt.mp hp)
      exact (not_lt.mpr hz.1.1.le) (h0 ▸ hz.1.2)
    have he : X i = (R i).W-2 := max_eq_right hp.le
    have hz₀ := hz.1.1
    have hz₁ := hz.1.2
    rw [he] at hz₁
    refine ⟨⟨⟨?_,?_⟩,?_⟩,⟨?_,?_⟩⟩
    · simp; linarith
    · simp; linarith
    · simpa using hz.2
    · simp; linarith
    · simp; linarith
  have rect : Rects Y X q := by
    refine ⟨fun i => le_max_left _ _,?_,?_,?_,?_⟩
    · intro i
      exact (H.af (a i).e).diff.comp ((R i).q.d.comp (by fun_prop)
        (fun z hz => (hbox i z hz).1)) (fun z hz => (R i).q.m (hbox i z hz).1)
    · intro i z hz z' hz' e
      have he := meet_self H (R i) (hbox i z hz).1 (hbox i z' hz').1
        (hbox i z hz).2 (hbox i z' hz').2 e
      exact add_right_cancel he
    · intro i z hz
      exact (H.af (a i).e).maps ((R i).q.m (hbox i z hz).1)
    · intro i j hij
      refine disjoint_left.mpr ?_
      rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
      exact hneq i j hij (meet_rel H (R i) (R j) (hbox i z hz).1 (hbox j w hw).1
        (hbox i z hz).2 (hbox j w hw).2 he.symm)
  have hwin (i : Fin m) (x : ℝ) (hx : x ∈ Ioo 0 (X i)) :
      x+1 ∈ Ioo 0 (R i).W := by
    have hp : 0 < (R i).W-2 := by
      by_contra hn
      have h0 : X i = 0 := max_eq_left (not_lt.mp hn)
      exact (not_lt.mpr hx.1.le) (h0 ▸ hx.2)
    have he : X i = (R i).W-2 := max_eq_right hp.le
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have eqLeaf (i : Fin m) (x y : ℝ) :
      q i (x+y*I) = P (a i).e ((R i).Φ ((x+1:ℝ)+y*I)) := by
    change P (a i).e ((R i).Φ ((x:ℂ)+y*I+1)) = _
    congr 2
    push_cast
    ring
  refine ⟨⟨R,X,q,fun _ => rfl,fun _ _ => rfl,rect,?_,?_⟩⟩
  · intro i x hx O hO
    obtain ⟨ε,hε,hlow⟩ := (H.af (a i).e).low O hO
    obtain ⟨v,hv⟩ := (R i).q.start (x+1) (hwin i x hx)
    have hv' : Tendsto (fun y : ℝ => ((R i).Φ ((x+1:ℝ)+y*I)).im) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have := (continuous_im.tendsto (v:ℂ)).comp hv
      simpa [Function.comp_def] using this
    filter_upwards [(pt_ev (hwin i x hx)).1,hv'.eventually_lt_const hε] with y hy hlow'
    rw [eqLeaf]
    exact hlow _ ((R i).q.m hy) hlow'
  · intro i x hx O hO
    obtain ⟨ε,hε,hlow⟩ := (H.af (a i).f).low O hO
    obtain ⟨v,hv,hlim⟩ := (R i).q.fin (x+1) (hwin i x hx)
    have hvJ : v ∈ (a i).J := by rw [(R i).J_eq]; exact hv
    obtain ⟨α,β,γ,δ,C⟩ := H.cf (a i).L (a i).N
    obtain ⟨u,hu⟩ := C.lim_up (a i).L.m hvJ
    have hS : Tendsto (fun y : ℝ => (R i).Φ ((x+1:ℝ)+y*I)) (𝓝[<] (1:ℝ))
        (𝓝[S (h (a i).e)] ((v:ℂ)+h (a i).e*I)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim,((pt_ev (hwin i x hx)).2).mono fun y hy => (R i).q.m hy⟩
    have ht : Tendsto (fun y : ℝ => ((a i).T ((R i).Φ ((x+1:ℝ)+y*I))).im)
        (𝓝[<] (1:ℝ)) (𝓝 0) := by
      have := (continuous_im.tendsto (u:ℂ)).comp (hu.comp hS)
      simpa [Function.comp_def] using this
    filter_upwards [(pt_ev (hwin i x hx)).2,ht.eventually_lt_const hε] with y hy hlow'
    rw [eqLeaf,← (a i).L.c _ ((R i).q.m hy)]
    exact hlow _ ((a i).L.m ((R i).q.m hy)) hlow'

/-- Actual measured canonical lamination's positive-width leaves give
a non-atomic transverse measure and the exact area-energy flow on
their actual positions, for any map with the stated distortion. -/
theorem MeasuredCanonicalFamily.flow {H : Sys Y N P h} {m : ℕ}
    {a : Fin m → Arc P h} (D : MeasuredCanonicalFamily H a)
    {V : Set ℂ} {g : ℂ → ℂ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hdil : ∀ z ∈ V, ‖fderiv ℝ g z‖ ^ 2 ≤ κ * (fderiv ℝ g z).det)
    {T : Set ((Fin m × ℝ) × ℝ)} (hT : MeasurableSet T)
    (hTB : ∀ z ∈ T, z.1 ∈ Lv D.X ∧ z.2 ∈ Ioo 0 1)
    (hTV : ∀ z ∈ T, lp D.q z ∈ V) :
    ∃ Fl : Flow (lm D.X) (AN g V) (ENNReal.ofReal κ),
      (∀ z ∈ T, Fl.pos z = lp D.q z) ∧
      (∀ z ∈ T, Fl.speed z = ENNReal.ofReal ‖fderiv ℝ g (lp D.q z)
        (deriv (D.q z.1.1) (z.1.2+z.2*I)*I)‖) ∧ ∀ z ∉ T, Fl.speed z = 0 :=
  exists_flow D.rect hκ hdil hT (fun z hz => ⟨by simpa [Lv] using (hTB z hz).1,
    by simpa using (hTB z hz).2⟩) hTV

end GeneralMultibrot.CanonicalIdeal
