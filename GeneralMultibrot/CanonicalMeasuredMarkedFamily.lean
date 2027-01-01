/-
Private general-degree Multibrot. Genuine marked canonical coordinates
can be chosen at the construction of the ACTUAL measured family,
retaining the intrinsic widths of any previous complete diagram.
This avoids comparing arbitrary chosen Riemann quadrilateral maps at
endpoint phases without an independently verified uniqueness theorem.
The construction proof is adapted directly from the already checked
CanonicalMeasuredFamily.exists_measured_canonical_family (private
Kurik source reduction, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
Apache-2.0 notices preserved in that original module).
-/
module
public import GeneralMultibrot.CanonicalMeasuredFamily
public import GeneralMultibrot.CanonicalTrimmedSideIncidence
public import GeneralMultibrot.CanonicalIntrinsicWidth

@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.FoliatedRectangleFlow

variable {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
set_option maxHeartbeats 1000000

/-- Construct the whole actual measured canonical family using the
particular true quadrilateral maps supplied for each class. -/
theorem actual_measured_family_with_chosen_rectangles (H:Sys Y N P h){m:ℕ}
    (a:Fin m→Arc P h)(hneq:∀i j,i≠j→¬(a i).Rel H.pos (a j))(R:∀i,Rec (a i)):
    ∃D:MeasuredCanonicalFamily H a,∀i,D.R i=R i:=by
  classical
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
  refine ⟨⟨R,X,q,fun _ => rfl,fun _ _ => rfl,rect,?_,?_⟩,fun _=>rfl⟩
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

/-- Replace the actual measured rectangles of any finite canonical
class family by fully marked ones without changing a single width.
Hence all exact incidence and deficit bounds are retained verbatim. -/
theorem actual_measured_family_fully_marked (H:Sys Y N P h){m:ℕ}
    (a:Fin m→Arc P h)(hneq:∀i j,i≠j→¬(a i).Rel H.pos (a j))(D:MeasuredCanonicalFamily H a):
    ∃D':MeasuredCanonicalFamily H a,∃M:∀i,MarkedFlower H (a i),
      (∀i,D'.R i=(M i).R)∧∀i,D'.X i=D.X i:=by
  classical
  let M:∀i,MarkedFlower H (a i):=fun i=>Classical.choice (exists_marked_flower H (a i))
  obtain ⟨D',hR⟩:=actual_measured_family_with_chosen_rectangles H a hneq (fun i=>(M i).R)
  exact ⟨D',M,hR,fun i=>by rw [D'.width_eq,D.width_eq,←(D'.R i).wid,←(D.R i).wid]⟩

end GeneralMultibrot.CanonicalIdeal
