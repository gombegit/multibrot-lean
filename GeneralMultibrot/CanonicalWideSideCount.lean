/-
Private general-degree Multibrot. Actual side-rectangle width estimate and
finite count in a genuine canonical flower. The side rectangles are actual
holomorphic embeddings in the universal strip, with both physical marked
lift limits. No side-width bound, finite-class cutoff, or overlap is stored.
-/
module
public import GeneralMultibrot.CanonicalPeriodicSideCount

@[expose] public section
open Set Filter Topology Complex Metric Function
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.FoliatedRectangleFlow (Bx)

variable {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ} {P : ι→ℂ→ℂ}
  {h : ι→ℝ} {H : Sys Y N P h} {a : Arc P h}

/-- An actual side rectangle in the source universal strip. On the other
end its lift is transported by the genuine transition a.T, not a newly
chosen abstract endpoint class. -/
structure ActualSideRectangle (a : Arc P h) (l u l' u' W : ℝ) (F : ℂ→ℂ) : Prop where
  pos : 0<W
  left_ne : l<u
  right_ne : l'<u'
  diff : DifferentiableOn ℂ F (Bx W)
  inj : InjOn F (Bx W)
  maps : MapsTo F (Bx W) (S (h a.e))
  bot : ∀ s∈Ioo 0 W,∃ x∈Ioo l u,Tendsto (fun y : ℝ=>F (s+y*I)) (𝓝[>] 0) (𝓝 (x:ℂ))
  top : ∀ s∈Ioo 0 W,∃ x∈Ioo l' u',Tendsto (fun y : ℝ=>a.T (F (s+y*I))) (𝓝[<] 1) (𝓝 (x:ℂ))

/-- True side rectangle width controlled by overlap of its actual mapped
endpoint intervals in the parent flower's canonical coordinates. -/
theorem actual_side_overlap (M : MarkedFlower H a) {l u l' u' W : ℝ} {F : ℂ→ℂ}
    (D : ActualSideRectangle a l u l' u' W F) :
    W≤max 0 (min (M.lower u) (M.upper l')-max (M.lower l) (M.upper u'))+2 := by
  let G : ℂ→ℂ := M.R.Ψ ∘ F
  have gd : DifferentiableOn ℂ G (Bx W) := M.R.q.d'.comp D.diff D.maps
  have gm : MapsTo G (Bx W) (Bx M.R.W) := M.R.q.m'.comp D.maps
  have gi : InjOn G (Bx W) := by
    intro z hz w hw he
    apply D.inj hz hw
    change M.R.Ψ (F z)=M.R.Ψ (F w) at he
    rw [← M.R.q.r _ (D.maps hz),← M.R.q.r _ (D.maps hw),he]
  apply side_width_overlap D.pos gd gm gi
  · intro s hs
    obtain ⟨x,hx,Hx⟩ := D.bot s hs
    have Hx' : Tendsto (fun y : ℝ=>F (s+y*I)) (𝓝[>] 0) (𝓝[S (h a.e)] (x:ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨Hx,(show ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ), y∈Ioo 0 1 from Ioo_mem_nhdsGT one_pos).mono
        fun y hy=>D.maps (bx_pt hs hy)⟩
    exact ⟨M.lower x,⟨M.lowerMono hx.1,M.lowerMono hx.2⟩,(M.lowerLim x).comp Hx'⟩
  · intro s hs
    obtain ⟨x,hx,Hx⟩ := D.top s hs
    have He : ∀ᶠ y : ℝ in 𝓝[<] (1:ℝ),y∈Ioo 0 1 := Ioo_mem_nhdsLT one_pos
    have Hx' : Tendsto (fun y : ℝ=>a.T (F (s+y*I))) (𝓝[<] 1) (𝓝[S (h a.f)] (x:ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨Hx,He.mono fun y hy=>a.L.m (D.maps (bx_pt hs hy))⟩
    refine ⟨M.upper x,⟨M.upperAnti hx.2,M.upperAnti hx.1⟩,?_⟩
    refine ((M.upperLim x).comp Hx').congr' ?_
    filter_upwards [He] with y hy
    change M.R.Ψ (a.T' (a.T (F (s+y*I))))=M.R.Ψ (F (s+y*I))
    rw [a.L.l _ (D.maps (bx_pt hs hy))]

/-- Every side rectangle wider than four has both physical marked intervals
meeting the actually embedded central trim. This converts the analytic
side width into a finite marked combinatorial label. -/
theorem wide_side_meets_trim (M : MarkedFlower H a) {l u l' u' W : ℝ} {F : ℂ→ℂ}
    (D : ActualSideRectangle a l u l' u' W F) (hW : 4<W) :
    (∃ x∈Ioo l u,M.lower x∈Ioo 1 (M.R.W-1)) ∧
    ∃ x∈Ioo l' u',M.upper x∈Ioo 1 (M.R.W-1) := by
  have e := actual_side_overlap M D
  let L := max (M.lower l) (M.upper u')
  let U := min (M.lower u) (M.upper l')
  have hLU : 2<U-L := by
    change W≤max 0 (U-L)+2 at e
    by_contra! h
    have h' : max 0 (U-L)≤2 := max_le (by norm_num) h
    linarith
  have hL0 : 0<L := (M.lowerMaps (mem_univ l)).1.trans_le (le_max_left _ _)
  have hU : U<M.R.W := (min_le_left _ _).trans_lt (M.lowerMaps (mem_univ u)).2
  obtain ⟨x,hx1,hx2⟩ := exists_between (show max L 1<min U (M.R.W-1) from
    max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
  have hxc : x∈Ioo 1 (M.R.W-1) := ⟨(le_max_right _ _).trans_lt hx1,hx2.trans_le (min_le_right _ _)⟩
  have hlo : M.lower l<x := (le_max_left _ _).trans_lt ((le_max_left L 1).trans_lt hx1)
  have hhi : x<M.lower u := (hx2.trans_le (min_le_left U _)).trans_le (min_le_left _ _)
  have hlo' : M.upper u'<x := (le_max_right _ _).trans_lt ((le_max_left L 1).trans_lt hx1)
  have hhi' : x<M.upper l' := (hx2.trans_le (min_le_left U _)).trans_le (min_le_right _ _)
  have hleft : ∃ y∈Ioo l u,M.lower y=x := by
    obtain ⟨y,hy,he⟩ := isPreconnected_Icc.intermediate_value
      (left_mem_Icc.mpr D.left_ne.le) (right_mem_Icc.mpr D.left_ne.le)
      M.lowerCont.continuousOn ⟨hlo.le,hhi.le⟩
    have h1 : l<y := lt_of_le_of_ne hy.1 (fun e=>by rw [← e] at he; linarith)
    have h2 : y<u := lt_of_le_of_ne hy.2 (fun e=>by rw [e] at he; linarith)
    exact ⟨y,⟨h1,h2⟩,he⟩
  have hright : ∃ y∈Ioo l' u',M.upper y=x := by
    obtain ⟨y,hy,he⟩ := isPreconnected_Icc.intermediate_value
      (right_mem_Icc.mpr D.right_ne.le) (left_mem_Icc.mpr D.right_ne.le)
      M.upperCont.continuousOn ⟨hlo'.le,hhi'.le⟩
    have h1 : l'<y := lt_of_le_of_ne hy.1 (fun e=>by rw [← e] at he; linarith)
    have h2 : y<u' := lt_of_le_of_ne hy.2 (fun e=>by rw [e] at he; linarith)
    exact ⟨y,⟨h1,h2⟩,he⟩
  obtain ⟨y,hy,he⟩ := hleft
  obtain ⟨z,hz,hf⟩ := hright
  exact ⟨⟨y,hy,he ▸ hxc⟩,⟨z,hz,hf ▸ hxc⟩⟩

/-- All genuinely distinct wide marked side classes inside one flower have
at most 9 q_left q_right possibilities, by actual overlap, central trim
incidence, and periodic endpoint marking. The finite cutoff is independent
of the global period and all widths. -/
theorem actual_wide_side_count (M : MarkedFlower H a) {α β : Type*}
    [Fintype α] [Fintype β] {l u : α→ℝ} {l' u' : β→ℝ}
    (hlen : ∀ i,u i-l i≤1) (hlen' : ∀ i,u' i-l' i≤1)
    {n : ℕ} {f : Fin n→(α×ℤ)×(β×ℤ)} (hi : Injective f)
    (hrect : ∀ j,∃ W F,4<W ∧ ActualSideRectangle a
      (l (f j).1.1+(f j).1.2) (u (f j).1.1+(f j).1.2)
      (l' (f j).2.1+(f j).2.2) (u' (f j).2.1+(f j).2.2) W F) :
    n≤9*Fintype.card α*Fintype.card β := by
  let T : Set ℝ := {x|M.lower x∈Ioo 1 (M.R.W-1)}
  let T' : Set ℝ := {x|M.upper x∈Ioo 1 (M.R.W-1)}
  refine periodic_side_pair_bound (T:=T) (T':=T') hlen hlen'
    (fun x hx y hy=>M.lowerTurn x y hx hy) (fun x hx y hy=>M.upperTurn x y hx hy) hi ?_
  intro j
  obtain ⟨W,F,hW,D⟩ := hrect j
  obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := wide_side_meets_trim M D hW
  exact ⟨⟨x,hx',hx⟩,⟨y,hy',hy⟩⟩

end GeneralMultibrot.CanonicalIdeal
