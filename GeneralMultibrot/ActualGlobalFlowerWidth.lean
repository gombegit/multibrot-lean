/-
Private general-degree Multibrot. S5 global (not local Δ_x) width:
canonical full flower-class rectangles are transported into one
chosen global universal HP chart. Complete ordinary end lines, not
truncated local intervals, are used. Actual global alternation
yields the exact product bound for the whole canonical rectangles.
-/
module
public import GeneralMultibrot.ActualGlobalFlowerLineOrder
public import GeneralMultibrot.CanonicalIntrinsicWidth

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.ActualGlobalFlowerLineOrder
open GeneralMultibrot.CanonicalQuadCore (S pt_ev)
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
noncomputable section
namespace GeneralMultibrot.ActualGlobalFlowerWidth
set_option maxHeartbeats 2400000

/-- General real alternating endpoints; either orientation yields
an actual strict interior crossing of proper HP paths. -/
theorem real_linked_HP_crosscuts {a b c d:ℝ}(h:RealLinked a b c d)
    (α:Path (a:ℂ) (b:ℂ))(β:Path (c:ℂ) (d:ℂ))(hα:Injective α)
    (hαH:∀t∈Ioo (0:I) 1,0<(α t).im)
    (hβH:∀t∈Ioo (0:I) 1,0<(β t).im) :
    ∃s∈Ioo (0:I) 1,∃t∈Ioo (0:I) 1,α s=β t := by
  have hab:a≠b:=by
    intro he
    subst b
    simp [RealLinked] at h
    rcases h with h|h <;> linarith [h.1,h.2.1]
  have hSym(t:I)(ht:t∈Ioo (0:I) 1):σ t∈Ioo (0:I) 1:=by
    change (0:ℝ)<1-(t:ℝ)∧1-(t:ℝ)<1
    have h0:(0:ℝ)<(t:ℝ):=ht.1
    have h1:(t:ℝ)<1:=ht.2
    exact ⟨by linarith,by linarith⟩
  rcases lt_or_gt_of_ne hab with hab|hab
  · rw [RealLinked,min_eq_left hab.le,max_eq_right hab.le] at h
    rcases h with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
    · exact alternating_halfplane_crosscuts hab h1 h2 (fun ht=>h3.elim (fun he=>he.not_ge ht.1)
        (fun he=>he.not_ge ht.2)) α β hα hαH hβH
    · obtain ⟨s,hs,t,ht,he⟩:=alternating_halfplane_crosscuts hab h1 h2 (fun ht=>h3.elim (fun he=>he.not_ge ht.1)
        (fun he=>he.not_ge ht.2)) α β.symm hα hαH (fun t ht=>hβH _ (hSym t ht))
      exact ⟨s,hs,σ t,hSym t ht,he⟩
  · rw [RealLinked,min_eq_right hab.le,max_eq_left hab.le] at h
    rcases h with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
    · obtain ⟨s,hs,t,ht,he⟩:=alternating_halfplane_crosscuts hab h1 h2 (fun ht=>h3.elim (fun he=>he.not_ge ht.1)
        (fun he=>he.not_ge ht.2)) α.symm β (hα.comp unitInterval.symm_bijective.injective)
        (fun t ht=>hαH _ (hSym t ht)) hβH
      exact ⟨σ s,hSym s hs,t,ht,he⟩
    · obtain ⟨s,hs,t,ht,he⟩:=alternating_halfplane_crosscuts hab h1 h2 (fun ht=>h3.elim (fun he=>he.not_ge ht.1)
        (fun he=>he.not_ge ht.2)) α.symm β.symm (hα.comp unitInterval.symm_bijective.injective)
        (fun t ht=>hαH _ (hSym t ht)) (fun t ht=>hβH _ (hSym t ht))
      exact ⟨σ s,hSym s hs,σ t,hSym t ht,he⟩

/-- The genuine whole marked universal HP widths obey the linked
product bound with no orientation convention on the real axis. -/
theorem global_linked_rectangle_width {W V:ℝ}{A B C D:Set ℝ}{F G P Q:ℂ→ℂ}
    (H:MarkedHPRectangle W A B F G)(K:MarkedHPRectangle V C D P Q)
    (hOrder:∀a∈A,∀b∈B,∀c∈C,∀d∈D,RealLinked a b c d):
    W*V≤1 := by
  let T:=Q∘F
  let R:=G∘P
  have L:BI W V T R:=⟨K.d'.comp H.d H.m,K.m'.comp H.m,H.d'.comp K.d K.m,H.m'.comp K.m,
    (fun z hz=>by dsimp [T,R];rw [K.r _ (H.m hz),H.l _ hz]),
    (fun z hz=>by dsimp [T,R];rw [H.r _ (K.m hz),K.l _ hz])⟩
  have hCross:∀s∈Ioo 0 W,∀t∈Ioo 0 V,∃y∈Ioo (0:ℝ) 1,(T (s+y*Complex.I)).re=t:=by
    intro s hs t ht
    obtain ⟨a,ha,hLa⟩:=H.start s hs
    obtain ⟨b,hb,hLb⟩:=H.fin s hs
    obtain ⟨c,hc,hLc⟩:=K.start t ht
    obtain ⟨d,hd,hLd⟩:=K.fin t ht
    have h:=hOrder a ha b hb c hc d hd
    have hab:a≠b:=by
      intro he
      subst b
      simp [RealLinked] at h
      rcases h with h|h <;> linarith [h.1,h.2.1]
    have hcd:c≠d:=by
      intro he
      subst d
      rcases h with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩ <;> exact h3.elim (fun hh=>hh.not_ge h1.le) (fun hh=>hh.not_ge h2.le)
    obtain ⟨α,hαi,hα,hαH⟩:=H.leaf_path hs hLa hLb hab
    obtain ⟨β,hβi,hβ,hβH⟩:=K.leaf_path ht hLc hLd hcd
    obtain ⟨x,hx,y,hy,he⟩:=real_linked_HP_crosscuts h α β hαi hαH hβH
    rw [hα x hx,hβ y hy] at he
    refine ⟨x,hx,?_⟩
    change (Q (F (s+(x:ℝ)*Complex.I))).re=t
    rw [he,K.l _ (bx_pt ht hy)]
    simp
  have he:=L.ab (a:=V) (b:=W) K.pos H.pos le_rfl hCross
  simpa [mul_comm] using he

/-- Two chosen exact distinct flower end lifts in the same global
cover determine the actual full canonical oriented arc class. -/
noncomputable def global_pair_arc {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){e f base:ι}{T T' U U':ℂ→ℂ}
    (W:Lift (P e) (P base) (h e) (h base) T T')
    (Z:Lift (P f) (P base) (h f) (h base) U U')(hef:e≠f):Arc P h:=
  ⟨e,f,_,_,W.trans Z.symm,(H.dich (W.trans Z.symm)).resolve_right (fun he=>hef he.1)⟩

/-- Actual canonical complete flower-class rectangle in the common
global universal HP. Both ideal sides are the ENTIRE real end-line
images, never local star-sector subintervals. -/
theorem actual_global_pair_canonical_rectangle {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){e f base:ι}{T T' U U':ℂ→ℂ}
    (W:Lift (P e) (P base) (h e) (h base) T T')
    (Z:Lift (P f) (P base) (h f) (h base) U U')(hef:e≠f)
    (C:Rec (global_pair_arc H W Z hef)) :
    ∃ F G,MarkedHPRectangle C.W (wholeLine H W) (wholeLine H Z) F G := by
  let a:=global_pair_arc H W Z hef
  let F:=se (h base) ∘ T ∘ C.Φ
  let G:=C.Ψ ∘ T' ∘ sl (h base)
  have hWm:MapsTo (T∘C.Φ) (Bx C.W) (S (h base)):=W.m.comp C.q.m
  have hGm:MapsTo (T'∘sl (h base)) upperHP (S (h e)):=W.m'.comp (sl_maps (H.pos base))
  refine ⟨F,G,⟨C.q.pos,(se_diff _).differentiableOn.comp (W.d.comp C.q.d C.q.m) hWm,
    C.q.d'.comp (W.d'.comp (sl_diff (h base)) (sl_maps (H.pos base))) hGm,
    (se_maps (H.pos base)).comp hWm,C.q.m'.comp hGm,?_,?_,?_,?_⟩⟩
  · intro z hz
    dsimp [F,G]
    rw [sl_se (H.pos base) (W.m (C.q.m hz)),W.l _ (C.q.m hz),C.q.l z hz]
  · intro z hz
    dsimp [F,G]
    rw [C.q.r _ (W.m' (sl_maps (H.pos base) hz)),W.r _ (sl_maps (H.pos base) hz),se_sl (H.pos base) hz]
  · intro s hs
    obtain ⟨v,hv⟩:=C.q.start s hs
    have hV:Tendsto (fun y:ℝ=>C.Φ (s+y*Complex.I)) (𝓝[>] (0:ℝ))
        (𝓝[S (h e)] (v:ℂ)):=tendsto_nhdsWithin_iff.2 ⟨hv,(pt_ev hs).1.mono (fun _ hz=>C.q.m hz)⟩
    exact ⟨hpEndMark H W v,⟨v,rfl⟩,(hpEndOrdinaryPoint H W v).lim.comp hV⟩
  · intro s hs
    obtain ⟨v,hv,hL⟩:=C.q.fin s hs
    have hvJ:v∈a.J:=C.J_eq.symm ▸ hv
    obtain ⟨u,hU⟩:=a.up H hvJ
    have hV:Tendsto (fun y:ℝ=>C.Φ (s+y*Complex.I)) (𝓝[<] (1:ℝ))
        (𝓝[S (h e)] ((v:ℂ)+h e*Complex.I)):=tendsto_nhdsWithin_iff.2 ⟨hL,(pt_ev hs).2.mono (fun _ hz=>C.q.m hz)⟩
    refine ⟨hpEndMark H Z u,⟨u,rfl⟩,?_⟩
    refine (((hpEndOrdinaryPoint H Z u).lim).comp (hU.comp hV)).congr' ?_
    filter_upwards [(pt_ev hs).2] with y hy
    change se (h base) (U (U' (T (C.Φ (s+y*Complex.I)))))=se (h base) (T (C.Φ (s+y*Complex.I)))
    rw [Z.r _ (W.m (C.q.m hy))]

/-- Exact S5 bound on the widths of the two whole canonical
flower-class rectangles, once four genuine chosen global lifts
have alternating sample marks (obtained via actual Δ_x inclusion). -/
theorem actual_linked_whole_flower_widths {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){e₀ e₁ e₂ e₃ base:ι}
    {T₀ T₀' T₁ T₁' T₂ T₂' T₃ T₃':ℂ→ℂ}
    (W₀:Lift (P e₀) (P base) (h e₀) (h base) T₀ T₀')
    (W₁:Lift (P e₁) (P base) (h e₁) (h base) T₁ T₁')
    (W₂:Lift (P e₂) (P base) (h e₂) (h base) T₂ T₂')
    (W₃:Lift (P e₃) (P base) (h e₃) (h base) T₃ T₃')
    (h01:e₀≠e₁)(h02:e₀≠e₂)(h03:e₀≠e₃)(h12:e₁≠e₂)(h13:e₁≠e₃)(h23:e₂≠e₃)
    (v₀ v₁ v₂ v₃:ℝ)
    (hLink:RealLinked (hpEndMark H W₀ v₀) (hpEndMark H W₂ v₂) (hpEndMark H W₁ v₁) (hpEndMark H W₃ v₃))
    (C:Rec (global_pair_arc H W₀ W₂ h02))(D:Rec (global_pair_arc H W₁ W₃ h13)):
    C.W*D.W≤1 := by
  obtain ⟨F,G,hF⟩:=actual_global_pair_canonical_rectangle H W₀ W₂ h02 C
  obtain ⟨P',Q',hQ⟩:=actual_global_pair_canonical_rectangle H W₁ W₃ h13 D
  exact global_linked_rectangle_width hF hQ (complete_real_line_link
    (wholeLine_connected H W₀) (wholeLine_connected H W₂) (wholeLine_connected H W₁) (wholeLine_connected H W₃)
    (distinct_wholeLines_disjoint H W₀ W₂ h02) (distinct_wholeLines_disjoint H W₀ W₁ h01)
    (distinct_wholeLines_disjoint H W₀ W₃ h03) (distinct_wholeLines_disjoint H W₂ W₁ h12.symm)
    (distinct_wholeLines_disjoint H W₂ W₃ h23) (distinct_wholeLines_disjoint H W₁ W₃ h13)
    (mem_range_self v₀) (mem_range_self v₂) (mem_range_self v₁) (mem_range_self v₃) hLink)

end GeneralMultibrot.ActualGlobalFlowerWidth
