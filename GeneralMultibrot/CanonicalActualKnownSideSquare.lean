/-
Private general-degree Multibrot AL5.1.3. Strengthen the already
verified actual cross-level width comparison by retaining the
ONE exact commuting marked lift square of the target arc. This
prevents an existential width comparison to a possibly different
global path class. The analytic proof is preserved, only its
actual geometric square is carried in the output.
-/
module
public import GeneralMultibrot.CanonicalActualKnownSideWidth
public import GeneralMultibrot.CanonicalActualHorizontalWidthMonotonicity

@[expose] public section
open Set Filter Topology Complex Function
open scoped Real
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalActualHorizontalWidthMonotonicity
open GeneralMultibrot.CanonicalActualMarkedWidthIdentity
open GeneralMultibrot.CanonicalActualFarMarkIdentity
noncomputable section
namespace GeneralMultibrot.CanonicalActualKnownSideSquare
set_option maxHeartbeats 2200000

/-- Exact marked SIDE widths (including same-flower nontrivial
returns) using only the actual inner end transports. The two full
half-plane quadrilaterals have the actual transported side intervals. -/
theorem actual_inner_flower_side_monotone_with_square {ι:Type*}{Y Y':Set ℂ}{N N':ι→Filter ℂ}
    {P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}(H:Sys Y N P h)(K:Sys Y' N' Q k)
    (I₀:Set ι)(E:∀i∈I₀,EndTransport (P i) (Q i) J (h i) (k i))
    (hfib:∀(i:ι)(hi:i∈I₀) z,z∈S (h i)→∀w∈S (h i),P i z=P i w→(E i hi).T z=(E i hi).T w→z=w)
    (a:Arc P h)(hae:a.e∈I₀)(haf:a.f∈I₀){l u c d:ℝ}(hlu:l<u)(hcd:c<d):
    ∃ b:Arc Q k,b.e=a.e∧b.f=a.f∧
      (∀z∈S (h a.e),b.T ((E a.e hae).T z)=(E a.f haf).T (a.T z))∧
      ∃ r r':ℝ→ℝ,
        (∀ x:ℝ,Tendsto a.T' (𝓝[S (h a.f)] (x:ℂ)) (𝓝[S (h a.e)] ((r x:ℂ)+h a.e*I)))∧
        (∀ x:ℝ,Tendsto b.T' (𝓝[S (k a.f)] (x:ℂ)) (𝓝[S (k a.e)] ((r' x:ℂ)+k a.e*I)))∧
        ∃ W V₀ F G F' G',
          FullMarkedHPRectangle W (lowerMark (h a.e) '' Ioo l u) (farMark (h a.e) r '' Ioo c d) F G ∧
          FullMarkedHPRectangle V₀ ((lowerMark (k a.e)∘(E a.e hae).k) '' Ioo l u)
            ((farMark (k a.e) r'∘(E a.f haf).k) '' Ioo c d) F' G' ∧ W≤V₀:=by
  let U:=E a.e hae;let V:=E a.f haf
  obtain ⟨T,R,L,hSq,hSq'⟩:=actual_two_end_square_partial H K a U V
  have hNon:Nt (k a.e) (k a.f) T:=by
    rcases K.dich L with h|⟨he,hn,hTrans⟩
    · exact h
    · exfalso
      rcases a with ⟨e,f,S₀,R₀,L₀,N₀⟩
      change e=f at he;subst f
      exact actual_no_return_collapse (H.af e) (K.pos e) (E e hae) L₀ N₀ hSq (hfib e hae) ⟨hn,hTrans⟩
  let b:Arc Q k:=⟨a.e,a.f,T,R,L,hNon⟩
  obtain ⟨r,rc,ra,rm,rl,rl'⟩:=actual_far_boundary_both H a
  obtain ⟨r',rc',ra',rm',rt,rt'⟩:=actual_far_boundary_both K b
  have hfar:∀x:ℝ,Tendsto U.T (𝓝[S (h a.e)] ((r x:ℂ)+h a.e*I)) (𝓝 ((r' (V.k x):ℂ)+k a.e*I)):=by
    intro x
    have hX:Tendsto (V.T∘a.T) (𝓝[S (h a.e)] ((r x:ℂ)+h a.e*I)) (𝓝[S (k a.f)] (V.k x:ℂ)):=
      tendsto_nhdsWithin_iff.mpr ⟨(V.low x).comp (rl' x),eventually_mem_nhdsWithin.mono fun _ hz=>V.m (a.L.m hz)⟩
    have he:=((rt (V.k x)).mono_right nhdsWithin_le_nhds).comp hX
    refine he.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    change R (V.T (a.T z))=U.T z
    rw [hSq' _ (a.L.m hz),a.L.l z hz]
  let f := lowerMark (h a.e)
  let g := farMark (h a.e) r
  let f' := lowerMark (k a.e)∘U.k
  let g' := farMark (k a.e) r'∘V.k
  have fm := lowerMark_mono (H.pos a.e)
  have gm := farMark_mono (H.pos a.e) ra
  have fm' := (lowerMark_mono (K.pos a.e)).comp U.km
  have gm' := (farMark_mono (K.pos a.e) ra').comp V.km
  obtain ⟨W,F,G,HF⟩ := actual_hp_four_sides (fm hlu) (gm hcd)
    (Or.inl ((farMark_neg (h a.e) r d).trans (lowerMark_pos (h a.e) l)))
  obtain ⟨V₀,F',G',KF⟩ := actual_hp_four_sides (fm' hlu) (gm' hcd)
    (Or.inl ((farMark_neg (k a.e) r' (V.k d)).trans (lowerMark_pos (k a.e) (U.k l))))
  have hF : FullMarkedHPRectangle W (f '' Ioo l u) (g '' Ioo c d) F G := by
    rw [(lowerMark_cont _).image_Ioo_of_strictMono fm,(farMark_cont _ rc).image_Ioo_of_strictMono gm]
    exact HF
  have hK : FullMarkedHPRectangle V₀ (f' '' Ioo l u) (g' '' Ioo c d) F' G' := by
    rw [((lowerMark_cont _).comp U.kc).image_Ioo_of_strictMono fm',
      ((farMark_cont _ rc').comp V.kc).image_Ioo_of_strictMono gm']
    exact KF
  refine ⟨b,rfl,rfl,hSq,r,r',rl,rt,W,V₀,F,G,F',G',hF,hK,?_⟩
  let T := se (k a.e) ∘ U.T ∘ sl (h a.e)
  have Td : DifferentiableOn ℂ T upperHP := (se_diff _).differentiableOn.comp
    (U.d.comp (sl_diff _) (sl_maps (H.pos a.e))) (U.m.comp (sl_maps (H.pos a.e)))
  have Tm : MapsTo T upperHP upperHP := (se_maps (K.pos a.e)).comp (U.m.comp (sl_maps (H.pos a.e)))
  refine actual_marked_HP_monotone hF hK Td Tm ?_ ?_
  · rintro z ⟨x,hx,rfl⟩
    exact ⟨f' x,⟨x,hx,rfl⟩,hp_lower_transport (H.pos a.e) (K.pos a.e) U x⟩
  · rintro z ⟨x,hx,rfl⟩
    exact ⟨g' x,⟨x,hx,rfl⟩,hp_far_transport (H.pos a.e) (K.pos a.e) U hfar x⟩


/-- Actual transferred full measured side rectangle for a given source
rectangle. The genuine E is shared for all marks of the actual inner
end family. Any independently chosen source width W is compared, not
just a convenient existential rectangle width. -/
theorem actual_inner_flower_known_source_side_with_square {ι:Type*}{Y Y':Set ℂ}{N N':ι→Filter ℂ}
    {P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}(H:Sys Y N P h)(K:Sys Y' N' Q k)
    (I₀:Set ι)(E:∀i∈I₀,EndTransport (P i) (Q i) J (h i) (k i))
    (hfib:∀(i:ι)(hi:i∈I₀) z,z∈S (h i)→∀w∈S (h i),P i z=P i w→(E i hi).T z=(E i hi).T w→z=w)
    (a:Arc P h)(hae:a.e∈I₀)(haf:a.f∈I₀){l u c d:ℝ}(hlu:l<u)(hcd:c<d)
    {r₀:ℝ→ℝ}(hr₀:∀ x:ℝ,Tendsto a.T' (𝓝[S (h a.f)] (x:ℂ)) (𝓝[S (h a.e)] ((r₀ x:ℂ)+h a.e*I)))
    {W:ℝ}{F G:ℂ→ℂ}
    (A:FullMarkedHPRectangle W (lowerMark (h a.e) '' Ioo l u) (farMark (h a.e) r₀ '' Ioo c d) F G):
    ∃ b:Arc Q k,b.e=a.e∧b.f=a.f∧
      (∀z∈S (h a.e),b.T ((E a.e hae).T z)=(E a.f haf).T (a.T z))∧
      ∃ r':ℝ→ℝ,
        (∀ x:ℝ,Tendsto b.T' (𝓝[S (k a.f)] (x:ℂ)) (𝓝[S (k a.e)] ((r' x:ℂ)+k a.e*I)))∧
        ∃ V F' G',FullMarkedHPRectangle V
          (lowerMark (k a.e) '' Ioo ((E a.e hae).k l) ((E a.e hae).k u))
          (farMark (k a.e) r' '' Ioo ((E a.f haf).k c) ((E a.f haf).k d)) F' G'∧W≤V:=by
  obtain ⟨b,he,hf,hSq,r,r',hr,hr',W₀,V,F₀,G₀,F',G',hA,hB,hWV⟩:=
    actual_inner_flower_side_monotone_with_square H K I₀ E hfib a hae haf hlu hcd
  have hrr:r=r₀:=actual_far_boundary_mark_eq (H.pos a.f) hr hr₀
  rw [hrr] at hA
  have hW:W=W₀:=actual_same_marked_HP_width A hA
  rw [←hW] at hWV
  simp only [actual_marked_transport_image] at hB
  exact ⟨b,he,hf,hSq,r',hr',V,F',G',hB,hWV⟩


end GeneralMultibrot.CanonicalActualKnownSideSquare
