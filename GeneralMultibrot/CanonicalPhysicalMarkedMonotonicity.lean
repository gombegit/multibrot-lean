/-
Private general-degree Multibrot. Exact AL §5.1.3 side width monotonicity
for actual two distinct flower end classes and same-end peripheral
classes. True cross-surface marked lift and compatible far transition
determine the two marked rectangles in one HP. Their widths compare
without assuming injectivity of the surface map.
-/
module
public import GeneralMultibrot.CanonicalCrossSurfaceFarMarking
public import GeneralMultibrot.CanonicalMarkedOverflowWidth

@[expose] public section
open Set Filter Topology Function Complex
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open CanonicalQuadCore (S)

def lowerMark (h x : ℝ) : ℝ := Real.exp (π*x/h)
def farMark (h : ℝ) (r : ℝ→ℝ) (x : ℝ) : ℝ := -Real.exp (π*r x/h)

lemma lowerMark_mono {h : ℝ} (hh : 0<h) : StrictMono (lowerMark h) :=
  fun _ _ hxy=>Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy Real.pi_pos) hh)
lemma lowerMark_cont (h : ℝ) : Continuous (lowerMark h) := by unfold lowerMark;fun_prop
lemma farMark_mono {h : ℝ} (hh : 0<h) {r : ℝ→ℝ} (hr : StrictAnti r) : StrictMono (farMark h r) :=
  fun _ _ hxy=>neg_lt_neg (lowerMark_mono hh (hr hxy))
lemma farMark_cont (h : ℝ) {r : ℝ→ℝ} (hr : Continuous r) : Continuous (farMark h r) :=
  ((lowerMark_cont h).comp hr).neg

lemma lowerMark_pos (h x : ℝ) : 0<lowerMark h x := Real.exp_pos _
lemma farMark_neg (h : ℝ) (r : ℝ→ℝ) (x : ℝ) : farMark h r x<0 := neg_neg_of_pos (Real.exp_pos _)

lemma sl_lowerMark {h : ℝ} (hh : 0<h) (x : ℝ) :
    Tendsto (sl h) (𝓝[upperHP] (lowerMark h x:ℂ)) (𝓝[S h] (x:ℂ)) := by
  have he := sl_pos_limit (h:=h) (lowerMark_pos h x)
  have hx : h/π*Real.log (lowerMark h x)=x := by
    rw [lowerMark,Real.log_exp]
    field_simp
  rw [hx] at he
  exact tendsto_nhdsWithin_iff.mpr ⟨he.mono_left nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin.mono (fun _ hz=>sl_maps hh hz)⟩

lemma sl_farMark {h : ℝ} (hh : 0<h) (r : ℝ→ℝ) (x : ℝ) :
    Tendsto (sl h) (𝓝[upperHP] (farMark h r x:ℂ)) (𝓝[S h] ((r x:ℂ)+h*I)) := by
  have he := sl_neg_limit (h:=h) hh (Real.exp_pos (π*r x/h))
  rw [Real.log_exp,show h/π*(π*r x/h)=r x by field_simp] at he
  exact tendsto_nhdsWithin_iff.mpr ⟨he,eventually_mem_nhdsWithin.mono fun _ hz=>sl_maps hh hz⟩

lemma hp_lower_transport {P Q J : ℂ→ℂ} {h h' : ℝ} (hh : 0<h) (hh' : 0<h')
    (E : EndTransport P Q J h h') (x : ℝ) :
    Tendsto (se h'∘E.T∘sl h) (𝓝[upperHP] (lowerMark h x:ℂ))
      (𝓝 (lowerMark h' (E.k x):ℂ)) := by
  have he := (E.low x).comp (sl_lowerMark hh x)
  have h := (se_diff h').continuous.continuousAt.tendsto.comp he
  rw [se,exp_low] at h
  exact h

lemma hp_far_transport {P Q J : ℂ→ℂ} {h h' : ℝ} (hh : 0<h) (hh' : 0<h')
    (E : EndTransport P Q J h h') {r r' k : ℝ→ℝ}
    (hfar : ∀ x : ℝ,Tendsto E.T (𝓝[S h] ((r x:ℂ)+h*I)) (𝓝 ((r' (k x):ℂ)+h'*I)))
    (x : ℝ) :
    Tendsto (se h'∘E.T∘sl h) (𝓝[upperHP] (farMark h r x:ℂ))
      (𝓝 (farMark h' r' (k x):ℂ)) := by
  have he := (hfar x).comp (sl_farMark hh r x)
  have h := (se_diff h').continuous.continuousAt.tendsto.comp he
  rw [se,exp_up hh'] at h
  exact h

/-- Actual marked widths of separated peripheral sides on one ordinary
end compare under the real physical near-identity lift. -/
theorem actual_peripheral_side_monotone {P Q J : ℂ→ℂ} {h h' : ℝ}
    (hh : 0<h) (hh' : 0<h') (E : EndTransport P Q J h h')
    {l u c d : ℝ} (hlu : l<u) (hcd : c<d) (hsep : u<c ∨ d<l) :
    ∃ W V F G F' G',
      FullMarkedHPRectangle W (lowerMark h '' Ioo l u) (lowerMark h '' Ioo c d) F G ∧
      FullMarkedHPRectangle V ((lowerMark h' ∘ E.k) '' Ioo l u) ((lowerMark h' ∘ E.k) '' Ioo c d) F' G' ∧ W≤V := by
  let f := lowerMark h
  let g := lowerMark h'∘E.k
  have fm := lowerMark_mono hh
  have gm := (lowerMark_mono hh').comp E.km
  obtain ⟨W,F,G,H⟩ := actual_hp_four_sides (fm hlu) (fm hcd) (hsep.elim
    (fun h=>Or.inr (fm h)) (fun h=>Or.inl (fm h)))
  obtain ⟨V,F',G',K⟩ := actual_hp_four_sides (gm hlu) (gm hcd) (hsep.elim
    (fun h=>Or.inr (gm h)) (fun h=>Or.inl (gm h)))
  have hF : FullMarkedHPRectangle W (f '' Ioo l u) (f '' Ioo c d) F G := by
    rw [(lowerMark_cont h).image_Ioo_of_strictMono fm,(lowerMark_cont h).image_Ioo_of_strictMono fm]
    exact H
  have hK : FullMarkedHPRectangle V (g '' Ioo l u) (g '' Ioo c d) F' G' := by
    rw [((lowerMark_cont h').comp E.kc).image_Ioo_of_strictMono gm,
      ((lowerMark_cont h').comp E.kc).image_Ioo_of_strictMono gm]
    exact K
  refine ⟨W,V,F,G,F',G',hF,hK,?_⟩
  let T := se h' ∘ E.T ∘ sl h
  have Td : DifferentiableOn ℂ T upperHP := (se_diff h').differentiableOn.comp
    (E.d.comp (sl_diff h) (sl_maps hh)) (E.m.comp (sl_maps hh))
  have Tm : MapsTo T upperHP upperHP := (se_maps hh').comp (E.m.comp (sl_maps hh))
  refine actual_marked_HP_monotone hF hK Td Tm ?_ ?_
  · rintro z ⟨x,hx,rfl⟩
    exact ⟨g x,⟨x,hx,rfl⟩,hp_lower_transport hh hh' E x⟩
  · rintro z ⟨x,hx,rfl⟩
    exact ⟨g x,⟨x,hx,rfl⟩,hp_lower_transport hh hh' E x⟩

/-- Actual class width monotonicity for two distinct physical flower ends,
with simultaneous true low and far marking alignment. Both rectangles
are constructed, with specified endpoint image intervals. -/
theorem actual_distinct_flower_side_monotone {ι : Type*} {Y Y' : Set ℂ}
    {N N' : ι→Filter ℂ} {P Q : ι→ℂ→ℂ} {h h' : ι→ℝ}
    {J : ℂ→ℂ} (H : Sys Y N P h) (K : Sys Y' N' Q h')
    (E : ∀ i,EndTransport (P i) (Q i) J (h i) (h' i))
    (a : Arc P h) (hef : a.e≠a.f) {l u c d : ℝ} (hlu : l<u) (hcd : c<d) :
    ∃ b : Arc Q h', b.e=a.e ∧ b.f=a.f ∧
      ∃ r r' : ℝ→ℝ,
        (∀ x : ℝ,Tendsto a.T' (𝓝[S (h a.f)] (x:ℂ)) (𝓝[S (h a.e)] ((r x:ℂ)+h a.e*I))) ∧
        (∀ x : ℝ,Tendsto b.T' (𝓝[S (h' a.f)] (x:ℂ)) (𝓝[S (h' a.e)] ((r' x:ℂ)+h' a.e*I))) ∧
        ∃ W V F G F' G',
          FullMarkedHPRectangle W (lowerMark (h a.e) '' Ioo l u) (farMark (h a.e) r '' Ioo c d) F G ∧
          FullMarkedHPRectangle V ((lowerMark (h' a.e)∘(E a.e).k) '' Ioo l u)
            ((farMark (h' a.e) r'∘(E a.f).k) '' Ioo c d) F' G' ∧ W≤V := by
  obtain ⟨b,be,bf,r,r',rc,rc',ra,ra',rl,rl',hfar⟩ := actual_far_end_transport H K E a hef
  let f := lowerMark (h a.e)
  let g := farMark (h a.e) r
  let f' := lowerMark (h' a.e)∘(E a.e).k
  let g' := farMark (h' a.e) r'∘(E a.f).k
  have fm := lowerMark_mono (H.pos a.e)
  have gm := farMark_mono (H.pos a.e) ra
  have fm' := (lowerMark_mono (K.pos a.e)).comp (E a.e).km
  have gm' := (farMark_mono (K.pos a.e) ra').comp (E a.f).km
  obtain ⟨W,F,G,HF⟩ := actual_hp_four_sides (fm hlu) (gm hcd)
    (Or.inl ((farMark_neg (h a.e) r d).trans (lowerMark_pos (h a.e) l)))
  obtain ⟨V,F',G',KF⟩ := actual_hp_four_sides (fm' hlu) (gm' hcd)
    (Or.inl ((farMark_neg (h' a.e) r' ((E a.f).k d)).trans (lowerMark_pos (h' a.e) ((E a.e).k l))))
  have hF : FullMarkedHPRectangle W (f '' Ioo l u) (g '' Ioo c d) F G := by
    rw [(lowerMark_cont _).image_Ioo_of_strictMono fm,(farMark_cont _ rc).image_Ioo_of_strictMono gm]
    exact HF
  have hK : FullMarkedHPRectangle V (f' '' Ioo l u) (g' '' Ioo c d) F' G' := by
    rw [((lowerMark_cont _).comp (E a.e).kc).image_Ioo_of_strictMono fm',
      ((farMark_cont _ rc').comp (E a.f).kc).image_Ioo_of_strictMono gm']
    exact KF
  refine ⟨b,be,bf,r,r',rl,rl',W,V,F,G,F',G',hF,hK,?_⟩
  let T := se (h' a.e) ∘ (E a.e).T ∘ sl (h a.e)
  have Td : DifferentiableOn ℂ T upperHP := (se_diff _).differentiableOn.comp
    ((E a.e).d.comp (sl_diff _) (sl_maps (H.pos a.e))) ((E a.e).m.comp (sl_maps (H.pos a.e)))
  have Tm : MapsTo T upperHP upperHP := (se_maps (K.pos a.e)).comp ((E a.e).m.comp (sl_maps (H.pos a.e)))
  refine actual_marked_HP_monotone hF hK Td Tm ?_ ?_
  · rintro z ⟨x,hx,rfl⟩
    exact ⟨f' x,⟨x,hx,rfl⟩,hp_lower_transport (H.pos a.e) (K.pos a.e) (E a.e) x⟩
  · rintro z ⟨x,hx,rfl⟩
    exact ⟨g' x,⟨x,hx,rfl⟩,hp_far_transport (H.pos a.e) (K.pos a.e) (E a.e) hfar x⟩

end GeneralMultibrot.CanonicalIdeal
