/-
Private general-degree Multibrot AL5.1.3 exact WHOLE horizontal
canonical flower width under the actual nonproper near-identity
inclusion. Only the two genuine INNER marked end transports are
required; no fictitious outer-end marked transport is assumed.
The image class is determined by true covering transitions, and
common-bush pi₁ reflection excludes same-flower collapse.
-/
module
public import GeneralMultibrot.CanonicalAllMarkedWidthMonotonicity
public import GeneralMultibrot.CanonicalIntrinsicWidth
public import GeneralMultibrot.HolomorphicRectangleWidth

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S pt_ev)
open GeneralMultibrot.FoliatedRectangleFlow
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalActualHorizontalWidthMonotonicity
set_option maxHeartbeats 1600000

/-- The true cross-surface square for a particular pair of transported
inner ends needs no transport at other ends. -/
theorem actual_two_end_square_partial {ι:Type*}{Y Y':Set ℂ}{N N':ι→Filter ℂ}
    {P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}(H:Sys Y N P h)(K:Sys Y' N' Q k)
    (a:Arc P h)(U:EndTransport (P a.e) (Q a.e) J (h a.e) (k a.e))
    (V:EndTransport (P a.f) (Q a.f) J (h a.f) (k a.f)):
    ∃ T R,Lift (Q a.e) (Q a.f) (k a.e) (k a.f) T R∧
      (∀z∈S (h a.e),T (U.T z)=V.T (a.T z))∧∀z∈S (h a.f),R (V.T z)=U.T (a.T' z):=by
  let z₀:ℂ:=(h a.e/2:ℝ)*I
  have hz:z₀∈S (h a.e):=by change 0<z₀.im∧z₀.im<h a.e;simp [z₀,H.pos]
  let w₀:=a.T z₀
  have hw:w₀∈S (h a.f):=a.L.m hz
  have hbase:Q a.e (U.T z₀)=Q a.f (V.T w₀):=by rw [U.c _ hz,V.c _ hw];exact congrArg J (a.L.c _ hz).symm
  obtain ⟨T,R,L,h0⟩:=(K.af a.e).exists_lift (K.af a.f) (U.m hz) (V.m hw) hbase
  have hSq:∀z∈S (h a.e),T (U.T z)=V.T (a.T z):=(K.af a.f).uniq
    (GeneralMultibrot.CanonicalStripAutomorphism.convex_S _).isPreconnected
    (L.d.continuousOn.comp U.d.continuousOn U.m) (V.d.continuousOn.comp a.L.d.continuousOn a.L.m)
    (L.m.comp U.m) (fun z hz=>by rw [L.c _ (U.m hz),U.c _ hz,V.c _ (a.L.m hz),a.L.c _ hz]) hz h0
  refine ⟨T,R,L,hSq,?_⟩
  intro z hz'
  have hE:=hSq _ (a.L.m' hz')
  rw [a.L.r _ hz'] at hE
  have hh:=congrArg R hE
  rw [L.l _ (U.m (a.L.m' hz'))] at hh
  exact hh.symm

/-- Whole canonical horizontal width, including nontrivial return to
one flower, compares through an actual marked inner-end transport.
The outer region does not need a degree-one near-identity marking. -/
theorem actual_inner_flower_whole_width_monotone {ι:Type*}{Y Y':Set ℂ}{N N':ι→Filter ℂ}
    {P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}(H:Sys Y N P h)(K:Sys Y' N' Q k)
    (I₀:Set ι)(E:∀i∈I₀,EndTransport (P i) (Q i) J (h i) (k i))
    (hfib:∀(i:ι)(hi:i∈I₀) z,z∈S (h i)→∀w∈S (h i),P i z=P i w→(E i hi).T z=(E i hi).T w→z=w)
    (a:Arc P h)(hae:a.e∈I₀)(haf:a.f∈I₀)(A:Rec a):
    ∃ b:Arc Q k,b.e=a.e∧b.f=a.f∧a.wid≤b.wid:=by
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
  obtain ⟨B⟩:=exists_rec K GeneralMultibrot.CanonicalQuadIntegral.quadMap b
  let G:=B.Ψ∘U.T∘A.Φ
  have Gd:DifferentiableOn ℂ G (Bx A.W):=B.q.d'.comp (U.d.comp A.q.d A.q.m) (U.m.comp A.q.m)
  have Gm:MapsTo G (Bx A.W) (Bx B.W):=B.q.m'.comp (U.m.comp A.q.m)
  have h0:∀x∈Ioo 0 A.W,Tendsto (fun y:ℝ=>(G (x+y*I)).im) (𝓝[>] 0) (𝓝 0):=by
    intro x hx
    obtain ⟨r,hr⟩:=A.q.start x hx
    have hs:Tendsto (fun y:ℝ=>A.Φ (x+y*I)) (𝓝[>] 0) (𝓝[S (h a.e)] (r:ℂ)):=
      tendsto_nhdsWithin_iff.mpr ⟨hr,((pt_ev hx).1).mono fun _ hy=>A.q.m hy⟩
    have hU:Tendsto (fun y:ℝ=>U.T (A.Φ (x+y*I))) (𝓝[>] 0) (𝓝[S (k a.e)] (U.k r:ℂ)):=
      tendsto_nhdsWithin_iff.mpr ⟨(U.low r).comp hs,((pt_ev hx).1).mono fun _ hy=>U.m (A.q.m hy)⟩
    exact (B.q.bot (U.k r)).comp hU
  have h1:∀x∈Ioo 0 A.W,Tendsto (fun y:ℝ=>(G (x+y*I)).im) (𝓝[<] 1) (𝓝 1):=by
    intro x hx
    obtain ⟨u,hu,huLim⟩:=A.q.fin x hx
    have huJ:u∈a.J:=A.J_eq.symm ▸ hu
    obtain ⟨_,_,_,_,C⟩:=H.cf a.L a.N
    obtain ⟨y,hy⟩:=C.lim_up a.L.m huJ
    have hs:Tendsto (fun s:ℝ=>A.Φ (x+s*I)) (𝓝[<] 1) (𝓝[S (h a.e)] ((u:ℂ)+h a.e*I)):=
      tendsto_nhdsWithin_iff.mpr ⟨huLim,((pt_ev hx).2).mono fun _ hs=>A.q.m hs⟩
    have ht:Tendsto (fun s:ℝ=>a.T (A.Φ (x+s*I))) (𝓝[<] 1) (𝓝[S (h a.f)] (y:ℂ)):=
      tendsto_nhdsWithin_iff.mpr ⟨hy.comp hs,((pt_ev hx).2).mono fun _ hs=>a.L.m (A.q.m hs)⟩
    have hV:Tendsto (fun s:ℝ=>V.T (a.T (A.Φ (x+s*I)))) (𝓝[<] 1) (𝓝[S (k a.f)] (V.k y:ℂ)):=
      tendsto_nhdsWithin_iff.mpr ⟨(V.low y).comp ht,((pt_ev hx).2).mono fun _ hs=>V.m (a.L.m (A.q.m hs))⟩
    obtain ⟨r,_,_,hrm,hrl,_⟩:=actual_far_boundary_both K b
    have hR:Tendsto (fun s:ℝ=>R (V.T (a.T (A.Φ (x+s*I))))) (𝓝[<] 1) (𝓝[S (k a.e)] ((r (V.k y):ℂ)+k a.e*I)):=
      (hrl (V.k y)).comp hV
    have hU:Tendsto (fun s:ℝ=>U.T (A.Φ (x+s*I))) (𝓝[<] 1) (𝓝[S (k a.e)] ((r (V.k y):ℂ)+k a.e*I)):=by
      refine hR.congr' ?_
      filter_upwards [(pt_ev hx).2] with s hs
      rw [←hSq _ (A.q.m hs),L.l _ (U.m (A.q.m hs))]
    have hJ:r (V.k y)∈Ioo B.lo B.hi:=B.J_eq ▸ hrm (mem_univ (V.k y))
    exact (B.q.top _ hJ).comp hU
  have hWidth:=GeneralMultibrot.HolomorphicRectangleWidth.noninjective_holomorphic_width A.q.pos B.q.pos Gd Gm h0 h1
  refine ⟨b,rfl,rfl,?_⟩
  rw [A.wid,B.wid]
  exact hWidth


/-- Exact marked SIDE widths (including same-flower nontrivial
returns) using only the actual inner end transports. The two full
half-plane quadrilaterals have the actual transported side intervals. -/
theorem actual_inner_flower_side_monotone_partial {ι:Type*}{Y Y':Set ℂ}{N N':ι→Filter ℂ}
    {P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}(H:Sys Y N P h)(K:Sys Y' N' Q k)
    (I₀:Set ι)(E:∀i∈I₀,EndTransport (P i) (Q i) J (h i) (k i))
    (hfib:∀(i:ι)(hi:i∈I₀) z,z∈S (h i)→∀w∈S (h i),P i z=P i w→(E i hi).T z=(E i hi).T w→z=w)
    (a:Arc P h)(hae:a.e∈I₀)(haf:a.f∈I₀){l u c d:ℝ}(hlu:l<u)(hcd:c<d):
    ∃ b:Arc Q k,b.e=a.e∧b.f=a.f∧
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
  refine ⟨b,rfl,rfl,r,r',rl,rt,W,V₀,F,G,F',G',hF,hK,?_⟩
  let T := se (k a.e) ∘ U.T ∘ sl (h a.e)
  have Td : DifferentiableOn ℂ T upperHP := (se_diff _).differentiableOn.comp
    (U.d.comp (sl_diff _) (sl_maps (H.pos a.e))) (U.m.comp (sl_maps (H.pos a.e)))
  have Tm : MapsTo T upperHP upperHP := (se_maps (K.pos a.e)).comp (U.m.comp (sl_maps (H.pos a.e)))
  refine actual_marked_HP_monotone hF hK Td Tm ?_ ?_
  · rintro z ⟨x,hx,rfl⟩
    exact ⟨f' x,⟨x,hx,rfl⟩,hp_lower_transport (H.pos a.e) (K.pos a.e) U x⟩
  · rintro z ⟨x,hx,rfl⟩
    exact ⟨g' x,⟨x,hx,rfl⟩,hp_far_transport (H.pos a.e) (K.pos a.e) U hfar x⟩



end GeneralMultibrot.CanonicalActualHorizontalWidthMonotonicity
