/-
Private general-degree Multibrot. AL §5.1.3 for every actual nontrivial
flower class, including return to the same flower. The physical map is
identity near the same enclosing full bush, so actual common-bush pi₁
reflection prevents nontrivial class collapse. Holomorphic width then
compares the exact true transported side marks.
-/
module
public import GeneralMultibrot.CanonicalActualPiOne
public import GeneralMultibrot.CanonicalCrossSurfaceNoncollapse
public import GeneralMultibrot.CanonicalPhysicalMarkedMonotonicity

@[expose] public section
open Set Filter Topology Function Complex Metric Bornology
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open CanonicalQuadCore (S isOpen_S)
open CanonicalFullContinuum
open BoundedUniversalCoverCore (DCov)

/-- The AF end chart is genuinely a covering of the actual domain,
derived from its holomorphic disk-lifting property. -/
theorem AF.actual_cover {X : Set ℂ} {N : Filter ℂ} {P : ℂ→ℂ} {h : ℝ}
    (A : AF X N P h) (hX : IsOpen X) : IsCoveringMap A.maps.restrict := by
  let D : DCov (S h) P X := ⟨A.diff,A.maps,A.deriv_ne,
    fun f fd fm a ha b hb he=>A.lift _ isOpen_ball (convex_ball _ _) f fd fm a ha b hb he⟩
  exact D.isCov (isOpen_S _) hX

/-- An actual common-bush near-identity map transports all marked
covering fibers without identifying distinct lifts over a basepoint. -/
theorem common_bush_end_fibers {ι : Type*} {U V K C O : Set ℂ}
    (hU : IsOpen U) (hUs : IsSimplyConnected U) (hUb : IsBounded U)
    (hV : IsOpen V) (hVs : IsSimplyConnected V) (hVb : IsBounded V)
    (hK : IsCompact K) (hKc : IsPreconnected K) (hKf : IsPreconnected Kᶜ)
    (hKn : K.Nontrivial) (hKU : K⊆U) (hKV : K⊆V) (hC : C⊆K)
    (hCc : IsClosed C)
    (hO : IsOpen O) (hKO : K⊆O) (hOU : O⊆U) (hOV : O⊆V)
    {J : ℂ→ℂ} (Jm : MapsTo J (U\C) (V\C)) (Jc : ContinuousOn J (U\C))
    (Jid : EqOn J id O)
    {N N' : ι→Filter ℂ} {P Q : ι→ℂ→ℂ} {h h' : ι→ℝ}
    (H : Sys (U\C) N P h) (L : Sys (V\C) N' Q h')
    (E : ∀ i,EndTransport (P i) (Q i) J (h i) (h' i)) :
    ∀ i z, z∈S (h i)→∀ w∈S (h i),P i z=P i w→(E i).T z=(E i).T w→z=w := by
  intro i z hz w hw hp ht
  exact actual_end_transport_fiber_injective (H.pos i) (L.pos i) (E i)
    (H.af i).maps ((H.af i).actual_cover (hU.sdiff hCc))
    (L.af i).maps (L.af i).diff.continuousOn Jm Jc
    (actual_common_bush_pi_one_reflection hU hUs hUb hV hVs hVb hK hKc hKf hKn hKU hKV hC
      hO hKO hOU hOV Jm Jc Jid) hz hw hp ht

/-- A common-bush homotopy-reflecting transport cannot collapse any
actual nontrivial flower lift, not even a return to the same flower. -/
theorem target_flower_nontrivial {ι : Type*} {Y Y' : Set ℂ}
    {N N' : ι→Filter ℂ} {P Q : ι→ℂ→ℂ} {h h' : ι→ℝ}
    {J : ℂ→ℂ} (H : Sys Y N P h) (K : Sys Y' N' Q h')
    (E : ∀ i,EndTransport (P i) (Q i) J (h i) (h' i))
    (hfib : ∀ i z,z∈S (h i)→∀ w∈S (h i),P i z=P i w→(E i).T z=(E i).T w→z=w)
    (a : Arc P h) {B B' : ℂ→ℂ}
    (L : Lift (Q a.e) (Q a.f) (h' a.e) (h' a.f) B B')
    (hsquare : ∀ z∈S (h a.e),B ((E a.e).T z)=(E a.f).T (a.T z)) :
    Nt (h' a.e) (h' a.f) B := by
  rcases K.dich L with hN|⟨hef,htrans⟩
  · exact hN
  · exfalso
    rcases a with ⟨e,f,T,T',La,Na⟩
    change e=f at hef
    subst f
    exact actual_no_return_collapse (H.af e) (K.pos e) (E e) La Na hsquare (hfib e) htrans

/-- Exact two-end far marking for every actual nontrivial source flower
class under a fiber-injective end transport. -/
theorem actual_any_flower_far_transport {ι : Type*} {Y Y' : Set ℂ}
    {N N' : ι→Filter ℂ} {P Q : ι→ℂ→ℂ} {h h' : ι→ℝ}
    {J : ℂ→ℂ} (H : Sys Y N P h) (K : Sys Y' N' Q h')
    (E : ∀ i,EndTransport (P i) (Q i) J (h i) (h' i))
    (hfib : ∀ i z,z∈S (h i)→∀ w∈S (h i),P i z=P i w→(E i).T z=(E i).T w→z=w)
    (a : Arc P h) :
    ∃ b : Arc Q h', b.e=a.e ∧ b.f=a.f ∧
      ∃ r r' : ℝ→ℝ, Continuous r ∧ Continuous r' ∧ StrictAnti r ∧ StrictAnti r' ∧
        (∀ x : ℝ,Tendsto a.T' (𝓝[S (h a.f)] (x:ℂ)) (𝓝[S (h a.e)] ((r x:ℂ)+h a.e*I))) ∧
        (∀ x : ℝ,Tendsto b.T' (𝓝[S (h' a.f)] (x:ℂ)) (𝓝[S (h' a.e)] ((r' x:ℂ)+h' a.e*I))) ∧
        ∀ x : ℝ,Tendsto (E a.e).T (𝓝[S (h a.e)] ((r x:ℂ)+h a.e*I))
          (𝓝 ((r' ((E a.f).k x):ℂ)+h' a.e*I)) := by
  obtain ⟨B,B',L,hs,hs'⟩ := actual_two_end_lift_square H K E a
  have hN := target_flower_nontrivial H K E hfib a L hs
  let b : Arc Q h' := ⟨a.e,a.f,B,B',L,hN⟩
  obtain ⟨r,rc,ra,rm,rl,rl'⟩ := actual_far_boundary_both H a
  obtain ⟨r',rc',ra',rm',rt⟩ := actual_far_boundary K b
  refine ⟨b,rfl,rfl,r,r',rc,rc',ra,ra',rl,rt,fun x=>?_⟩
  have hX : Tendsto ((E a.f).T ∘ a.T) (𝓝[S (h a.e)] ((r x:ℂ)+h a.e*I))
      (𝓝[S (h' a.f)] ((E a.f).k x:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨((E a.f).low x).comp (rl' x),
      eventually_mem_nhdsWithin.mono fun _ hz=>(E a.f).m (a.L.m hz)⟩
  have he := ((rt ((E a.f).k x)).mono_right nhdsWithin_le_nhds).comp hX
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  change B' ((E a.f).T (a.T z))=(E a.e).T z
  rw [←hs' _ (a.L.m hz),a.L.l z hz]

theorem actual_any_flower_side_monotone {ι : Type*} {Y Y' : Set ℂ}
    {N N' : ι→Filter ℂ} {P Q : ι→ℂ→ℂ} {h h' : ι→ℝ}
    {J : ℂ→ℂ} (H : Sys Y N P h) (K : Sys Y' N' Q h')
    (E : ∀ i,EndTransport (P i) (Q i) J (h i) (h' i))
    (hfib : ∀ i z,z∈S (h i)→∀ w∈S (h i),P i z=P i w→(E i).T z=(E i).T w→z=w)
    (a : Arc P h) {l u c d : ℝ} (hlu : l<u) (hcd : c<d) :
    ∃ b : Arc Q h', b.e=a.e ∧ b.f=a.f ∧
      ∃ r r' : ℝ→ℝ,
        (∀ x : ℝ,Tendsto a.T' (𝓝[S (h a.f)] (x:ℂ)) (𝓝[S (h a.e)] ((r x:ℂ)+h a.e*I))) ∧
        (∀ x : ℝ,Tendsto b.T' (𝓝[S (h' a.f)] (x:ℂ)) (𝓝[S (h' a.e)] ((r' x:ℂ)+h' a.e*I))) ∧
        ∃ W V F G F' G',
          FullMarkedHPRectangle W (lowerMark (h a.e) '' Ioo l u) (farMark (h a.e) r '' Ioo c d) F G ∧
          FullMarkedHPRectangle V ((lowerMark (h' a.e)∘(E a.e).k) '' Ioo l u)
            ((farMark (h' a.e) r'∘(E a.f).k) '' Ioo c d) F' G' ∧ W≤V := by
  obtain ⟨b,be,bf,r,r',rc,rc',ra,ra',rl,rl',hfar⟩ := actual_any_flower_far_transport H K E hfib a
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
