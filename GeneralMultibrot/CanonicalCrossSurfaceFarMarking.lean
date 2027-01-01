/-
Private general-degree Multibrot. Exact cross-surface compatibility of
the two marked low-end lifts with a single actual canonical flower lift.
This transfers both ideal side markings of AL §5.1.3, not just independent
endpoint labels or arbitrary deck choices. Distinct flower ends guarantee
the target lift is nontrivial. Same-hole peripheral classes use the one
ordinary lift; nontrivial return to the same flower additionally needs
noncollapse of that homotopy class.
-/
module
public import GeneralMultibrot.CanonicalOrdinaryLiftTransfer
public import GeneralMultibrot.CanonicalArcBoundaryMark

@[expose] public section
open Set Filter Topology Function Complex
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open CanonicalQuadCore (S isOpen_S)
open CanonicalStripAutomorphism (convex_S)
open CanonicalFullContinuum

structure EndTransport (P Q J : ℂ→ℂ) (h h' : ℝ) where
  T : ℂ→ℂ
  k : ℝ→ℝ
  d : DifferentiableOn ℂ T (S h)
  m : MapsTo T (S h) (S h')
  c : ∀ z∈S h,Q (T z)=J (P z)
  per : ∀ z∈S h,T (z+1)=T z+1
  kc : Continuous k
  km : StrictMono k
  ks : Surjective k
  kp : ∀ x,k (x+1)=k x+1
  low : ∀ x : ℝ,Tendsto T (𝓝[S h] (x:ℂ)) (𝓝 (k x:ℂ))

/-- Genuine two marked end lifts exist for an actual same-hole map that
is the identity near the physical continuum. -/
theorem actual_end_transport {A Y Y' : Set ℂ} {φ θ P Q J : ℂ→ℂ} {h h' : ℝ}
    (E : ExteriorPair A φ θ) (hY : Y⊆Aᶜ) (hY' : Y'⊆Aᶜ)
    (U : CanonicalDeckStrip.UniversalEnd Y (𝓝ˢ A) θ P h)
    (U' : CanonicalDeckStrip.UniversalEnd Y' (𝓝ˢ A) θ Q h')
    (Jd : DifferentiableOn ℂ J Y) (Jm : MapsTo J Y Y')
    {O : Set ℂ} (hO : O∈𝓝ˢ A) (Jid : ∀ z∈O∩Y,J z=z) :
    Nonempty (EndTransport P Q J h h') := by
  obtain ⟨T,Td,Tm,Tp,Tper,b,b',k,kc,km,ks,_,kp,klow,_,_⟩ :=
    actual_ordinary_marked_lift E hY hY' U U' Jd Jm hO Jid
  exact ⟨⟨T,k,Td,Tm,Tp,Tper,kc,km,ks,kp,klow⟩⟩

/-- The actual marked lift normalizations at two ends determine one
target flower lift, and the square commutes identically on the entire
universal strips. Its deck choice is pinned at an actual point. -/
theorem actual_two_end_lift_square {ι : Type*} {Y Y' : Set ℂ}
    {N N' : ι→Filter ℂ} {P Q : ι→ℂ→ℂ} {h h' : ι→ℝ}
    {J : ℂ→ℂ} (H : Sys Y N P h) (K : Sys Y' N' Q h')
    (E : ∀ i,EndTransport (P i) (Q i) J (h i) (h' i))
    (a : Arc P h) :
    ∃ B B',Lift (Q a.e) (Q a.f) (h' a.e) (h' a.f) B B' ∧
      (∀ z∈S (h a.e),B ((E a.e).T z)=(E a.f).T (a.T z)) ∧
      ∀ w∈S (h a.f),(E a.e).T (a.T' w)=B' ((E a.f).T w) := by
  let z₀ : ℂ := (h a.e/2:ℝ)*I
  have hz₀ : z₀∈S (h a.e) := by
    change 0<z₀.im ∧ z₀.im<h a.e
    simp [z₀,H.pos]
  let w₀ := a.T z₀
  have hw₀ : w₀∈S (h a.f) := a.L.m hz₀
  have e : Q a.e ((E a.e).T z₀)=Q a.f ((E a.f).T w₀) := by
    rw [(E a.e).c _ hz₀,(E a.f).c _ hw₀]
    exact congrArg J (a.L.c z₀ hz₀).symm
  obtain ⟨B,B',L,h0⟩ := (K.af a.e).exists_lift (K.af a.f)
    ((E a.e).m hz₀) ((E a.f).m hw₀) e
  have hSquare : ∀ z∈S (h a.e),B ((E a.e).T z)=(E a.f).T (a.T z) := by
    exact (K.af a.f).uniq (convex_S _).isPreconnected
      (L.d.continuousOn.comp (E a.e).d.continuousOn (E a.e).m)
      ((E a.f).d.continuousOn.comp a.L.d.continuousOn a.L.m)
      (L.m.comp (E a.e).m)
      (fun z hz=>by rw [L.c _ ((E a.e).m hz),(E a.e).c _ hz,(E a.f).c _ (a.L.m hz),a.L.c z hz])
      hz₀ h0
  refine ⟨B,B',L,hSquare,fun w hw=>?_⟩
  have he := hSquare _ (a.L.m' hw)
  rw [a.L.r w hw] at he
  have h := congrArg B' he
  rwa [L.l _ ((E a.e).m (a.L.m' hw))] at h

lemma real_neBot (h : ℝ) (hh : 0<h) (x : ℝ) : (𝓝[S h] (x:ℂ)).NeBot := by
  let f : ℝ→ℂ := fun t=>(x:ℂ)+t*I
  have hf : Tendsto f (𝓝[>] (0:ℝ)) (𝓝[S h] (x:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [f] using ((by fun_prop : Continuous f).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hh] with t ht
      exact ⟨by simpa [f] using ht.1,by simpa [f] using ht.2⟩
  exact hf.neBot

/-- At an actual marked far end, the conformal flower transition has
both inverse and forward full interior limits; the latter equals the
specified original ordinary coordinate, not an unspecified real limit. -/
theorem actual_far_boundary_both {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ}
    {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h) (a : Arc P h) :
    ∃ r : ℝ→ℝ, Continuous r ∧ StrictAnti r ∧ MapsTo r univ a.J ∧
      (∀ x : ℝ,Tendsto a.T' (𝓝[S (h a.f)] (x:ℂ)) (𝓝[S (h a.e)] ((r x:ℂ)+h a.e*I))) ∧
      ∀ x : ℝ,Tendsto a.T (𝓝[S (h a.e)] ((r x:ℂ)+h a.e*I)) (𝓝[S (h a.f)] (x:ℂ)) := by
  obtain ⟨r,rc,ra,rm,rl⟩ := actual_far_boundary H a
  obtain ⟨a₀,b₀,c₀,d₀,C⟩ := H.cf a.L a.N
  refine ⟨r,rc,ra,rm,rl,fun x=>?_⟩
  obtain ⟨y,hy⟩ := C.lim_up a.L.m (rm (mem_univ x))
  have hf := hy.comp (rl x)
  have h' : Tendsto (a.T∘a.T') (𝓝[S (h a.f)] (x:ℂ)) (𝓝 (x:ℂ)) := by
    refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (a.L.r z hz).symm
  letI := real_neBot (h a.f) (H.pos _) x
  have he : (y:ℂ)=(x:ℂ) := tendsto_nhds_unique hf h'
  rw [he] at hy
  exact tendsto_nhdsWithin_iff.mpr ⟨hy,eventually_mem_nhdsWithin.mono fun _ hz=>a.L.m hz⟩

/-- The genuine source far-side mark transfers under the single global
lift to the exact target far-side mark. This closes the two-end ideal
comparison, including the real deck phase. Distinct physical flower ends
ensure nontriviality without any injectivity of the inclusion itself. -/
theorem actual_far_end_transport {ι : Type*} {Y Y' : Set ℂ}
    {N N' : ι→Filter ℂ} {P Q : ι→ℂ→ℂ} {h h' : ι→ℝ}
    {J : ℂ→ℂ} (H : Sys Y N P h) (K : Sys Y' N' Q h')
    (E : ∀ i,EndTransport (P i) (Q i) J (h i) (h' i))
    (a : Arc P h) (hef : a.e≠a.f) :
    ∃ b : Arc Q h', b.e=a.e ∧ b.f=a.f ∧
      ∃ r r' : ℝ→ℝ, Continuous r ∧ Continuous r' ∧ StrictAnti r ∧ StrictAnti r' ∧
        (∀ x : ℝ,Tendsto a.T' (𝓝[S (h a.f)] (x:ℂ)) (𝓝[S (h a.e)] ((r x:ℂ)+h a.e*I))) ∧
        (∀ x : ℝ,Tendsto b.T' (𝓝[S (h' a.f)] (x:ℂ)) (𝓝[S (h' a.e)] ((r' x:ℂ)+h' a.e*I))) ∧
        ∀ x : ℝ,Tendsto (E a.e).T (𝓝[S (h a.e)] ((r x:ℂ)+h a.e*I))
          (𝓝 ((r' ((E a.f).k x):ℂ)+h' a.e*I)) := by
  obtain ⟨B,B',L,hs,hs'⟩ := actual_two_end_lift_square H K E a
  have hN : Nt (h' a.e) (h' a.f) B := (K.dich L).resolve_right (fun h=>hef h.1)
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

end GeneralMultibrot.CanonicalIdeal
