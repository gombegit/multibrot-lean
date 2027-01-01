/-
Private general-degree Multibrot. Genuine real Möbius deck transformations
of an actual canonical universal cover, with exact transport of each
ordinary marked ideal point. An ordinary mark is obtained from a marked
end's own lower line by the true conformal cover transition. Its deck
translates remain finite ordinary points; no choice of generic endpoint
at infinity is needed.
-/
module
public import GeneralMultibrot.CanonicalHPGeodesics
public import GeneralMultibrot.CanonicalCrossSurfaceFarMarking

@[expose] public section
open Set Filter Topology Function Complex
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open CanonicalQuadCore (S)
open CanonicalStripAutomorphism (convex_S)

/-- Genuine HP deck between any two physical-cover fiber points. Its
Möbius coefficients are real and determinant one by the actual checked
strip-cover automorphism, not an assumed group representation. -/
theorem actual_hp_deck_between {Y : Set ℂ} {N : Filter ℂ} {P : ℂ→ℂ} {h : ℝ}
    (A : AF Y N P h) {z w : ℂ} (hz : z∈upperHP) (hw : w∈upperHP)
    (he : P (sl h z)=P (sl h w)) :
    ∃ T T' : ℂ→ℂ,∃ a b c d : ℝ,
      Lift P P h h T T' ∧ Mob h h T a b c d ∧
      (∀ u∈upperHP,realMobius a b c d u=se h (T (sl h u))) ∧
      realMobius a b c d z=w ∧
      (∀ u∈upperHP,P (sl h (realMobius a b c d u))=P (sl h u)) ∧
      (∀ u∈upperHP,realMobius a b c d u=u→∀ v∈upperHP,realMobius a b c d v=v) := by
  obtain ⟨T,T',L,h0⟩ := A.exists_lift A (sl_maps A.h_pos hz) (sl_maps A.h_pos hw) he
  obtain ⟨a,b,c,d,M⟩ := exists_mob A.h_pos A.h_pos L
  have hcd : c≠0 ∨ d≠0 := by by_contra! H;rcases H with ⟨hc,hd⟩;have hd0:=M.det;simp [hc,hd] at hd0
  have hM : ∀ u∈upperHP,realMobius a b c d u=se h (T (sl h u)) := by
    intro u hu
    have e := M.eq _ (sl_maps A.h_pos hu)
    change se h (T (sl h u))*((c:ℂ)*se h (sl h u)+d)=(a:ℂ)*se h (sl h u)+b at e
    rw [se_sl A.h_pos hu] at e
    change ((a:ℂ)*u+b)/((c:ℂ)*u+d)=se h (T (sl h u))
    exact (div_eq_iff (realMobius_den hcd hu)).mpr e.symm
  refine ⟨T,T',a,b,c,d,L,M,hM,?_,?_,?_⟩
  · rw [hM z hz,h0,se_sl A.h_pos hw]
  · intro u hu
    rw [hM u hu,sl_se A.h_pos (L.m (sl_maps A.h_pos hu)),L.c _ (sl_maps A.h_pos hu)]
  · intro u hu hfix v hv
    have hx : T (sl h u)=sl h u := by
      rw [hM u hu] at hfix
      rw [←sl_se A.h_pos (L.m (sl_maps A.h_pos hu)),hfix]
    have hid : ∀ x∈S h,T x=x := A.uniq (convex_S h).isPreconnected L.d.continuousOn
      continuousOn_id L.m L.c (sl_maps A.h_pos hu) hx
    rw [hM v hv,hid _ (sl_maps A.h_pos hv),se_sl A.h_pos hv]

/-- An arbitrary actual ordinary end-point transported into another
marked cover has a finite nonzero real coordinate in the upper
half-plane. The statement includes a full approach limit from the
source end's own strip. -/
theorem actual_ordinary_HP_point_finite {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h)
    {e f : ι} {T T' : ℂ→ℂ} (L : Lift (P e) (P f) (h e) (h f) T T')
    (x : ℝ) :
    ∃ u : ℝ,u≠0 ∧
      Tendsto (se (h f)∘T) (𝓝[S (h e)] (x:ℂ)) (𝓝 (u:ℂ)) := by
  rcases H.dich L with hN|⟨hef,n,hn⟩
  · obtain ⟨a,b,c,d,C⟩ := H.cf L.symm (hN.symm L (H.pos f))
    obtain ⟨v,hv,hlim⟩ := C.lim_low L.symm x
    have he := (se_diff (h f)).continuous.continuousAt.tendsto.comp hlim
    change Tendsto (se (h f)∘T) _ (𝓝 (se (h f) ((v:ℂ)+h f*I))) at he
    rw [se,exp_up (H.pos f)] at he
    exact ⟨-Real.exp (π*v/h f),neg_ne_zero.mpr (Real.exp_pos _).ne',he⟩
  · have hT : Tendsto T (𝓝[S (h e)] (x:ℂ)) (𝓝 ((x+(n:ℝ)):ℂ)) := by
      have h : Tendsto (fun z : ℂ=>z+n) (𝓝[S (h e)] (x:ℂ)) (𝓝 ((x:ℂ)+n)) :=
        ((by fun_prop : Continuous (fun z : ℂ=>z+n)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      exact (by push_cast;exact h.congr' (eventually_mem_nhdsWithin.mono fun z hz=>(hn z hz).symm))
    have he := (se_diff (h f)).continuous.continuousAt.tendsto.comp hT
    change Tendsto (se (h f)∘T) _ (𝓝 (se (h f) ((x+(n:ℝ)):ℂ))) at he
    rw [show se (h f) ((x+(n:ℝ)):ℂ)=((Real.exp (π*(x+(n:ℝ))/h f):ℝ):ℂ) by
      unfold se
      push_cast; rfl] at he
    exact ⟨Real.exp (π*(x+(n:ℝ))/h f),(Real.exp_pos _).ne',he⟩

/-- The actual ordinary ideal point used in a marked side class, given
by its genuine cover transition from an ordinary lower line. -/
structure HPOrdinaryPoint {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ}
    {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h) (base : ι) (x : ℝ) where
  e : ι
  T : ℂ→ℂ
  T' : ℂ→ℂ
  L : Lift (P e) (P base) (h e) (h base) T T'
  mark : ℝ
  nz : x≠0
  lim : Tendsto (se (h base)∘T) (𝓝[S (h e)] (mark:ℂ)) (𝓝 (x:ℂ))

/-- A true ordinary ideal point transported by any actual real Möbius
deck remains finite. In particular, the pole of this deck cannot be the
chosen marked ordinary point. The finite image follows from the actual
composed cover transition, not an arbitrary endpoint convention. -/
theorem actual_ordinary_HP_deck_mark {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ}
    (H : Sys Y N P h) {base : ι} {x : ℝ} (m : HPOrdinaryPoint H base x)
    {T T' : ℂ→ℂ} (L : Lift (P base) (P base) (h base) (h base) T T')
    {a b c d : ℝ} (M : Mob (h base) (h base) T a b c d) :
    c*x+d≠0 ∧ Nonempty (HPOrdinaryPoint H base ((a*x+b)/(c*x+d))) := by
  obtain ⟨u,hu,hlim⟩ := actual_ordinary_HP_point_finite H (m.L.trans L) m.mark
  let H₀ := 𝓝[S (h m.e)] (m.mark:ℂ)
  let f : ℂ→ℂ := se (h base)∘m.T
  let g : ℂ→ℂ := se (h base)∘T∘m.T
  have hf : Tendsto f H₀ (𝓝 (x:ℂ)) := m.lim
  have hg : Tendsto g H₀ (𝓝 (u:ℂ)) := hlim
  have he : Tendsto (fun z=>g z*(c*f z+d)) H₀ (𝓝 ((u:ℂ)*(c*x+d))) :=
    hg.mul ((hf.const_mul _).add_const _)
  have he' : Tendsto (fun z=>a*f z+b) H₀ (𝓝 ((a:ℂ)*x+b)) :=
    (hf.const_mul _).add_const _
  have eEq : (fun z=>g z*(c*f z+d))=ᶠ[H₀](fun z=>a*f z+b) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact M.eq _ (m.L.m hz)
  letI := real_neBot (h m.e) (H.pos _) m.mark
  have eLim := tendsto_nhds_unique (he.congr' eEq) he'
  have hn : c*x+d≠0 := by
    intro e0
    have hcx : (c:ℂ)*x+d=0 := by exact_mod_cast e0
    rw [hcx,mul_zero] at eLim
    have hax : a*x+b=0 := by exact_mod_cast eLim.symm
    have hd := M.det
    have e : (1:ℝ)=0 := calc
      1=a*d-b*c := hd.symm
      _=a*(c*x+d)-c*(a*x+b) := by ring
      _=0 := by rw [e0,hax];ring
    exact one_ne_zero e
  have hui : u=(a*x+b)/(c*x+d) := by
    have heR := congrArg Complex.re eLim
    push_cast at heR
    simp at heR
    exact (eq_div_iff hn).mpr heR
  refine ⟨hn,⟨m.e,T∘m.T,m.T'∘T',m.L.trans L,m.mark,hui ▸ hu,?_⟩⟩
  rw [←hui]
  exact hlim

end GeneralMultibrot.CanonicalIdeal
