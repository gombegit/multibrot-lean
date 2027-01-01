/-
Private general-degree Multibrot. Genuine simultaneous proper simple
representatives of finite nonlinked chosen ideal classes. Deck maps
are obtained from actual cover fibers; Möbius geodesic transport,
ordinary mark freeness and swapping obstruction exclude even
self-overlap. Actual endpoint neighborhoods are retained without LC.
The exact nonlink / distinct-class condition is expressed for the
chosen ordinary points and all actual deck transforms.
-/
module
public import GeneralMultibrot.CanonicalOrdinaryDeckFree

@[expose] public section
open Set Filter Topology Function Complex unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal

def HPNonlinked (a b c d : ℝ) : Prop :=
  let l:=min a b; let u:=max a b; let l':=min c d; let u':=max c d
  ¬(l<l'∧l'<u∧u<u') ∧ ¬(l'<l∧l<u'∧u'<u)

def HPEndsSame (a b c d : ℝ) : Prop := (a=c∧b=d) ∨ (a=d∧b=c)

lemma hpGeodesic_unlinked_any {a b c d : ℝ} (hab : a≠b) (hcd : c≠d)
    (hN : HPNonlinked a b c d) (he : ¬HPEndsSame a b c d) :
    Disjoint (hpGeodesic a b) (hpGeodesic c d) := by
  have e₁ : hpGeodesic a b=hpGeodesic (min a b) (max a b) := by
    rcases le_total a b with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,hpGeodesic_symm]
  have e₂ : hpGeodesic c d=hpGeodesic (min c d) (max c d) := by
    rcases le_total c d with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,hpGeodesic_symm]
  rw [e₁,e₂]
  have h₁ : min a b<max a b := min_lt_max.2 hab
  have h₂ : min c d<max c d := min_lt_max.2 hcd
  have hneq : min a b≠min c d ∨ max a b≠max c d := by
    by_contra! h
    rcases le_total a b with ha|ha <;> rcases le_total c d with hc|hc
    · simp [min_eq_left ha,max_eq_right ha,min_eq_left hc,max_eq_right hc] at h
      exact he (Or.inl h)
    · simp [min_eq_left ha,max_eq_right ha,min_eq_right hc,max_eq_left hc] at h
      exact he (Or.inr h)
    · simp [min_eq_right ha,max_eq_left ha,min_eq_left hc,max_eq_right hc] at h
      exact he (Or.inr ⟨h.2,h.1⟩)
    · simp [min_eq_right ha,max_eq_left ha,min_eq_right hc,max_eq_left hc] at h
      exact he (Or.inl ⟨h.2,h.1⟩)
  exact hpGeodesic_unlinked_disjoint h₁ h₂ hneq hN.1 hN.2

/-- A real Möbius transformation interchanging the two actual finite
geodesic endpoints fixes an interior point of that geodesic. -/
theorem actual_hp_geodesic_swap_fixed {A B C D a b : ℝ}
    (hdet : 0<A*D-B*C) (hab : a<b) (ha : C*a+D≠0) (hb : C*b+D≠0)
    (hfa : (A*a+B)/(C*a+D)=b) (hfb : (A*b+B)/(C*b+D)=a) :
    ∃ z∈upperHP,realMobius A B C D z=z := by
  let M := realMobius A B C D
  obtain ⟨γ,_,hm,_⟩ := actual_hp_geodesic_path hab
  have hcd : C≠0 ∨ D≠0 := by by_contra! he;obtain ⟨hC,hD⟩ := he;simp [hC,hD] at hdet
  have hden : ∀ t : I,(C:ℂ)*(γ t)+D≠0 := by
    intro t
    by_cases h0 : t=0
    · rw [h0,γ.source]
      exact_mod_cast ha
    by_cases h1 : t=1
    · rw [h1,γ.target]
      exact_mod_cast hb
    exact realMobius_den hcd (hm t ⟨lt_of_le_of_ne (unitInterval.nonneg t) (Ne.symm h0),
      lt_of_le_of_ne (unitInterval.le_one t) h1⟩).1
  let f : I→ℝ := fun t=>(M (γ t)).re-(γ t).re
  have hfc : Continuous f := by
    dsimp [f,M,realMobius]
    have hcont : Continuous (fun t : I=>((A:ℂ)*γ t+B)/((C:ℂ)*γ t+D)) :=
      ((continuous_const.mul γ.continuous).add continuous_const).div
        ((continuous_const.mul γ.continuous).add continuous_const) hden
    exact (continuous_re.comp hcont).sub (continuous_re.comp γ.continuous)
  have ea : M (a:ℂ)=(b:ℂ) := by dsimp [M,realMobius];exact_mod_cast hfa
  have eb : M (b:ℂ)=(a:ℂ) := by dsimp [M,realMobius];exact_mod_cast hfb
  have h0 : 0<f 0 := by change 0<(M (γ 0)).re-(γ 0).re;rw [γ.source,ea];simp;linarith
  have h1 : f 1<0 := by change (M (γ 1)).re-(γ 1).re<0;rw [γ.target,eb];simp;linarith
  obtain ⟨t,_,ht⟩ := isPreconnected_univ.intermediate_value (mem_univ (1:I)) (mem_univ (0:I))
    hfc.continuousOn ⟨h1.le,h0.le⟩
  have ht0 : t≠0 := fun e=>by rw [e] at ht;exact h0.ne' ht
  have ht1 : t≠1 := fun e=>by rw [e] at ht;exact h1.ne ht
  let z := γ t
  have hz : z∈hpGeodesic a b := hm _ ⟨lt_of_le_of_ne (unitInterval.nonneg t) (Ne.symm ht0),
    lt_of_le_of_ne (unitInterval.le_one t) ht1⟩
  have hMz := actual_realMobius_geodesic hdet ha hb hz
  rw [hfa,hfb,hpGeodesic_symm b a] at hMz
  have hRe : (M z).re=z.re := sub_eq_zero.mp ht
  have hIm : (M z).im=z.im := by
    have hEq := hMz.2
    change (M z).im^2= -((M z).re-a)*((M z).re-b) at hEq
    rw [hRe,←hz.2] at hEq
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hEq).resolve_right (by
      intro h;linarith [hMz.1,hz.1])
  exact ⟨z,hz.1,Complex.ext hRe hIm⟩

/-- An ordinary marked HP point has the exact required physical end
neighborhoods under every interior approach to that point. -/
theorem HPOrdinaryPoint.physical_approach {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ} {H : Sys Y N P h}
    {base : ι} {x : ℝ} (m : HPOrdinaryPoint H base x)
    {O : Set ℂ} (hO : O∈N m.e) :
    ∀ᶠ z in 𝓝[upperHP] (x:ℂ),P base (sl (h base) z)∈O := by
  obtain ⟨ε,hε,hLow⟩ := (H.af m.e).low O hO
  have h := (continuous_im.continuousAt.tendsto.comp
    (m.inverse_limit.mono_right nhdsWithin_le_nhds)).eventually_lt_const
      (show (m.mark:ℂ).im<ε by simpa using hε)
  filter_upwards [self_mem_nhdsWithin,h] with z hz hzi
  have hzS := sl_maps (H.pos base) hz
  have he := hLow _ (m.L.m' hzS) hzi
  rw [m.L.symm.c _ hzS] at he
  exact he

structure PickedHPArc {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ}
    (H : Sys Y N P h) (base : ι) where
  a : ℝ
  b : ℝ
  ord : a<b
  left : HPOrdinaryPoint H base a
  right : HPOrdinaryPoint H base b

/-- Actual simultaneous geodesic representatives. The hypotheses are the
exact nonlink and distinct-class conditions for the chosen ordinary
marked points under every genuine deck lift. They will follow from
wide nonlinked marked side classes and equivariant selection of one
point per marked side. Here the disjoint simple physical realizations
are derived, including absence of any self-overlap. -/
theorem actual_simultaneous_geodesic_representatives {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h) (base : ι)
    {κ : Type*} (R : κ→PickedHPArc H base)
    (hNon : ∀ i j (T T' : ℂ→ℂ) (L : Lift (P base) (P base) (h base) (h base) T T')
      (a b c d : ℝ), Mob (h base) (h base) T a b c d→
      HPNonlinked ((a*(R i).a+b)/(c*(R i).a+d)) ((a*(R i).b+b)/(c*(R i).b+d)) (R j).a (R j).b)
    (hDistinct : ∀ i j, i≠j→∀ (T T' : ℂ→ℂ) (L : Lift (P base) (P base) (h base) (h base) T T')
      (a b c d : ℝ), Mob (h base) (h base) T a b c d→
      ¬HPEndsSame ((a*(R i).a+b)/(c*(R i).a+d)) ((a*(R i).b+b)/(c*(R i).b+d)) (R j).a (R j).b) :
    (∀ i,InjOn (P base∘sl (h base)) (hpGeodesic (R i).a (R i).b)) ∧
    Pairwise (fun i j=>Disjoint
      ((P base∘sl (h base)) '' hpGeodesic (R i).a (R i).b)
      ((P base∘sl (h base)) '' hpGeodesic (R j).a (R j).b)) := by
  have lift_collision : ∀ i j (z w : ℂ),z∈hpGeodesic (R i).a (R i).b→w∈hpGeodesic (R j).a (R j).b→
      P base (sl (h base) z)=P base (sl (h base) w)→i=j∧z=w := by
    intro i j z w hz hw he
    obtain ⟨T,T',a,b,c,d,L,M,hM,hh,hPres,hFree⟩ :=
      actual_hp_deck_between (H.af base) (show z∈upperHP from hz.1) (show w∈upperHP from hw.1) he
    obtain ⟨ha,_⟩ := actual_ordinary_HP_deck_mark H (R i).left L M
    obtain ⟨hb,_⟩ := actual_ordinary_HP_deck_mark H (R i).right L M
    let a' := (a*(R i).a+b)/(c*(R i).a+d)
    let b' := (a*(R i).b+b)/(c*(R i).b+d)
    have hdet : 0<a*d-b*c := by rw [M.det];norm_num
    have he' : w∈hpGeodesic a' b' := by rw [←hh];exact actual_realMobius_geodesic hdet ha hb hz
    have hneq : a'≠b' := by
      intro e
      dsimp [a',b'] at e
      have ee := (div_eq_div_iff ha hb).mp e
      have eq : (R i).a=(R i).b := by
        have hd := M.det
        linear_combination ee-((R i).a-(R i).b)*hd
      exact (R i).ord.ne eq
    have hSame : HPEndsSame a' b' (R j).a (R j).b := by
      by_contra hn
      exact (disjoint_left.mp (hpGeodesic_unlinked_any hneq (R j).ord.ne
        (hNon i j T T' L a b c d M) hn)) he' hw
    have hij : i=j := by by_contra hn;exact hDistinct i j hn T T' L a b c d M hSame
    subst j
    refine ⟨rfl,?_⟩
    rcases hSame with ⟨hA,hB⟩|⟨hA,hB⟩
    · have hid := actual_HP_deck_fix_ordinary H (R i).left L M hA
      exact (hid z hz.1).symm.trans hh
    · obtain ⟨v,hv,hfix⟩ := actual_hp_geodesic_swap_fixed hdet (R i).ord ha hb hA hB
      exact (hFree v hv hfix z hz.1).symm.trans hh
  refine ⟨fun i z hz w hw he=>(lift_collision i i z w hz hw he).2,?_⟩
  intro i j hij
  rw [disjoint_left]
  rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
  exact hij (lift_collision i j z w hz hw he.symm).1

end GeneralMultibrot.CanonicalIdeal
