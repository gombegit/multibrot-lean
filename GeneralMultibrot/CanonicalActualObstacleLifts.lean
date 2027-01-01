/-
Private general-degree Multibrot. All lifts of finite actual simple
horizontal HP geodesics, with genuine deck transformations, have exact
physical preimage, relative closedness, and disjoint-or-identical
members. Only actual geometric compactness and marked end filters
are used; no discretization of the boundary continuum.
-/
module
public import GeneralMultibrot.CanonicalOrdinarySideClass
public import GeneralMultibrot.CanonicalFirstVertical

@[expose] public section
open Set Filter Topology Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open CanonicalQuadCore (S)
open CanonicalStripAutomorphism (convex_S)

structure HPDeck (P : ℂ→ℂ) (h : ℝ) where
  T : ℂ→ℂ
  T' : ℂ→ℂ
  L : Lift P P h h T T'
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  M : Mob h h T a b c d

namespace HPDeck
variable {P : ℂ→ℂ} {h : ℝ} (D : HPDeck P h)
def map : ℂ→ℂ := realMobius D.a D.b D.c D.d
def phase (x : ℝ) : ℝ := (D.a*x+D.b)/(D.c*x+D.d)

lemma det_pos : 0<D.a*D.d-D.b*D.c := by rw [D.M.det];norm_num
lemma cd_ne : D.c≠0∨D.d≠0 := by
  by_contra! hn
  obtain ⟨hc,hd⟩ := hn
  have e := D.M.det
  simp [hc,hd] at e
lemma maps : MapsTo D.map upperHP upperHP := realMobius_maps D.det_pos
lemma map_eq (hh : 0<h) {z : ℂ} (hz : z∈upperHP) :
    D.map z=se h (D.T (sl h z)) := by
  have e := D.M.eq _ (sl_maps hh hz)
  change se h (D.T (sl h z))*((D.c:ℂ)*se h (sl h z)+D.d)=
    (D.a:ℂ)*se h (sl h z)+D.b at e
  rw [se_sl hh hz] at e
  exact (div_eq_iff (realMobius_den D.cd_ne hz)).mpr e.symm

lemma preserves (hh : 0<h) {z : ℂ} (hz : z∈upperHP) :
    P (sl h (D.map z))=P (sl h z) := by
  rw [D.map_eq hh hz,sl_se hh (D.L.m (sl_maps hh hz)),D.L.c _ (sl_maps hh hz)]

lemma phase_ne {x y : ℝ} (hxy : x≠y) (hx : D.c*x+D.d≠0) (hy : D.c*y+D.d≠0) :
    D.phase x≠D.phase y := by
  intro he
  unfold phase at he
  have e := (div_eq_div_iff hx hy).mp he
  have det := D.M.det
  exact hxy (by linear_combination e-(x-y)*det)

lemma map_geodesic {x y : ℝ} (hxy : x<y) (hx : D.c*x+D.d≠0) (hy : D.c*y+D.d≠0) :
    D.map '' hpGeodesic x y=hpGeodesic (D.phase x) (D.phase y) := by
  apply Subset.antisymm
  · exact image_subset_iff.mpr (fun _ hz=>actual_realMobius_geodesic D.det_pos hx hy hz)
  · intro w hw
    obtain ⟨γ,hγ,himg⟩ := actual_hp_path_any hxy.ne
    have hden : ∀ t : I,(D.c:ℂ)*γ t+D.d≠0 := by
      intro t
      by_cases h0 : t=0
      · rw [h0,γ.source];exact_mod_cast hx
      by_cases h1 : t=1
      · rw [h1,γ.target];exact_mod_cast hy
      exact realMobius_den D.cd_ne (hγ _ ⟨lt_of_le_of_ne (unitInterval.nonneg t) (Ne.symm h0),
        lt_of_le_of_ne (unitInterval.le_one t) h1⟩).1
    have hcont : Continuous (D.map∘γ) := by
      change Continuous (fun t : I=>((D.a:ℂ)*γ t+D.b)/((D.c:ℂ)*γ t+D.d))
      exact ((continuous_const.mul γ.continuous).add continuous_const).div
        ((continuous_const.mul γ.continuous).add continuous_const) hden
    have hstart : D.map (x:ℂ)=(D.phase x:ℂ) := by unfold map realMobius phase;push_cast;rfl
    have hend : D.map (y:ℂ)=(D.phase y:ℂ) := by unfold map realMobius phase;push_cast;rfl
    let f : I→ℝ := fun t=>(D.map (γ t)).re
    have hf : Continuous f := continuous_re.comp hcont
    have hf0 : f 0=D.phase x := by simp [f,γ.source,hstart]
    have hf1 : f 1=D.phase y := by simp [f,γ.target,hend]
    have hsep := D.phase_ne hxy.ne hx hy
    have ht : ∃ t : I,f t=w.re ∧ t∈Ioo (0:I) 1 := by
      rcases lt_or_gt_of_ne hsep with h|h
      · have hW := hpGeodesic_between h hw
        obtain ⟨t,_,ht⟩ := isPreconnected_univ.intermediate_value (mem_univ (0:I)) (mem_univ (1:I))
          hf.continuousOn (by rw [hf0,hf1];exact ⟨hW.1.le,hW.2.le⟩)
        refine ⟨t,ht,lt_of_le_of_ne (unitInterval.nonneg t) (fun e=>?_),lt_of_le_of_ne (unitInterval.le_one t) (fun e=>?_)⟩
        · rw [←e,hf0] at ht;exact hW.1.ne ht
        · rw [e,hf1] at ht;exact hW.2.ne ht.symm
      · rw [hpGeodesic_symm] at hw
        have hW := hpGeodesic_between h hw
        obtain ⟨t,_,ht⟩ := isPreconnected_univ.intermediate_value (mem_univ (1:I)) (mem_univ (0:I))
          hf.continuousOn (by rw [hf0,hf1];exact ⟨hW.1.le,hW.2.le⟩)
        refine ⟨t,ht,lt_of_le_of_ne (unitInterval.nonneg t) (fun e=>?_),lt_of_le_of_ne (unitInterval.le_one t) (fun e=>?_)⟩
        · rw [←e,hf0] at ht;exact hW.2.ne ht.symm
        · rw [e,hf1] at ht;exact hW.1.ne ht
    obtain ⟨t,ht,hTi⟩ := ht
    have hMz := actual_realMobius_geodesic D.det_pos hx hy (hγ _ hTi)
    refine ⟨γ t,hγ _ hTi,Complex.ext ht ?_⟩
    have hSq := hMz.2
    change (D.map (γ t)).im^2= -((D.map (γ t)).re-D.phase x)*((D.map (γ t)).re-D.phase y) at hSq
    change (D.map (γ t)).re=w.re at ht
    -- If the endpoints were reversed above, the original membership
    -- of w is still in the original geodesic.
    rw [ht,←hw.2] at hSq
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hSq).resolve_right (by
      intro e
      have h1 : 0<(D.map (γ t)).im := hMz.1
      have h2 : 0<w.im := hw.1
      linarith)

noncomputable def markPoint {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ}
    {Q : ι→ℂ→ℂ} {hh : ι→ℝ} {H : Sys Y N Q hh} {base : ι} {x : ℝ}
    (m : HPOrdinaryPoint H base x) (Dk : HPDeck (Q base) (hh base)) :
    HPOrdinaryPoint H base (Dk.phase x) := by
  have hx : hpEndMark H m.L m.mark=x := hpEndMark_unique H m.L _ _ m.lim
  have e := hpEndMark_deck_eq H m.L Dk.L Dk.M m.mark
  have he : hpEndMark H (m.L.trans Dk.L) m.mark=Dk.phase x := by rw [e.2,hx];rfl
  let q := hpEndOrdinaryPoint H (m.L.trans Dk.L) m.mark
  refine ⟨m.e,Dk.T∘m.T,m.T'∘Dk.T',m.L.trans Dk.L,m.mark,?_,?_⟩
  · rw [←he];exact q.nz
  · rw [←he];exact q.lim

lemma phase_den {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ}
    {Q : ι→ℂ→ℂ} {hh : ι→ℝ} {H : Sys Y N Q hh} {base : ι} {x : ℝ}
    (m : HPOrdinaryPoint H base x) (Dk : HPDeck (Q base) (hh base)) :
    Dk.c*x+Dk.d≠0 := (actual_ordinary_HP_deck_mark H m Dk.L Dk.M).1

end HPDeck

lemma hpGeo_re_image {a b : ℝ} (hab : a<b) : Complex.re '' hpGeodesic a b=Ioo a b := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩;exact hpGeodesic_between hab hz
  intro x hx
  let z := (x:ℂ)+(Real.sqrt ((x-a)*(b-x)):ℂ)*Complex.I
  have hp : 0<(x-a)*(b-x) := mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  refine ⟨z,?_,by simp [z]⟩
  change 0<z.im∧z.im^2= -(z.re-a)*(z.re-b)
  constructor
  · simpa [z] using Real.sqrt_pos.mpr hp
  · simp [z,Real.sq_sqrt hp.le]
    ring

/-- Same projected simple geodesic and a common physical fiber point
force equality of the two actual lifts, using cover-lift uniqueness. -/
theorem actual_lifted_geodesics_disjoint_or_equal {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h) {base : ι}
    {κ : Type*} (R : κ→PickedHPArc H base)
    (hInj : ∀ i,InjOn (P base∘sl (h base)) (hpGeodesic (R i).a (R i).b))
    (hDis : Pairwise (fun i j=>Disjoint ((P base∘sl (h base)) '' hpGeodesic (R i).a (R i).b)
      ((P base∘sl (h base)) '' hpGeodesic (R j).a (R j).b)))
    (i j : κ) (D E : HPDeck (P base) (h base)) :
    D.map '' hpGeodesic (R i).a (R i).b=E.map ''hpGeodesic (R j).a (R j).b ∨
    Disjoint (D.map '' hpGeodesic (R i).a (R i).b) (E.map ''hpGeodesic (R j).a (R j).b) := by
  by_cases hDisj : Disjoint (D.map '' hpGeodesic (R i).a (R i).b) (E.map ''hpGeodesic (R j).a (R j).b)
  · exact Or.inr hDisj
  obtain ⟨z,⟨u,hu,huz⟩,⟨v,hv,hvz⟩⟩ := not_disjoint_iff.mp hDisj
  have huv : P base (sl (h base) u)=P base (sl (h base) v) := by
    rw [←D.preserves (H.pos base) hu.1,←E.preserves (H.pos base) hv.1,huz,hvz]
  have e : i=j := by
    by_contra hne
    exact disjoint_left.mp (hDis hne) ⟨u,hu,rfl⟩ ⟨v,hv,huv.symm⟩
  subst j
  have huv' := hInj _ hu hv huv
  subst v
  have hDT : D.T (sl (h base) u)=E.T (sl (h base) u) := by
    have he : D.map u=E.map u := huz.trans hvz.symm
    rw [D.map_eq (H.pos base) hu.1,E.map_eq (H.pos base) hu.1] at he
    simpa [sl_se (H.pos base) (D.L.m (sl_maps (H.pos base) hu.1)),sl_se (H.pos base) (E.L.m (sl_maps (H.pos base) hu.1))]
      using congrArg (sl (h base)) he
  have hDE : ∀ z∈S (h base),D.T z=E.T z := (H.af base).uniq
    (convex_S _).isPreconnected D.L.d.continuousOn E.L.d.continuousOn D.L.m
    (fun _ hz=>(D.L.c _ hz).trans (E.L.c _ hz).symm) (sl_maps (H.pos base) hu.1) hDT
  have he : EqOn D.map E.map (hpGeodesic (R i).a (R i).b) := fun z hz=>by
    rw [D.map_eq (H.pos base) hz.1,E.map_eq (H.pos base) hz.1,hDE _ (sl_maps (H.pos base) hz.1)]
  exact Or.inl (he.image_eq)

end GeneralMultibrot.CanonicalIdeal
