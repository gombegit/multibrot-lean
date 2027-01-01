/-
Private general-degree Multibrot. First vertical arc in a genuine
marked half-plane diagram (AL 6.2). The proof uses first physical
contact followed by a geodesic to the touched obstacle's ordinary
ideal endpoint. It does not require a continuous landing on a
nonlocally-connected physical boundary or infinite sliding.
-/
module
public import GeneralMultibrot.CanonicalSimultaneousGeodesics

@[expose] public section
open Set Filter Topology Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal

/-- Actual semicircle path in either marked orientation. -/
theorem actual_hp_path_any {a b : ℝ} (hab : a≠b) :
    ∃ γ : Path (a:ℂ) (b:ℂ), (∀ t∈Ioo (0:I) 1,γ t∈hpGeodesic a b) ∧
      γ '' Ioo (0:I) 1=hpGeodesic a b := by
  rcases lt_or_gt_of_ne hab with h|h
  · obtain ⟨γ,_,hm,he⟩ := actual_hp_geodesic_path h
    exact ⟨γ,hm,he⟩
  · obtain ⟨γ,_,hm,he⟩ := actual_hp_geodesic_path h
    rw [hpGeodesic_symm a b]
    have hS : ∀ t∈Ioo (0:I) 1,unitInterval.symm t∈Ioo (0:I) 1 := by
      intro t ht
      change (0:ℝ)<1-(t:ℝ)∧1-(t:ℝ)<1
      have h0 : (0:ℝ)<(t:ℝ) := ht.1
      have h1 : (t:ℝ)<1 := ht.2
      exact ⟨by linarith,by linarith⟩
    refine ⟨γ.symm,fun t ht=>hm _ (hS t ht),?_⟩
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩;exact hm _ (hS t ht)
    · intro hz
      obtain ⟨t,ht,rfl⟩ := (show z∈γ '' Ioo (0:I) 1 by rw [he];exact hz)
      refine ⟨unitInterval.symm t,hS t ht,?_⟩
      simp

def hpSide (a b : ℝ) (z : ℂ) : ℝ := z.im^2+(z.re-a)*(z.re-b)

lemma hpSide_cont (a b : ℝ) : Continuous (hpSide a b) := by unfold hpSide;fun_prop
lemma hpSide_real (a b x : ℝ) : hpSide a b (x:ℂ)=(x-a)*(x-b) := by simp [hpSide]
lemma hpSide_zero_iff {a b : ℝ} {z : ℂ} (hz : z∈upperHP) :
    hpSide a b z=0 ↔ z∈hpGeodesic a b := by
  change z.im^2+(z.re-a)*(z.re-b)=0 ↔ 0<z.im∧z.im^2= -(z.re-a)*(z.re-b)
  exact ⟨fun he=>⟨hz,by linarith⟩,fun he=>by linarith [he.2]⟩

/-- A strict interior collision of two semicircles with no shared first
endpoint forces the first arc's endpoints into opposing sides of the
second semicircle. -/
lemma hp_collision_opposite_sides {x u a b : ℝ}
    (hxu : x≠u) (hab : a<b) (hxa : x≠a) (hxb : x≠b)
    {z : ℂ} (hz : z∈hpGeodesic x u) (hz' : z∈hpGeodesic a b) :
    hpSide a b (x:ℂ)*hpSide a b (u:ℂ)<0 := by
  have hnSame : ¬HPEndsSame x u a b := by
    rintro (⟨he,_⟩|⟨he,_⟩)
    exact hxa he
    exact hxb he
  have hLink : ¬HPNonlinked x u a b :=
    fun hn=>disjoint_left.mp (hpGeodesic_unlinked_any hxu hab.ne hn hnSame) hz hz'
  have aux : ∀ l r : ℝ,l<r→¬HPNonlinked l r a b→
      hpSide a b (l:ℂ)*hpSide a b (r:ℂ)<0 := by
    intro l r h hN
    simp only [HPNonlinked,min_eq_left h.le,max_eq_right h.le,min_eq_left hab.le,max_eq_right hab.le] at hN
    have hN' : (l<a∧a<r∧r<b)∨(a<l∧l<b∧b<r) := by
      by_cases h₁ : l<a∧a<r∧r<b
      · exact Or.inl h₁
      · by_cases h₂ : a<l∧l<b∧b<r
        · exact Or.inr h₂
        · exact False.elim (hN ⟨h₁,h₂⟩)
    rw [hpSide_real,hpSide_real]
    rcases hN' with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
    · exact mul_neg_of_pos_of_neg
        (mul_pos_of_neg_of_neg (sub_neg.mpr h1) (sub_neg.mpr (h1.trans hab)))
        (mul_neg_of_pos_of_neg (sub_pos.mpr h2) (sub_neg.mpr h3))
    · exact mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (sub_pos.mpr h1) (sub_neg.mpr h2))
        (mul_pos (sub_pos.mpr (hab.trans h3)) (sub_pos.mpr h3))
  rcases lt_or_gt_of_ne hxu with h|h
  · exact aux x u h hLink
  · rw [mul_comm]
    apply aux u x h
    intro he
    exact hLink (by simpa [HPNonlinked,min_comm,max_comm] using he)

/-- The continuous semicircle side function changes sign only by a
strict earlier actual collision. -/
lemma hp_path_strict_side_crossing {x y : ℝ} (γ : Path (x:ℂ) (y:ℂ))
    (hγ : ∀ t∈Ioo (0:I) 1,γ t∈upperHP)
    {a b : ℝ} {t : I} (ht : t∈Ioo (0:I) 1)
    (hs : hpSide a b (x:ℂ)*hpSide a b (γ t)<0) :
    ∃ v∈Ioo (0:I) t,γ v∈hpGeodesic a b := by
  let f : I→ℝ := hpSide a b∘γ
  have hf : Continuous f := (hpSide_cont _ _).comp γ.continuous
  have hF : f 0*f t<0 := by dsimp [f];rw [γ.source];exact hs
  have h0 : (0:I)∈Icc (0:I) t := ⟨le_rfl,ht.1.le⟩
  have hT : t∈Icc (0:I) t := ⟨ht.1.le,le_rfl⟩
  have hex : ∃ v∈Icc (0:I) t,f v=0 := by
    rcases mul_neg_iff.mp hF with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact isPreconnected_Icc.intermediate_value hT h0 hf.continuousOn ⟨h2.le,h1.le⟩
    · exact isPreconnected_Icc.intermediate_value h0 hT hf.continuousOn ⟨h1.le,h2.le⟩
  obtain ⟨v,hv,hz⟩ := hex
  have hv0 : 0<v := lt_of_le_of_ne hv.1 (fun he=>by rw [he,hz,zero_mul] at hF;exact lt_irrefl _ hF)
  have hvt : v<t := lt_of_le_of_ne hv.2 (fun he=>by rw [←he,hz,mul_zero] at hF;exact lt_irrefl _ hF)
  exact ⟨v,⟨hv0,hvt⟩,(hpSide_zero_iff (hγ v ⟨hv0,hvt.trans ht.2⟩)).mp hz⟩

/-- An endpoint of one semicircle is on the same open side of any
disjoint semicircle as all interior points of the first. -/
lemma hp_side_same_of_disjoint {u v a b : ℝ} (huv : u≠v)
    (hD : Disjoint (hpGeodesic u v) (hpGeodesic a b))
    (hu : hpSide a b (u:ℂ)≠0) {z : ℂ} (hz : z∈hpGeodesic u v) :
    hpSide a b (u:ℂ)*hpSide a b z>0 := by
  obtain ⟨γ,hγ,he⟩ := actual_hp_path_any huv
  obtain ⟨t,ht,het⟩ := (show z∈γ '' Ioo (0:I) 1 by rw [he];exact hz)
  have hz0 : hpSide a b z≠0 := fun h=>disjoint_left.mp hD hz ((hpSide_zero_iff hz.1).mp h)
  by_contra! h
  have hs : hpSide a b (u:ℂ)*hpSide a b (γ t)<0 := by
    rw [het]
    exact lt_of_le_of_ne h (mul_ne_zero hu hz0)
  obtain ⟨s,hs,hsL⟩ := hp_path_strict_side_crossing γ (fun t ht=>(hγ _ ht).1) ht hs
  exact disjoint_left.mp hD (hγ _ ⟨hs.1,hs.2.trans ht.2⟩) hsL

def hpObstacle (A : Set (ℝ×ℝ)) : Set ℂ := ⋃ p∈A,hpGeodesic p.1 p.2

/-- Close to an unmarked ordinary interval no lifted semicircle whose
endpoints miss that whole interval can enter the small half-disk. -/
lemma hp_obstacle_excludes_small_cap {A : Set (ℝ×ℝ)} {x ε : ℝ} (hε : 0<ε)
    (hOrd : ∀ p∈A,p.1<p.2)
    (hGap : ∀ p∈A,p.1∉Ioo (x-ε) (x+ε) ∧ p.2∉Ioo (x-ε) (x+ε))
    {z : ℂ} (hz : (z.re-x)^2+z.im^2<ε^2) :
    z∉hpObstacle A := by
  rintro he
  obtain ⟨p,hp,hm⟩ := mem_iUnion₂.mp he
  have hz' := hpGeodesic_between (hOrd p hp) hm
  have hRe : x-ε<z.re ∧ z.re<x+ε := by
    constructor
    · by_contra! h
      nlinarith [sq_nonneg z.im,sq_nonneg (z.re-x+ε),mul_nonneg hε.le (show 0≤x-ε-z.re by linarith)]
    · by_contra! h
      nlinarith [sq_nonneg z.im,sq_nonneg (z.re-x-ε),mul_nonneg hε.le (show 0≤z.re-(x+ε) by linarith)]
  have hGap' := hGap p hp
  have ha : p.1≤x-ε := by
    by_contra! h
    exact hGap'.1 ⟨h,hz'.1.trans hRe.2⟩
  have hb : x+ε≤p.2 := by
    by_contra! h
    exact hGap'.2 ⟨hRe.1.trans hz'.2,h⟩
  have hProd : (z.re-(x-ε))*((x+ε)-z.re)≤(z.re-p.1)*(p.2-z.re) :=
    mul_le_mul (by linarith) (by linarith) (by linarith [hRe.2]) (by linarith [hz'.1])
  nlinarith [hm.2]

/-- Actual first-vertical geodesic in a relatively closed nonlinked
lift family, with an obstacle-free ordinary outer neighborhood.
If the original target is blocked, its replacement is an actual
ordinary endpoint of a touched horizontal class. -/
theorem actual_first_vertical_geodesic {A : Set (ℝ×ℝ)} {x y ε : ℝ}
    (hε : 0<ε) (hxy : x≠y)
    (hOrd : ∀ p∈A,p.1<p.2)
    (hGap : ∀ p∈A,p.1∉Ioo (x-ε) (x+ε) ∧ p.2∉Ioo (x-ε) (x+ε))
    (hDis : ∀ p∈A,∀ q∈A,p=q∨Disjoint (hpGeodesic p.1 p.2) (hpGeodesic q.1 q.2))
    (hClosed : ∀ z∈upperHP,z∈closure (hpObstacle A)→z∈hpObstacle A) :
    ∃ u : ℝ,(u=y∨∃ p∈A,u=p.1) ∧ x≠u ∧ Disjoint (hpGeodesic x u) (hpObstacle A) := by
  by_cases hD : Disjoint (hpGeodesic x y) (hpObstacle A)
  · exact ⟨y,Or.inl rfl,hxy,hD⟩
  obtain ⟨γ,hγ,he⟩ := actual_hp_path_any hxy
  obtain ⟨w,hwp,hwA⟩ := not_disjoint_iff.mp hD
  obtain ⟨t,ht,hγt⟩ := (show w∈γ '' Ioo (0:I) 1 by rw [he];exact hwp)
  let E : Set I := {s|s∈Icc (0:I) t∧γ s∈hpObstacle A}
  have hE : E.Nonempty := ⟨t,⟨ht.1.le,le_rfl⟩,hγt.symm ▸ hwA⟩
  have hcomp : IsCompact (closure E) := isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _)
  obtain ⟨s,hs,hmin⟩ := hcomp.exists_isLeast (hE.mono subset_closure)
  have hs' : s∈Icc (0:I) t := closure_minimal (show E⊆Icc (0:I) t from fun _ hz=>hz.1) isClosed_Icc hs
  have hc : γ s∈closure (hpObstacle A) := by
    have hx := mem_closure_image γ.continuous.continuousAt hs
    exact closure_mono (by rintro z ⟨u,hu,rfl⟩;exact hu.2) hx
  have hs0 : s≠0 := by
    intro h0
    rw [h0,γ.source] at hc
    have ht : {z : ℂ|(z.re-x)^2+z.im^2<ε^2}∈𝓝 (x:ℂ) := by
      apply (isOpen_lt (by fun_prop) continuous_const).mem_nhds
      simp [sq_pos_of_pos hε]
    obtain ⟨z,hz,hzA⟩ := mem_closure_iff_nhds.mp hc _ ht
    exact hp_obstacle_excludes_small_cap hε hOrd hGap hz hzA
  have hsi : s∈Ioo (0:I) 1 :=
    ⟨lt_of_le_of_ne hs'.1 (Ne.symm hs0),hs'.2.trans_lt ht.2⟩
  have hsA := hClosed _ (hγ _ hsi).1 hc
  obtain ⟨p,hp,hsP⟩ := mem_iUnion₂.mp hsA
  have hxp : x≠p.1 := by
    intro h; apply (hGap p hp).1; rw [←h]; exact ⟨by linarith,by linarith⟩
  refine ⟨p.1,Or.inr ⟨p,hp,rfl⟩,hxp,?_⟩
  rw [disjoint_left]
  intro z hz hzA
  obtain ⟨q,hq,hzQ⟩ := mem_iUnion₂.mp hzA
  have hxq1 : x≠q.1 := by intro h;apply (hGap q hq).1;rw [←h];exact ⟨by linarith,by linarith⟩
  have hxq2 : x≠q.2 := by intro h;apply (hGap q hq).2;rw [←h];exact ⟨by linarith,by linarith⟩
  have hOpp := hp_collision_opposite_sides hxp (hOrd q hq) hxq1 hxq2 hz hzQ
  have hpq : p≠q := by
    intro e
    rw [e,hpSide_real q.1 q.2 q.1,sub_self,zero_mul,mul_zero] at hOpp
    exact (lt_irrefl _ hOpp)
  have hD' := (hDis p hp q hq).resolve_left hpq
  have hSame := hp_side_same_of_disjoint (hOrd p hp).ne hD'
    (fun e=>by rw [e,mul_zero] at hOpp;exact lt_irrefl _ hOpp) hsP
  have hsOpp : hpSide q.1 q.2 (x:ℂ)*hpSide q.1 q.2 (γ s)<0 := by
    rcases mul_neg_iff.mp hOpp with ⟨h1,h2⟩|⟨h1,h2⟩
    · have h3 : hpSide q.1 q.2 (γ s)<0 := by
        by_contra! h3;exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h2.le h3) hSame
      exact mul_neg_of_pos_of_neg h1 h3
    · have h3 : 0<hpSide q.1 q.2 (γ s) := by
        by_contra! h3;exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos h2.le h3) hSame
      exact mul_neg_of_neg_of_pos h1 h3
  obtain ⟨v,hv,hvQ⟩ := hp_path_strict_side_crossing γ (fun s hs=>(hγ _ hs).1) hsi hsOpp
  have hvA : γ v∈hpObstacle A := mem_iUnion₂.mpr ⟨q,hq,hvQ⟩
  have hvE : v∈E := ⟨⟨hv.1.le,(hv.2.trans_le hs'.2).le⟩,hvA⟩
  exact (not_lt_of_ge (hmin (subset_closure hvE))) hv.2

end GeneralMultibrot.CanonicalIdeal
