/-
Private general-degree Multibrot. Concrete hyperbolic upper-half-plane
geodesics, exact ideal endpoint order, noncrossing for nested/disjoint
endpoint pairs, and equivariance under actual real Möbius maps. This is
the geometric core behind simultaneous unlinked class representations
in AL §4.1. No appeal to an unformalized hyperbolic triangle theorem.
-/
module
public import GeneralMultibrot.CanonicalAlternatingCrosscuts

@[expose] public section
open Set Filter Topology Function Complex unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal

def hpGeodesic (a b : ℝ) : Set ℂ :=
  {z|0<z.im ∧ z.im^2= -(z.re-a)*(z.re-b)}

lemma hpGeodesic_symm (a b : ℝ) : hpGeodesic a b=hpGeodesic b a := by
  ext z
  change (0<z.im∧z.im^2= -(z.re-a)*(z.re-b)) ↔
    (0<z.im∧z.im^2= -(z.re-b)*(z.re-a))
  rw [show -(z.re-a)*(z.re-b)= -(z.re-b)*(z.re-a) by ring]

lemma hpGeodesic_between {a b : ℝ} (hab : a<b) {z : ℂ}
    (hz : z∈hpGeodesic a b) : z.re∈Ioo a b := by
  have hp : 0<z.im^2 := sq_pos_of_pos hz.1
  constructor
  · by_contra! h
    have he : -(z.re-a)*(z.re-b)≤0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith [hz.2]
  · by_contra! h
    have he : -(z.re-a)*(z.re-b)≤0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith [hz.2]

/-- The exact genuine geodesic is a simple proper upper-half-plane arc
with the prescribed two finite distinct real endpoints. -/
theorem actual_hp_geodesic_path {a b : ℝ} (hab : a<b) :
    ∃ γ : Path (a:ℂ) (b:ℂ),Injective γ ∧
      (∀ t∈Ioo (0:I) 1,γ t∈hpGeodesic a b) ∧
      γ '' Ioo (0:I) 1=hpGeodesic a b := by
  let x : I→ℝ := fun t=>a+(b-a)*(t:ℝ)
  let f : I→ℂ := fun t=>(x t:ℂ)+(Real.sqrt ((x t-a)*(b-x t)):ℂ)*Complex.I
  have fc : Continuous f := by dsimp [f,x];fun_prop
  let γ : Path (a:ℂ) (b:ℂ) := ⟨⟨f,fc⟩,by simp [f,x],by
    simp [f,x]⟩
  have hRe : ∀ t,(γ t).re=x t := by intro t;simp [γ,f]
  have hIm : ∀ t,(γ t).im=Real.sqrt ((x t-a)*(b-x t)) := by intro t;simp [γ,f]
  have hx (t : I) (ht : t∈Ioo (0:I) 1) : x t∈Ioo a b := by
    have h0 : 0<(t:ℝ) := ht.1
    have h1 : (t:ℝ)<1 := ht.2
    dsimp [x]
    constructor <;> nlinarith [mul_pos (sub_pos.mpr hab) h0,mul_pos (sub_pos.mpr hab) (sub_pos.mpr h1)]
  have hmem : ∀ t∈Ioo (0:I) 1,γ t∈hpGeodesic a b := by
    intro t ht
    have ht' := hx t ht
    have hp := mul_pos (sub_pos.mpr ht'.1) (sub_pos.mpr ht'.2)
    refine ⟨?_,?_⟩
    · rw [hIm];exact Real.sqrt_pos.mpr hp
    · rw [hIm,hRe,Real.sq_sqrt hp.le]
      ring
  have hi : Injective γ := by
    intro t s he
    have h := congrArg Complex.re he
    rw [hRe,hRe] at h
    dsimp [x] at h
    apply Subtype.ext
    exact mul_left_cancel₀ (sub_pos.mpr hab).ne' (add_left_cancel h)
  refine ⟨γ,hi,hmem,subset_antisymm (image_subset_iff.mpr hmem) ?_⟩
  intro z hz
  have hz' := hpGeodesic_between hab hz
  let t := (z.re-a)/(b-a)
  have ht : t∈Ioo (0:ℝ) 1 := ⟨div_pos (sub_pos.mpr hz'.1) (sub_pos.mpr hab),
    (div_lt_one (sub_pos.mpr hab)).mpr (by linarith [hz'.2])⟩
  let u : I := ⟨t,ht.1.le,ht.2.le⟩
  have hu : u∈Ioo (0:I) 1 := ht
  refine ⟨u,hu,?_⟩
  have hxu : x u=z.re := by
    dsimp [x,u,t]
    field_simp
    ring
  apply Complex.ext
  · rw [hRe,hxu]
  · rw [hIm,hxu]
    apply (Real.sqrt_eq_iff_eq_sq (by nlinarith [hz.2]) hz.1.le).mpr
    linarith [hz.2]

/-- Nested geodesic endpoint intervals yield disjoint open arcs unless
the two endpoints agree. In the interior the height of the enclosing
circle is strictly larger than the height of the enclosed circle. -/
theorem hpGeodesic_nested_disjoint {a b c d : ℝ} (hac : a≤c)
    (hcd : c<d) (hdb : d≤b) (hneq : a<c ∨ d<b) :
    Disjoint (hpGeodesic a b) (hpGeodesic c d) := by
  rw [disjoint_left]
  intro z hz hw
  have hab := hac.trans_lt (hcd.trans_le hdb)
  have hzb := hpGeodesic_between hcd hw
  have h1 : 0<z.re-c := sub_pos.mpr hzb.1
  have h2 : 0<d-z.re := sub_pos.mpr hzb.2
  have h3 : z.re-c≤z.re-a := by linarith
  have h4 : d-z.re≤b-z.re := by linarith
  have hlt : (z.re-c)*(d-z.re)<(z.re-a)*(b-z.re) := by
    rcases hneq with h|h
    · exact (mul_lt_mul_of_pos_right (by linarith) h2).trans_le
        (mul_le_mul_of_nonneg_left h4 (h1.le.trans h3))
    · exact (mul_lt_mul_of_pos_left (by linarith) h1).trans_le
        (mul_le_mul_of_nonneg_right h3 (h2.le.trans h4))
  nlinarith [hz.2,hw.2]

lemma hpGeodesic_separated_disjoint {a b c d : ℝ} (hab : a<b) (hbc : b≤c) (hcd : c<d) :
    Disjoint (hpGeodesic a b) (hpGeodesic c d) := by
  rw [disjoint_left]
  intro z hz hw
  have h1 := hpGeodesic_between hab hz
  have h2 := hpGeodesic_between hcd hw
  linarith [h1.2,h2.1]

/-- Concrete exact noncrossing of any two distinct noninterlaced ordered
endpoint pairs, including one common endpoint. -/
theorem hpGeodesic_unlinked_disjoint {a b c d : ℝ} (hab : a<b) (hcd : c<d)
    (hdiff : a≠c ∨ b≠d)
    (hNon1 : ¬(a<c∧c<b∧b<d)) (hNon2 : ¬(c<a∧a<d∧d<b)) :
    Disjoint (hpGeodesic a b) (hpGeodesic c d) := by
  by_cases hbc : b≤c
  · exact hpGeodesic_separated_disjoint hab hbc hcd
  by_cases hda : d≤a
  · exact (hpGeodesic_separated_disjoint hcd hda hab).symm
  rcases le_total a c with h|h
  · by_cases h' : d≤b
    · exact hpGeodesic_nested_disjoint h hcd h'
        (hdiff.elim (fun e=>Or.inl (lt_of_le_of_ne h e)) (fun e=>Or.inr (lt_of_le_of_ne h' e.symm)))
    · have he : a=c := by
        by_contra hn
        exact hNon1 ⟨lt_of_le_of_ne h hn,lt_of_not_ge hbc,lt_of_not_ge h'⟩
      exact (hpGeodesic_nested_disjoint he.symm.le hab (lt_of_not_ge h').le
        (Or.inr (lt_of_not_ge h'))).symm
  · by_cases h' : b≤d
    · exact (hpGeodesic_nested_disjoint h hab h'
        (hdiff.elim (fun e=>Or.inl (lt_of_le_of_ne h e.symm)) (fun e=>Or.inr (lt_of_le_of_ne h' e)))).symm
    · have he : c=a := by
        by_contra hn
        exact hNon2 ⟨lt_of_le_of_ne h hn,lt_of_not_ge hda,lt_of_not_ge h'⟩
      exact hpGeodesic_nested_disjoint he.symm.le hcd (lt_of_not_ge h').le
        (Or.inr (lt_of_not_ge h'))

/-- Exact cross-ratio characterization of the orthogonal circle. -/
lemma hpGeodesic_iff_crossRatio {a b : ℝ} {z : ℂ} (hz : z∈upperHP) :
    z∈hpGeodesic a b ↔ ((z-(a:ℂ))/(z-(b:ℂ))).re=0 := by
  have hb : z-(b:ℂ)≠0 := fun h=>by
    have hh := congrArg Complex.im h
    simp at hh
    exact (ne_of_gt hz) hh
  have hden : normSq (z-(b:ℂ))≠0 := (normSq_pos.mpr hb).ne'
  rw [Complex.div_re,← add_div,div_eq_zero_iff]
  simp only [sub_re,sub_im,ofReal_re,ofReal_im,sub_zero]
  change (0<z.im∧z.im^2= -(z.re-a)*(z.re-b)) ↔
    (z.re-a)*(z.re-b)+z.im*z.im=0 ∨ normSq (z-(b:ℂ))=0
  rw [or_iff_left hden]
  exact ⟨fun h=>by nlinarith [h.2],fun h=>⟨hz,by nlinarith⟩⟩

def realMobius (A B C D : ℝ) (z : ℂ) : ℂ := ((A:ℂ)*z+B)/((C:ℂ)*z+D)

lemma realMobius_den {C D : ℝ} (hcd : C≠0 ∨ D≠0) {z : ℂ} (hz : z∈upperHP) :
    (C:ℂ)*z+D≠0 := by
  intro he
  have him := congrArg Complex.im he
  simp only [add_im,im_ofReal_mul,ofReal_im,add_zero] at him
  have hc : C=0 := (mul_eq_zero.mp him).resolve_right (ne_of_gt hz)
  rw [hc,ofReal_zero,zero_mul,zero_add] at he
  exact hcd.elim (fun h=>h hc) (fun h=>h (ofReal_eq_zero.mp he))

lemma realMobius_maps {A B C D : ℝ} (hdet : 0<A*D-B*C) :
    MapsTo (realMobius A B C D) upperHP upperHP := by
  intro z hz
  have hcd : C≠0 ∨ D≠0 := by
    by_contra! h
    rcases h with ⟨hC,hD⟩
    simp [hC,hD] at hdet
  have hD := normSq_pos.mpr (realMobius_den hcd hz)
  change 0<(realMobius A B C D z).im
  rw [realMobius,div_im]
  simp only [add_re,add_im,re_ofReal_mul,im_ofReal_mul,ofReal_re,ofReal_im,add_zero]
  rw [←sub_div,show A*z.im*(C*z.re+D)-(A*z.re+B)*(C*z.im)=(A*D-B*C)*z.im by ring]
  exact div_pos (mul_pos hdet hz) hD

lemma realMobius_diff_eq (A B C D : ℝ) {z w : ℂ}
    (hz : (C:ℂ)*z+D≠0) (hw : (C:ℂ)*w+D≠0) :
    realMobius A B C D z-realMobius A B C D w=
      (((A:ℂ)*D-B*C)*(z-w))/(((C:ℂ)*z+D)*((C:ℂ)*w+D)) := by
  dsimp [realMobius]
  apply mul_right_cancel₀ (mul_ne_zero hz hw)
  rw [sub_mul,show ((A:ℂ)*z+B)/((C:ℂ)*z+D)*(((C:ℂ)*z+D)*((C:ℂ)*w+D))=
    ((A:ℂ)*z+B)*((C:ℂ)*w+D) by rw [←mul_assoc,div_mul_cancel₀ _ hz],
    show ((A:ℂ)*w+B)/((C:ℂ)*w+D)*(((C:ℂ)*z+D)*((C:ℂ)*w+D))=
      ((A:ℂ)*w+B)*((C:ℂ)*z+D) by rw [mul_comm ((C:ℂ)*z+D),←mul_assoc,div_mul_cancel₀ _ hw],
      div_mul_cancel₀ _ (mul_ne_zero hz hw)]
  ring

/-- Geodesics equivariant under the actual orientation-preserving
Möbius maps used by the universal-cover deck transformations.
The finite endpoint restriction means the chosen ordinary marks are
not the pole; their images are the exact real marked endpoints. -/
theorem actual_realMobius_geodesic {A B C D a b : ℝ}
    (hdet : 0<A*D-B*C) (ha : C*a+D≠0) (hb : C*b+D≠0)
    {z : ℂ} (hz : z∈hpGeodesic a b) :
    realMobius A B C D z∈hpGeodesic ((A*a+B)/(C*a+D)) ((A*b+B)/(C*b+D)) := by
  let M := realMobius A B C D
  have hzH : z∈upperHP := hz.1
  have hMz : M z∈upperHP := realMobius_maps hdet hzH
  have hcd : C≠0 ∨ D≠0 := by by_contra! he;obtain ⟨hC,hD⟩:=he;simp [hC,hD] at hdet
  have hdz := realMobius_den hcd hzH
  have hda : (C:ℂ)*(a:ℂ)+D≠0 := by exact_mod_cast ha
  have hdb : (C:ℂ)*(b:ℂ)+D≠0 := by exact_mod_cast hb
  have hMa : M (a:ℂ)=((A*a+B)/(C*a+D):ℝ) := by dsimp [M,realMobius];push_cast;rfl
  have hMb : M (b:ℂ)=((A*b+B)/(C*b+D):ℝ) := by dsimp [M,realMobius];push_cast;rfl
  have hδ : (A:ℂ)*D-B*C≠0 := by exact_mod_cast hdet.ne'
  have hzb : z-(b:ℂ)≠0 := fun e=>by
    have he := congrArg Complex.im e
    simp at he
    exact (ne_of_gt hzH) he
  have eA := realMobius_diff_eq A B C D hdz hda
  have eB := realMobius_diff_eq A B C D hdz hdb
  change M z-M (a:ℂ)=_ at eA
  change M z-M (b:ℂ)=_ at eB
  have hcr : (M z-M (a:ℂ))/(M z-M (b:ℂ))=
      (((C*b+D)/(C*a+D):ℝ):ℂ)*((z-(a:ℂ))/(z-(b:ℂ))) := by
    rw [eA,eB]
    push_cast
    field_simp [hdz,hda,hdb,hδ,hzb]
  apply (hpGeodesic_iff_crossRatio hMz).mpr
  rw [←hMa,←hMb,hcr,Complex.re_ofReal_mul,(hpGeodesic_iff_crossRatio hzH).mp hz,mul_zero]

end GeneralMultibrot.CanonicalIdeal
