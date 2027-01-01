/-
Private general-degree Multibrot.
Actual alternating ideal-boundary crosscuts in a half-plane intersect.
The first crosscut plus its real boundary interval is a genuine Jordan
curve. The real interior endpoint has upper half-cap inside that curve;
the exterior endpoint has a neighborhood outside. Connectedness of the
second actual crosscut gives the intersection. No differentiable or
transverse crossing hypothesis.
-/
module
public import GeneralMultibrot.CanonicalSameEndRectangle
public import GeneralMultibrot.TauCeti.Topology.JordanCurve.Interval
public import GeneralMultibrot.TauCeti.Analysis.Complex.PlaneSeparation.Inside

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval Bornology
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal

lemma simple_halfplane_crosscut_jordan {a b : ℝ} (hab : a<b)
    (α : Path (a:ℂ) (b:ℂ)) (hi : Injective α)
    (hα : ∀ t∈Ioo (0:I) 1,0<(α t).im) :
    ∃ J : Set ℂ, TauCeti.IsJordanCurve J ∧
      J⊆range α∪Complex.ofReal '' Icc a b ∧ Complex.ofReal '' Icc a b⊆J := by
  let g : ℝ→ℂ := fun t=>((b+(t-1)*(a-b):ℝ):ℂ)
  let loop : ℝ→ℂ := fun t=>if t≤1 then α.extend t else g t
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hl : Continuous loop := by
    change Continuous ((Iic (1:ℝ)).piecewise α.extend g)
    refine α.continuous_extend.piecewise ?_ hg
    intro t ht
    have e : t=1 := by simpa using ht
    subst t
    simp [g]
  have hzero : loop 0=(a:ℂ) := by dsimp [loop]; rw [if_pos (by norm_num),α.extend_zero]
  have htwo : loop 2=(a:ℂ) := by dsimp [loop,g]; rw [if_neg (by norm_num)]; push_cast; ring
  have hline (t : ℝ) (ht₁ : 1<t) (ht₂ : t<2) : (g t).re∈Ioo a b := by
    change a<b+(t-1)*(a-b) ∧ b+(t-1)*(a-b)<b
    constructor <;> nlinarith [mul_pos (sub_pos.mpr ht₁) (sub_pos.mpr hab),
      mul_pos (sub_pos.mpr ht₂) (sub_pos.mpr hab)]
  have hcross (s t : ℝ) (hs : s∈Icc 0 1) (ht₁ : 1<t) (ht₂ : t<2) :
      α.extend s≠g t := by
    intro e
    by_cases hs0 : s=0
    · subst s
      rw [α.extend_zero] at e
      have h := hline t ht₁ ht₂
      rw [←e,ofReal_re] at h
      exact (lt_irrefl _) h.1
    · by_cases hs1 : s=1
      · subst s
        rw [α.extend_one] at e
        have h := hline t ht₁ ht₂
        rw [←e,ofReal_re] at h
        exact (lt_irrefl _) h.2
      · let s' : I := ⟨s,hs⟩
        have hs' : s'∈Ioo (0:I) 1 := by
          change 0<s ∧ s<1
          exact ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0),lt_of_le_of_ne hs.2 hs1⟩
        have h := hα s' hs'
        change 0<(α s').im at h
        rw [← α.extend_extends' s'] at h
        change 0<(α.extend s).im at h
        rw [e] at h
        simpa [g] using h
  have hli : InjOn loop (Ico 0 2) := by
    intro s hs t ht e
    by_cases hs1 : s≤1 <;> by_cases ht1 : t≤1
    · rw [show loop s=α.extend s from if_pos hs1,show loop t=α.extend t from if_pos ht1] at e
      let s' : I := ⟨s,hs.1,hs1⟩
      let t' : I := ⟨t,ht.1,ht1⟩
      change α.extend (s':ℝ)=α.extend (t':ℝ) at e
      rw [α.extend_extends' s',α.extend_extends' t'] at e
      exact congrArg Subtype.val (hi e)
    · rw [show loop s=α.extend s from if_pos hs1,show loop t=g t from if_neg ht1] at e
      exact False.elim (hcross s t ⟨hs.1,hs1⟩ (lt_of_not_ge ht1) ht.2 e)
    · rw [show loop s=g s from if_neg hs1,show loop t=α.extend t from if_pos ht1] at e
      exact False.elim (hcross t s ⟨ht.1,ht1⟩ (lt_of_not_ge hs1) hs.2 e.symm)
    · rw [show loop s=g s from if_neg hs1,show loop t=g t from if_neg ht1] at e
      have he := congrArg Complex.re e
      simp only [g,ofReal_re] at he
      have h : (s-t)*(a-b)=0 := by linear_combination he
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hab.ne))
  let J := loop '' Icc 0 2
  have hJ : TauCeti.IsJordanCurve J := TauCeti.isJordanCurve_image_Icc
    (by norm_num) hl.continuousOn (hzero.trans htwo.symm) hli
  refine ⟨J,hJ,?_,?_⟩
  · rintro z ⟨t,ht,rfl⟩
    by_cases ht1 : t≤1
    · exact Or.inl ⟨⟨t,ht.1,ht1⟩,by rw [show loop t=α.extend t from if_pos ht1,α.extend_apply ⟨ht.1,ht1⟩]⟩
    · apply Or.inr
      refine ⟨b+(t-1)*(a-b),⟨?_,?_⟩,?_⟩
      · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hab.le)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge ht1))) (sub_nonneg.mpr hab.le)]
      · rw [show loop t=g t from if_neg ht1]
  · rintro z ⟨s,hs,rfl⟩
    let t := 1+(b-s)/(b-a)
    have hd := sub_pos.mpr hab
    have ht1 : 1≤t := by dsimp [t]; have h := div_nonneg (sub_nonneg.mpr hs.2) hd.le; linarith
    have ht2 : t≤2 := by
      have he : (b-s)/(b-a)≤1 := (div_le_one hd).mpr (by linarith [hs.1])
      dsimp [t]; linarith
    refine ⟨t,⟨zero_le_one.trans ht1,ht2⟩,?_⟩
    by_cases h : t≤1
    · have e : t=1 := le_antisymm h ht1
      have es : s=b := by
        dsimp [t] at e
        have ez : (b-s)/(b-a)=0 := by linarith
        exact (sub_eq_zero.mp ((div_eq_zero_iff.mp ez).resolve_right hd.ne')).symm
      rw [e,es,show loop 1=α.extend 1 from if_pos le_rfl,α.extend_one]
    · rw [show loop t=g t from if_neg h]
      dsimp [g,t]
      congr 1
      field_simp [hd.ne']
      ring

/-- Both crosscuts are actual proper upper-half-plane arcs with finite
real endpoints. If the endpoints alternate, the true arcs intersect in
their interiors. Only the separating first arc must be simple. -/
theorem alternating_halfplane_crosscuts {a b c d : ℝ} (hab : a<b)
    (hac : a<c) (hcb : c<b) (hdab : d∉Icc a b)
    (α : Path (a:ℂ) (b:ℂ)) (β : Path (c:ℂ) (d:ℂ))
    (hi : Injective α) (hα : ∀ t∈Ioo (0:I) 1,0<(α t).im)
    (hβ : ∀ t∈Ioo (0:I) 1,0<(β t).im) :
    ∃ s∈Ioo (0:I) 1,∃ t∈Ioo (0:I) 1,α s=β t := by
  obtain ⟨J,hJ,hJsub,hJseg⟩ := simple_halfplane_crosscut_jordan hab α hi hα
  let D := TauCeti.filledHull J\J
  let O := (TauCeti.filledHull J)ᶜ
  let H : Set ℂ := {z|0≤z.im}
  have hJH : J⊆H := by
    intro z hz
    rcases hJsub hz with ⟨t,rfl⟩|⟨x,hx,rfl⟩
    · by_cases h0 : t=0
      · subst t; rw [α.source]; simp [H]
      · by_cases h1 : t=1
        · subst t; rw [α.target]; simp [H]
        · exact (hα t ⟨lt_of_le_of_ne (unitInterval.nonneg t) (Ne.symm h0),
              lt_of_le_of_ne (unitInterval.le_one t) h1⟩).le
    · simp [H]
  have hHc : IsPreconnected Hᶜ := by
    have e : Hᶜ={z : ℂ|z.im<0} := by ext z; change (¬0≤z.im) ↔ z.im<0; exact not_le
    rw [e]
    exact ((convex_Iio (0:ℝ)).linear_preimage Complex.imLm).isPreconnected
  have hHb : ¬IsBounded Hᶜ := by
    intro hb
    obtain ⟨M,hM⟩ := hb.exists_norm_le
    let z : ℂ := ((-|M|-1:ℝ):ℂ)*Complex.I
    have hz : z∈Hᶜ := by
      change ¬0≤z.im
      dsimp [z]; simp only [Complex.im_ofReal_mul,Complex.I_im,mul_one]
      linarith [abs_nonneg M]
    have he := hM z hz
    dsimp [z] at he
    rw [norm_mul,norm_real,norm_I,mul_one,Real.norm_eq_abs,abs_of_nonpos (by linarith [abs_nonneg M] : -|M|-1≤0)] at he
    linarith [le_abs_self M]
  have hHull : TauCeti.filledHull J⊆H :=
    (TauCeti.filledHull_mono hJH).trans (TauCeti.filledHull_eq_self hHc hHb).le
  have hDo : IsOpen D := hJ.isClosed.isOpen_filledHull_sdiff
  have hOo : IsOpen O := hJ.isClosed.isClosed_filledHull.isOpen_compl
  have hDH : ∀ z∈D,0<z.im := by
    intro z hz
    have hzH : 0≤z.im := hHull hz.1
    by_contra! h
    have hz0 : z.im=0 := le_antisymm h hzH
    obtain ⟨δ,hδ,hδD⟩ := Metric.isOpen_iff.mp hDo z hz
    let w := z-((δ/2:ℝ):ℂ)*Complex.I
    have hw : w∈ball z δ := by
      rw [mem_ball,dist_eq_norm,show w-z=-((δ/2:ℝ):ℂ)*Complex.I by dsimp [w];ring,
        norm_mul,norm_neg,norm_real,Real.norm_of_nonneg (half_pos hδ).le,norm_I,mul_one]
      linarith
    have hW := hHull (hδD hw).1
    change 0≤w.im at hW
    dsimp [w] at hW
    rw [Complex.im_ofReal_mul,Complex.I_im,mul_one,hz0] at hW
    linarith
  have hDO : Disjoint D O := disjoint_left.mpr fun z hz ho=>ho hz.1
  have hOut : Jᶜ⊆D∪O := fun z hz=>by
    by_cases he : z∈TauCeti.filledHull J
    · exact Or.inl ⟨he,hz⟩
    · exact Or.inr he
  have hcJ : (c:ℂ)∈J := hJseg ⟨c,⟨hac.le,hcb.le⟩,rfl⟩
  have hcα : (c:ℂ)∉range α := by
    rintro ⟨s,he⟩
    by_cases hs0 : s=0
    · subst s; rw [α.source] at he
      exact hac.ne (ofReal_injective he)
    · by_cases hs1 : s=1
      · subst s; rw [α.target] at he
        exact hcb.ne ((ofReal_injective he).symm)
      · have h := hα s ⟨lt_of_le_of_ne (unitInterval.nonneg s) (Ne.symm hs0),
          lt_of_le_of_ne (unitInterval.le_one s) hs1⟩
        rw [he,ofReal_im] at h; exact (lt_irrefl _) h
  obtain ⟨δ,hδ,hδα⟩ := Metric.isOpen_iff.mp (isCompact_range α.continuous).isClosed.isOpen_compl _ hcα
  let B : Set ℂ := ball (c:ℂ) δ∩{z|0<z.im}
  have hBc : IsPreconnected B := ((convex_ball _ _).inter
    ((convex_Ioi (0:ℝ)).linear_preimage Complex.imLm)).isPreconnected
  have hBJ : B⊆Jᶜ := by
    intro z hz hzJ
    rcases hJsub hzJ with hα|⟨r,hr,rfl⟩
    · exact hδα hz.1 hα
    · have he : 0<((r:ℝ):ℂ).im := hz.2
      rw [ofReal_im] at he
      exact (lt_irrefl _) he
  have hcD : (c:ℂ)∈frontier D := hJ.frontier_filledHull_sdiff.symm ▸ hcJ
  obtain ⟨z,hzball,hzD⟩ := mem_closure_iff_nhds.mp hcD.1 (ball (c:ℂ) δ) (ball_mem_nhds _ hδ)
  have hBD : B⊆D := hBc.subset_left_of_subset_union hDo hOo hDO (hBJ.trans hOut)
    ⟨z,⟨hzball,hDH z hzD⟩,hzD⟩
  have hdα : (d:ℂ)∉range α := by
    rintro ⟨s,he⟩
    by_cases hs0 : s=0
    · subst s; rw [α.source] at he
      exact hdab ((ofReal_injective he) ▸ (show a∈Icc a b from ⟨le_rfl,hab.le⟩))
    · by_cases hs1 : s=1
      · subst s; rw [α.target] at he
        exact hdab ((ofReal_injective he) ▸ (show b∈Icc a b from ⟨hab.le,le_rfl⟩))
      · have h := hα s ⟨lt_of_le_of_ne (unitInterval.nonneg s) (Ne.symm hs0),
          lt_of_le_of_ne (unitInterval.le_one s) hs1⟩
        rw [he,ofReal_im] at h; exact (lt_irrefl _) h
  have hdJ : (d:ℂ)∉J := fun he=>(hJsub he).elim hdα (fun ⟨r,hr,he'⟩=>hdab (ofReal_injective he' ▸ hr))
  have hdO : (d:ℂ)∈O := by
    intro he
    have h := hDH (d:ℂ) ⟨he,hdJ⟩
    rw [ofReal_im] at h; exact (lt_irrefl _) h
  let L := β '' Ioo (0:I) 1
  have hLc : IsPreconnected L := isPreconnected_Ioo.image _ β.continuous.continuousOn
  have hcL : (c:ℂ)∈closure L := by
    rw [←β.source]
    exact mem_closure_image β.continuous.continuousAt (by rw [closure_Ioo (by norm_num : (0:I)≠1)]; exact ⟨le_rfl,by norm_num⟩)
  obtain ⟨v,hvball,hvL⟩ := mem_closure_iff_nhds.mp hcL (ball (c:ℂ) δ) (ball_mem_nhds _ hδ)
  have hvB : v∈B := by
    refine ⟨hvball,?_⟩
    obtain ⟨t,ht,rfl⟩ := hvL
    exact hβ t ht
  have hdL : (d:ℂ)∈closure L := by
    rw [←β.target]
    exact mem_closure_image β.continuous.continuousAt (by rw [closure_Ioo (by norm_num : (0:I)≠1)]; exact ⟨by norm_num,le_rfl⟩)
  obtain ⟨w,hwO,hwL⟩ := mem_closure_iff_nhds.mp hdL O (hOo.mem_nhds hdO)
  by_contra! hno
  have hLJ : L⊆Jᶜ := by
    rintro z ⟨t,ht,rfl⟩ hz
    rcases hJsub hz with ⟨s,he⟩|⟨r,hr,he⟩
    · have hs : s∈Ioo (0:I) 1 := by
        refine ⟨lt_of_le_of_ne (unitInterval.nonneg s) ?_,lt_of_le_of_ne (unitInterval.le_one s) ?_⟩
        · intro e
          have h := hβ t ht
          rw [←he,←e,α.source,ofReal_im] at h
          exact (lt_irrefl _) h
        · intro e
          have h := hβ t ht
          rw [←he,e,α.target,ofReal_im] at h
          exact (lt_irrefl _) h
      exact hno s hs t ht he
    · have h := hβ t ht
      rw [←he,ofReal_im] at h
      exact (lt_irrefl _) h
  have hLD := hLc.subset_left_of_subset_union hDo hOo hDO (hLJ.trans hOut) ⟨v,hvL,hBD hvB⟩
  exact disjoint_left.mp hDO (hLD hwL) hwO

end GeneralMultibrot.CanonicalIdeal
