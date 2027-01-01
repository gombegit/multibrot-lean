/-
Private general-degree Multibrot. Two genuinely landed, disjoint
physical access arms whose outer portions are true radial rays form
a proper embedded line. This is the geometric bridge for finite
ordinary cusp access counting: near their common landing the arms
may be completely nonradial, and no LC is assumed.
-/
module
public import GeneralMultibrot.CanonicalOccupiedAccessSides

@[expose] public section
open Set Filter Topology Metric Function Complex Bornology
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.PrimitiveHullInversion (stripExp stripExp_norm)

structure FarAccessArm (K : Set ℂ) (φ θ : ℂ→ℂ) (p : ℂ) (H r : ℝ) where
  f : ℝ→ℂ
  cont : Continuous f
  zero : f 0=p
  out : ∀ t>0,f t∈Kᶜ
  inj : InjOn f (Ici 0)
  phase : ℂ
  dir : Tendsto (θ∘f) (𝓝[>] 0) (𝓝 phase)
  near : ∀ t∈Ioo 0 H,‖θ (f t)‖<Real.exp H
  far : ∀ t≥H,f t=φ (stripExp (t,r))

/-- Concatenating negative and positive arms gives a proper closed
embedding; the exact outward radial continuation supplies properness. -/
theorem actual_access_pair_line {K : Set ℂ} {φ θ : ℂ→ℂ} (E : ExteriorPair K φ θ)
    {p : ℂ} (hp : p∈K) {H r s : ℝ} (hH : 0<H)
    (A : FarAccessArm K φ θ p H r) (B : FarAccessArm K φ θ p H s)
    (hDis : Disjoint (A.f '' Ioi 0) (B.f '' Ioi 0)) :
    ∃ L : ℝ→ℂ,IsClosedEmbedding L ∧ L 0=p ∧
      (∀ t<0,L t=A.f (-t)) ∧ (∀ t>0,L t=B.f t) ∧
      (∀ {t : ℝ},t≠0→L t∈Kᶜ) ∧
      Tendsto (θ ∘ (L ∘ (fun t : ℝ=>-t))) (𝓝[>] 0) (𝓝 A.phase) ∧
      Tendsto (θ ∘ L) (𝓝[>] 0) (𝓝 B.phase) := by
  let L : ℝ→ℂ := fun t=>if t≤0 then A.f (-t) else B.f t
  have hL0 : L 0=p := by simp [L,A.zero]
  have hLc : Continuous L := by
    refine ((A.cont.comp continuous_neg).piecewise (s:=Iic (0:ℝ)) ?_ B.cont)
    intro t ht
    have he : t=0 := by simpa using ht
    subst t
    simp [A.zero,B.zero]
  have hLn : ∀ t<0,L t=A.f (-t) := fun t ht=>by simp [L,ht.le]
  have hLp : ∀ t>0,L t=B.f t := fun t ht=>by simp [L,ht,not_le_of_gt ht]
  have hLK {t : ℝ} (ht : t≠0) : L t∈Kᶜ := by
    rcases lt_or_gt_of_ne ht with h|h
    · rw [hLn t h];exact A.out _ (neg_pos.mpr h)
    · rw [hLp t h];exact B.out _ h
  have hLi : Injective L := by
    intro x y he
    by_cases hx : x=0
    · subst x
      by_contra hy
      exact hLK (fun h=>hy h.symm) (by rw [←he,hL0];exact hp)
    by_cases hy : y=0
    · subst y
      exact False.elim (hLK hx (by rw [he,hL0];exact hp))
    rcases lt_or_gt_of_ne hx with hx'|hx'
    · rcases lt_or_gt_of_ne hy with hy'|hy'
      · rw [hLn x hx',hLn y hy'] at he
        exact neg_injective (A.inj (neg_pos.mpr hx').le (neg_pos.mpr hy').le he)
      · exact False.elim (disjoint_left.mp hDis
          ⟨-x,neg_pos.mpr hx',(hLn x hx').symm⟩ ⟨y,hy',(hLp y hy').symm.trans he.symm⟩)
    · rcases lt_or_gt_of_ne hy with hy'|hy'
      · exact False.elim (disjoint_left.mp hDis
          ⟨-y,neg_pos.mpr hy',(hLn y hy').symm⟩ ⟨x,hx',(hLp x hx').symm.trans he⟩)
      · rw [hLp x hx',hLp y hy'] at he
        exact B.inj hx'.le hy'.le he
  have hFar {u a : ℝ} (D : FarAccessArm K φ θ p H a) (hu : H≤u) :
      ‖θ (D.f u)‖=Real.exp u := by
    have he : stripExp (u,a)∈exterior := by
      change 1<‖stripExp (u,a)‖
      rw [stripExp_norm]
      exact Real.one_lt_exp_iff.mpr (hH.trans_le hu)
    rw [D.far u hu,E.left _ he,stripExp_norm]
  have hProper : IsProperMap L := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hLc,?_⟩
    intro T hT
    obtain ⟨R,hR⟩ := hT.isBounded.exists_norm_le
    obtain ⟨M,hM⟩ := E.theta_bdd (R+1)
    apply isCompact_iff_isClosed_bounded.mpr
    refine ⟨hT.isClosed.preimage hLc,isBounded_iff_forall_norm_le.mpr ⟨max H M,?_⟩⟩
    intro t ht
    rw [Real.norm_eq_abs]
    by_cases h : |t|<H
    · exact h.le.trans (le_max_left _ _)
    have ht0 : t≠0 := by intro he;subst t;simp [hH] at h
    have he := hM (L t) (hLK ht0) (by linarith [hR _ ht])
    have hExp : ‖θ (L t)‖=Real.exp |t| := by
      rcases lt_or_gt_of_ne ht0 with hn|hp
      · rw [hLn _ hn,abs_of_neg hn]
        apply hFar A
        rw [←abs_of_neg hn]
        exact le_of_not_gt h
      · rw [hLp _ hp,abs_of_pos hp]
        apply hFar B
        rw [←abs_of_pos hp]
        exact le_of_not_gt h
    rw [hExp] at he
    linarith [Real.add_one_le_exp |t|,le_max_right H M]
  have hEmb : IsClosedEmbedding L := IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨hLc,hLi,hProper.isClosedMap⟩
  have hDirA : Tendsto (θ ∘ (L ∘ (fun t : ℝ=>-t))) (𝓝[>] 0) (𝓝 A.phase) := by
    refine A.dir.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change θ (A.f t)=θ (L (-t))
    rw [hLn _ (neg_neg_of_pos ht),neg_neg]
  have hDirB : Tendsto (θ ∘ L) (𝓝[>] 0) (𝓝 B.phase) := by
    refine B.dir.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change θ (B.f t)=θ (L t)
    rw [hLp t ht]
  exact ⟨L,hEmb,hL0,hLn,hLp,hLK,hDirA,hDirB⟩

end GeneralMultibrot.CanonicalFullContinuum
