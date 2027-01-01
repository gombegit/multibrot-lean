/-
Private general-degree Multibrot.
A true disk universal holomorphic cover of an arbitrary nonempty bounded
connected open physical domain, with actual onto property and chosen
basepoint. The latter is obtained from the checked Koebe covering
iteration and a holomorphic affine normalization.
-/
module
public import GeneralMultibrot.PointedBoundedDiskCover

@[expose] public section
open Set Filter Topology Complex Metric Function Bornology
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.BoundedUniversalCoverCore
open GeneralMultibrot.PointedBoundedDiskCover

theorem DCov.surj_connected {Y : Set ℂ} {p : ℂ → ℂ}
    (A : DCov (ball (0:ℂ) 1) p Y) (hY : IsOpen Y) (hc : IsPreconnected Y) :
    ∀ z∈Y, ∃ w∈ball (0:ℂ) 1,p w=z := by
  let D := ball (0:ℂ) 1
  have key : ∀ y : ℂ, ∀ ε > 0, ball y ε ⊆ Y → ∀ y'∈ball y ε,
      y'∈p '' D → ball y ε ⊆ p '' D := by
    rintro y ε hε hsub y' hy' ⟨a,ha,rfl⟩ x hx
    have hε' : (ε:ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    let f : ℂ → ℂ := fun u=>y+ε*u
    have fm : MapsTo f D Y := fun u hu => hsub (by
      rw [mem_ball_zero_iff] at hu
      rw [mem_ball,dist_eq_norm]
      dsimp [f]
      rw [add_sub_cancel_left,norm_mul,norm_real,Real.norm_of_nonneg hε.le]
      nlinarith)
    have hin : ∀ t∈ball y ε,(t-y)/(ε:ℂ)∈D := fun t ht => by
      change (t-y)/(ε:ℂ) ∈ ball (0:ℂ) 1
      rw [mem_ball_zero_iff]
      rw [norm_div,norm_real,Real.norm_of_nonneg hε.le,div_lt_one hε,← dist_eq_norm]
      exact ht
    have hback (t : ℂ) : f ((t-y)/(ε:ℂ))=t := by dsimp [f]; field_simp; ring
    obtain ⟨F,Fd,Fm,Fp,F0⟩ := A.lift f (by dsimp [f]; fun_prop) fm _
      (hin _ hy') _ ha (hback _).symm
    exact ⟨F ((x-y)/(ε:ℂ)),Fm (hin _ hx),(Fp _ (hin _ hx)).trans (hback _)⟩
  have ho : IsOpen (p '' D) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨a,ha,rfl⟩
    have hy := A.maps ha
    obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hY _ hy
    exact mem_of_superset (ball_mem_nhds _ hε)
      (key _ ε hε hsub _ (mem_ball_self hε) ⟨a,ha,rfl⟩)
  have ho' : IsOpen (Y\p '' D) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hy,hn⟩
    obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hY y hy
    exact mem_of_superset (ball_mem_nhds y hε) fun x hx =>
      ⟨hsub hx,fun he => hn (key _ ε hε hsub _ hx he (mem_ball_self hε))⟩
  have hn : (Y∩p '' D).Nonempty :=
    ⟨p 0,A.maps (mem_ball_self one_pos),0,mem_ball_self one_pos,rfl⟩
  have h := hc.subset_left_of_subset_union ho ho' disjoint_sdiff_right
    (fun x hx => by by_cases h : x∈p '' D; exacts [.inl h,.inr ⟨hx,h⟩]) hn
  exact fun z hz=>h hz

/-- Actual universal disk chart of every bounded nonempty open domain. -/
theorem bounded_cover {Y : Set ℂ} (hY : IsOpen Y) (hYb : IsBounded Y)
    (hc : IsPreconnected Y) {a : ℂ} (ha : a∈Y) :
    ∃ p : ℂ → ℂ, DCov (ball (0:ℂ) 1) p Y ∧ p 0=a ∧
      ∀ z∈Y, ∃ u∈ball (0:ℂ) 1,p u=z := by
  obtain ⟨R,hR⟩ := hYb.exists_norm_le
  let B : ℝ := |R|+1
  have hB : 0 < B := by positivity
  have hBc : (B:ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  let f : ℂ ≃ₜ ℂ := Homeomorph.mulRight₀ ((B:ℂ)⁻¹) (inv_ne_zero hBc)
  let V := f '' Y
  have f_eq (z : ℂ) : f z = z/(B:ℂ) := rfl
  have f_inv (z : ℂ) : f.symm z = z*B := by
    apply f.injective
    rw [f.apply_symm_apply,f_eq,mul_div_cancel_right₀ _ hBc]
  have hV : IsOpen V := f.isOpenMap _ hY
  have hVb : V⊆ball (0:ℂ) 1 := by
    rintro _ ⟨z,hz,rfl⟩
    rw [f_eq,mem_ball_zero_iff,norm_div,norm_real,Real.norm_of_nonneg hB.le,div_lt_one hB]
    dsimp [B]
    linarith [hR z hz,le_abs_self R]
  obtain ⟨q,hq,C⟩ := exists_dcov_bounded hV hVb (mem_image_of_mem f ha)
  have m1 : MapsTo (fun z : ℂ=>z*B) V Y := by
    rintro _ ⟨z,hz,rfl⟩
    change (f z)*B ∈ Y
    rw [← f_inv,f.symm_apply_apply]
    exact hz
  have m2 : MapsTo (fun z : ℂ=>z/B) Y V := fun z hz => ⟨z,hz,f_eq z⟩
  have D : DCov V (fun z : ℂ=>z*B) Y := DCov.of_inv hV
    (by fun_prop) (by fun_prop) m1 m2
    (fun z _=>by exact mul_div_cancel_right₀ _ hBc)
    (fun z _=>div_mul_cancel₀ _ hBc)
  let p := (fun z : ℂ=>z*B) ∘ q
  have E : DCov (ball (0:ℂ) 1) p Y := D.comp hV isOpen_ball C
  refine ⟨p,E,?_,DCov.surj_connected E hY hc⟩
  change q 0*B=a
  rw [hq,f_eq]
  exact div_mul_cancel₀ _ hBc

end GeneralMultibrot.CanonicalFullContinuum
