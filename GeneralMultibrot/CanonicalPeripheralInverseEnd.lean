/-
Private general-degree Multibrot. A genuine reflected peripheral
cover lift has an actual inverse low end and a surjective ordinary
real endpoint map. Hence all e preimage sheets below one target
mark can be chosen simultaneously in the physical source collar.
-/
module
public import GeneralMultibrot.CanonicalReflectedPeripheralCover
public import GeneralMultibrot.AnalyticRingInterpolation
public import GeneralMultibrot.PrimitiveExteriorAccess

@[expose] public section
open Set Filter Topology Metric Function Complex
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.PrimitiveExteriorAccess.ExteriorStrip (shifted_fundamental)

theorem actual_periodic_real_cover_surjective {b : ℝ→ℝ} {e : ℤ} (he : 0<e)
    (bc : Continuous b) (bp : ∀ x,b (x+1)=b x+(e:ℝ)) : Surjective b := by
  have her : (0:ℝ)<e := by exact_mod_cast he
  let g : ℝ→ℝ := fun x=>b x/e
  have gc : Continuous g := bc.div_const _
  have gp : ∀ x,g (x+1)=g x+1 := by
    intro x
    dsimp [g]
    rw [bp]
    field_simp
  have h := GeneralMultibrot.AnalyticRingInterpolation.periodic_real_surjective gc gp
  intro y
  obtain ⟨x,hx⟩ := h (y/e)
  exact ⟨x,(div_left_inj' her.ne').mp hx⟩

/-- The actual reverse universal lift approaches the precise inverse
real end point of the reflected map, since negative and real parts
of the reflected band cannot map into the positive strip. -/
theorem actual_reflected_cover_inverse_mark {h k : ℝ} (hh : 0<h) {T R G : ℂ→ℂ}
    {b : ℝ→ℝ} (hRT : ∀ z∈S h,R (T z)=z)
    (Gd : DifferentiableOn ℂ G (idealBand (h/2)))
    (Gi : InjOn G (idealBand (h/2))) (GE : EqOn G T (S (h/2)))
    (Gneg : ∀ z∈idealBand (h/2),z.im<0→(G z).im<0)
    (Gax : ∀ x : ℝ,G (x:ℂ)=(b x:ℂ)) (x : ℝ) :
    Tendsto R (𝓝[S k] (b x:ℂ)) (𝓝 (x:ℂ)) := by
  let B := idealBand (h/2)
  let V := G '' B
  let L := invFunOn G B
  have hBo : IsOpen B := idealBand_open _
  have hV : IsOpen V := TauCeti.isOpen_image_of_differentiableOn_of_injOn hBo Gd Gi
  obtain ⟨hGL,Ld⟩ := GeneralMultibrot.CanonicalQuadCore.inv_holo hBo Gd Gi
  have hx : (x:ℂ)∈B := by simp [B,idealBand,hh]
  have hy : (b x:ℂ)∈V := ⟨x,hx,Gax x⟩
  have hLx : L (b x:ℂ)=x := by
    rw [←Gax x]
    exact Gi.leftInvOn_invFunOn hx
  have hL : Tendsto L (𝓝[S k] (b x:ℂ)) (𝓝 (x:ℂ)) := by
    rw [←hLx]
    exact ((Ld.continuousOn.continuousAt (hV.mem_nhds hy)).tendsto).mono_left nhdsWithin_le_nhds
  have hEventually : ∀ᶠ z in 𝓝[S k] (b x:ℂ),z∈V := nhdsWithin_le_nhds (hV.mem_nhds hy)
  refine hL.congr' ?_
  filter_upwards [self_mem_nhdsWithin,hEventually] with z hz hzV
  have hzL : L z∈B := (hGL z hzV).1
  have hGLz : G (L z)=z := (hGL z hzV).2
  have hLpos : 0<(L z).im := by
    by_contra! hn
    rcases hn.lt_or_eq with hneg|hzero
    · have h := Gneg _ hzL hneg
      rw [hGLz] at h
      exact (not_lt_of_ge hz.1.le) h
    · have hAxis : L z=(((L z).re:ℝ):ℂ) := Complex.ext (by simp) (by simpa using hzero)
      have hIm : (G (L z)).im=0 := by rw [hAxis,Gax];simp
      rw [hGLz] at hIm
      exact hz.1.ne' hIm
  have hzS : L z∈S (h/2) := ⟨hLpos,hzL.2⟩
  have hzS' : L z∈S h := ⟨hLpos,hzL.2.trans (half_lt_self hh)⟩
  have hT : T (L z)=z := (GE hzS).symm.trans hGLz
  exact (hRT _ hzS').symm.trans (congrArg R hT)

/-- Inverse low uniformity is a real consequence of the reflected
coverage and of the exact degree deck, not an extra physical
boundary-continuity premise. -/
theorem actual_reflected_inverse_low {h k : ℝ} {e : ℤ} (he : 0<e)
    {R : ℂ→ℂ} (Rper : ∀ z∈S k,R (z+e)=R z+1)
    (Rlim : ∀ x : ℝ,∃ y : ℝ,Tendsto R (𝓝[S k] (x:ℂ)) (𝓝 (y:ℂ))) :
    ∀ η>0,∃ δ>0,∀ z∈S k,z.im<δ→(R z).im<η := by
  intro η hη
  have her : (0:ℝ)<e := by exact_mod_cast he
  let J := Complex.ofReal '' Icc (0:ℝ) (e:ℝ)
  let W := {z : ℂ|z∈S k→(R z).im<η}
  have hJW : J⊆interior W := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy⟩ := Rlim x
    have h := (continuous_im.continuousAt.tendsto.comp hy).eventually (gt_mem_nhds (show (y:ℂ).im<η by simpa using hη))
    change {z:ℂ|(R z).im<η}∈𝓝[S k] (x:ℂ) at h
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at h
    obtain ⟨U,hU,hSub⟩ := h
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset hU fun z hz hs=>hSub ⟨hz,hs⟩
  have hJc : IsCompact J := isCompact_Icc.image continuous_ofReal
  obtain ⟨δ,hδ,hthick⟩ := hJc.exists_thickening_subset_open isOpen_interior hJW
  have Rint : ∀ z∈S k,∀ n:ℤ,R (z+(n:ℂ)*e)=R z+n := by
    intro z hz n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have hzn : z+(n:ℂ)*e∈S k := by simpa [S] using hz
      have hp := Rper _ hzn
      push_cast at hp ih ⊢
      rw [show z+((n:ℂ)+1)*e=z+(n:ℂ)*e+e by ring,hp,ih]
      ring
    | pred n ih =>
      have hzn : z+(-n-1:ℤ)*(e:ℂ)∈S k := by simpa [S] using hz
      have hp := Rper _ hzn
      push_cast at hp ih ⊢
      rw [show z+(-(n:ℂ)-1)*e+e=z+(-(n:ℂ))*e by ring,ih] at hp
      linear_combination -hp
  refine ⟨δ,hδ,?_⟩
  intro z hz hzi
  obtain ⟨n,hn,hn'⟩ := shifted_fundamental 0 (z.re/e)
  let w := z-(n:ℂ)*e
  have hw : w∈S k := by simpa [w,S] using hz
  have hwr : w.re=z.re-(n:ℝ)*(e:ℝ) := by simp [w,mul_re]
  have hw0 : 0≤w.re := by
    rw [hwr]
    have h := (le_div_iff₀ her).mp (by simpa using hn : (n:ℝ)≤z.re/e)
    linarith
  have hw1 : w.re≤(e:ℝ) := by
    push_cast at hn'
    have h := (div_lt_iff₀ her).mp (by simpa using hn' : z.re/e<(n:ℝ)+1)
    rw [hwr]
    linarith
  have hwim : w.im=z.im := by simp [w]
  have hwnear : w∈Metric.thickening δ J := by
    refine Metric.mem_thickening_iff.mpr ⟨(w.re:ℂ),⟨w.re,⟨hw0,hw1⟩,rfl⟩,?_⟩
    rw [dist_eq_norm,show w-(w.re:ℂ)=(w.im:ℂ)*I by apply Complex.ext <;> simp,norm_mul,norm_I,mul_one,norm_real]
    rw [Real.norm_of_nonneg (hw.1.le),hwim]
    exact hzi
  have hwW := interior_subset (hthick hwnear)
  have hLow : (R w).im<η := hwW hw
  have heq := Rint w hw n
  rw [show w+(n:ℂ)*e=z by dsimp [w];ring] at heq
  rw [heq]
  simpa using hLow

end GeneralMultibrot.CanonicalFullContinuum
