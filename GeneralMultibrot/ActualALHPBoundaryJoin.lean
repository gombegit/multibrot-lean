/- Actual individual lifted line nonseparation in the
universal HP. If two ordinary points are on the same
complementary boundary arc of a compactified proper
crosscut, join their actual sufficiently low collars
without meeting that crosscut. The exterior complementary
arc is joined around a large rectangle, so infinity
need not be assumed to be an ordinary marked point.
Recovered source awaiting fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALWholeIntervalNonseparation
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section
open Set Filter Topology Function Complex unitInterval Metric
open GeneralMultibrot.CanonicalIdeal
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4300000

/-- A proper compactified actual HP crosscut meets the
finite real axis only at its two exact endpoints. -/
theorem actual_AL_HP_crosscut_real_endpoints {x y:ℝ}(crosscut:Path (x:ℂ) (y:ℂ))
    (hcrosscut:∀t∈Ioo (0:I) 1,crosscut t∈upperHP){z:ℂ}(hz:z∈range crosscut)(hzI:z.im=0):
    z=(x:ℂ)∨z=(y:ℂ):=by
  obtain ⟨t,rfl⟩:=hz
  by_cases he:t=0
  · exact Or.inl (he ▸ crosscut.source)
  · by_cases he':t=1
    · exact Or.inr (he' ▸ crosscut.target)
    · exact False.elim ((hcrosscut t ⟨lt_of_le_of_ne t.2.1 (Ne.symm he),lt_of_le_of_ne t.2.2 he'⟩).ne' hzI)

theorem actual_AL_HP_closed_boundary_join {x y a b:ℝ}
    (crosscut:Path (x:ℂ) (y:ℂ))(hcrosscut:∀t∈Ioo (0:I) 1,crosscut t∈upperHP)
    (ha:a≠x∧a≠y)(hb:b≠x∧b≠y)
    (hSame:hpBetween x y a↔hpBetween x y b):
    ∃γ:Path (a:ℂ) (b:ℂ),∀t:I,0≤(γ t).im∧γ t∉range crosscut:=by
  let l:=min x y
  let r:=max x y
  let Z:={z:ℂ|0≤z.im}\range crosscut
  have haN:a≠l∧a≠r:=by
    rcases le_total x y with h|h
    · simpa [l,r,min_eq_left h,max_eq_right h] using ha
    · simpa [l,r,min_eq_right h,max_eq_left h] using (show a≠y∧a≠x from ⟨ha.2,ha.1⟩)
  have hbN:b≠l∧b≠r:=by
    rcases le_total x y with h|h
    · simpa [l,r,min_eq_left h,max_eq_right h] using hb
    · simpa [l,r,min_eq_right h,max_eq_left h] using (show b≠y∧b≠x from ⟨hb.2,hb.1⟩)
  have hlr:l≤r:=min_le_max
  have hReal:{s t:ℝ}→(∀v∈uIcc s t,v≠l∧v≠r)→JoinedIn Z (s:ℂ) (t:ℂ):=by
    intro s t hFree
    let γ:=Path.segment (s:ℂ) (t:ℂ)
    refine ⟨γ,?_⟩
    intro u
    have hγ:γ u=((((1-(u:ℝ))*s+(u:ℝ)*t):ℝ):ℂ):=by
      simp [γ,Path.segment_apply,AffineMap.lineMap_apply_module,smul_eq_mul]
    have hR:(1-(u:ℝ))*s+(u:ℝ)*t∈uIcc s t:=by
      exact convex_uIcc _ _ (left_mem_uIcc) (right_mem_uIcc)
        (by linarith[u.2.2]) u.2.1 (by ring)
    refine ⟨by rw [hγ];simp,?_⟩
    intro hHit
    rcases actual_AL_HP_crosscut_real_endpoints crosscut hcrosscut hHit (by rw [hγ];simp) with he|he
    · have hE:(1-(u:ℝ))*s+(u:ℝ)*t=x:=ofReal_injective (hγ.symm.trans he)
      rcases le_total x y with h|h
      · exact (hFree _ hR).1 (hE.trans (min_eq_left h).symm)
      · exact (hFree _ hR).2 (hE.trans (max_eq_left h).symm)
    · have hE:(1-(u:ℝ))*s+(u:ℝ)*t=y:=ofReal_injective (hγ.symm.trans he)
      rcases le_total x y with h|h
      · exact (hFree _ hR).2 (hE.trans (max_eq_right h).symm)
      · exact (hFree _ hR).1 (hE.trans (min_eq_right h).symm)
  have hLeft:{s t:ℝ}→s<l→t<l→JoinedIn Z (s:ℂ) (t:ℂ):=by
    intro s t hs ht
    exact hReal (fun v hv=>⟨by have hh:=hv.2;change v≤max s t at hh;linarith[max_lt hs ht],
      by have hh:=hv.2;change v≤max s t at hh;linarith[max_lt hs ht]⟩)
  have hRight:{s t:ℝ}→ r<s→ r<t→JoinedIn Z (s:ℂ) (t:ℂ):=by
    intro s t hs ht
    exact hReal (fun v hv=>⟨by have hh:=hv.1;change min s t≤v at hh;linarith[lt_min hs ht],
      by have hh:=hv.1;change min s t≤v at hh;linarith[lt_min hs ht]⟩)
  have hMid:{s t:ℝ}→s∈Ioo l r→t∈Ioo l r→JoinedIn Z (s:ℂ) (t:ℂ):=by
    intro s t hs ht
    exact hReal (fun v hv=>⟨by have hh:=hv.1;change min s t≤v at hh;linarith[lt_min hs.1 ht.1],
      by have hh:=hv.2;change v≤max s t at hh;linarith[max_lt hs.2 ht.2]⟩)
  have hOuter:{s t:ℝ}→s<l→ r<t→JoinedIn Z (s:ℂ) (t:ℂ):=by
    intro s t hs ht
    obtain ⟨M,hM⟩:=(isCompact_range crosscut.continuous).isBounded.exists_norm_le
    let R:=max (max (|s|+|t|+|x|+|y|+1) (M+1)) 1
    have hR:0<R:=zero_lt_one.trans_le (le_max_right _ _)
    have hRM:M<R:=by
      have hMR:M+1≤R:=(le_max_right _ _).trans (le_max_left _ _)
      linarith
    have hRl:-R<l:=by
      dsimp[R,l]
      have hh:|s|+|t|+|x|+|y|+1≤max (max (|s|+|t|+|x|+|y|+1) (M+1)) 1:=(le_max_left _ _).trans (le_max_left _ _)
      rcases min_choice x y with h|h <;> rw [h] <;> linarith[abs_nonneg s,abs_nonneg t,abs_nonneg x,abs_nonneg y,neg_abs_le x,neg_abs_le y]
    have hRr:r<R:=by dsimp[R,r];have hh:|s|+|t|+|x|+|y|+1≤max (max (|s|+|t|+|x|+|y|+1) (M+1)) 1:=(le_max_left _ _).trans (le_max_left _ _);rcases max_choice x y with h|h <;> rw [h] <;> linarith[abs_nonneg s,abs_nonneg t,abs_nonneg x,abs_nonneg y,le_abs_self x,le_abs_self y]
    let L₀:ℂ:=(-R:ℝ)
    let L₁:ℂ:=(-R:ℝ)+(R:ℂ)*Complex.I
    let R₁:ℂ:=(R:ℂ)+(R:ℂ)*Complex.I
    let R₀:ℂ:=(R:ℂ)
    let α:=Path.segment L₀ L₁
    let β:=Path.segment L₁ R₁
    let γ:=Path.segment R₁ R₀
    have hα:∀u:I,α u∈Z:=by
      intro u
      have hRe:(α u).re= -R:=by simp [α,L₀,L₁,Path.segment_apply,AffineMap.lineMap_apply_module,smul_eq_mul];ring
      have hIm:(α u).im=(u:ℝ)*R:=by simp [α,L₀,L₁,Path.segment_apply,AffineMap.lineMap_apply_module,smul_eq_mul]
      refine ⟨by change 0≤(α u).im; rw [hIm]; exact mul_nonneg u.2.1 hR.le,?_⟩
      intro he
      have hN:|((α u).re)|≤‖α u‖:=abs_re_le_norm _
      rw [hRe,abs_neg,abs_of_pos hR] at hN
      exact (not_le_of_gt hRM) (hN.trans (hM _ he))
    have hβ:∀u:I,β u∈Z:=by
      intro u
      have hIm:(β u).im=R:=by simp [β,L₁,R₁,Path.segment_apply,AffineMap.lineMap_apply_module,smul_eq_mul];ring
      refine ⟨by change 0≤(β u).im; rw [hIm];exact hR.le,?_⟩
      intro he
      have hN:|((β u).im)|≤‖β u‖:=abs_im_le_norm _
      rw [hIm,abs_of_pos hR] at hN
      exact (not_le_of_gt hRM) (hN.trans (hM _ he))
    have hγ:∀u:I,γ u∈Z:=by
      intro u
      have hRe:(γ u).re=R:=by simp [γ,R₁,R₀,Path.segment_apply,AffineMap.lineMap_apply_module,smul_eq_mul];ring
      have hIm:(γ u).im=(1-(u:ℝ))*R:=by simp [γ,R₁,R₀,Path.segment_apply,AffineMap.lineMap_apply_module,smul_eq_mul]
      refine ⟨by change 0≤(γ u).im; rw [hIm]; exact mul_nonneg (sub_nonneg.mpr u.2.2) hR.le,?_⟩
      intro he
      have hN:|((γ u).re)|≤‖γ u‖:=abs_re_le_norm _
      rw [hRe,abs_of_pos hR] at hN
      exact (not_le_of_gt hRM) (hN.trans (hM _ he))
    exact (hLeft hs hRl).trans ((show JoinedIn Z L₀ L₁ from ⟨α,hα⟩).trans
      ((show JoinedIn Z L₁ R₁ from ⟨β,hβ⟩).trans ((show JoinedIn Z R₁ R₀ from ⟨γ,hγ⟩).trans (hRight hRr ht))))
  have hJ:JoinedIn Z (a:ℂ) (b:ℂ):=by
    by_cases h:hpBetween x y a
    · exact hMid h (hSame.mp h)
    · have hb':¬hpBetween x y b:=fun he=>h (hSame.mpr he)
      have ha':a<l∨r<a:=by
        by_contra! h';exact h ⟨lt_of_le_of_ne h'.1 haN.1.symm,lt_of_le_of_ne h'.2 haN.2⟩
      have hb'':b<l∨r<b:=by
        by_contra! h';exact hb' ⟨lt_of_le_of_ne h'.1 hbN.1.symm,lt_of_le_of_ne h'.2 hbN.2⟩
      rcases ha' with hl|hr <;> rcases hb'' with hl'|hr'
      · exact hLeft hl hl'
      · exact hOuter hl hr'
      · exact (hOuter hl' hr).symm
      · exact hRight hr hr'
  exact hJ

theorem actual_AL_HP_same_side_collar_join {x y a b:ℝ}
    (crosscut:Path (x:ℂ) (y:ℂ))(hcrosscut:∀t∈Ioo (0:I) 1,crosscut t∈upperHP)
    (ha:a≠x∧a≠y)(hb:b≠x∧b≠y)(hSame:hpBetween x y a↔hpBetween x y b)
    {U V:Set ℂ}
    (hU:∀ᶠ z in 𝓝[upperHP] (a:ℂ),z∈U)(hV:∀ᶠ z in 𝓝[upperHP] (b:ℂ),z∈V):
    ∃u∈U,∃v∈V,JoinedIn (upperHP\range crosscut) u v:=by
  obtain ⟨γ,hγ⟩:=actual_AL_HP_closed_boundary_join crosscut hcrosscut ha hb hSame
  obtain ⟨ε,hε,hThick⟩:=(isCompact_range γ.continuous).exists_thickening_subset_open
    (isCompact_range crosscut.continuous).isClosed.isOpen_compl (fun z hz=>by
      obtain ⟨t,ht⟩:=hz
      rw[←ht]
      exact (hγ t).2)
  have hRad(s:ℝ):Tendsto (fun t:ℝ=>(s:ℂ)+t*Complex.I) (𝓝[>] 0) (𝓝[upperHP] (s:ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((by fun_prop:Continuous (fun t:ℝ=>(s:ℂ)+t*Complex.I)).tendsto 0).mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [upperHP] using ht
  have hNear : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t ∈ Ioo 0 ε := Ioo_mem_nhdsGT hε
  obtain ⟨s,⟨hs,hu⟩,hv⟩:=((hNear.and ((hRad a).eventually hU)).and ((hRad b).eventually hV)).exists
  let f:ℂ→ℂ:=fun z=>z+s*Complex.I
  let τ:=γ.map (by fun_prop:Continuous f)
  refine ⟨f a,hu,f b,hv,τ,?_⟩
  intro t
  change f (γ t)∈upperHP\range crosscut
  refine ⟨by change 0<(f (γ t)).im; simp [f]; linarith[(hγ t).1,hs.1],?_⟩
  exact hThick (mem_thickening_iff.2 ⟨γ t,mem_range_self t,by
    rw [dist_eq_norm];dsimp[f];rw [show γ t+s*Complex.I-γ t=(s:ℂ)*Complex.I by ring,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hs.1]
    exact hs.2⟩)

end GeneralMultibrot.ActualALMeasuredSelection
