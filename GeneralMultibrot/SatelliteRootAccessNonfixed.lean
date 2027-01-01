/- SPDX-License-Identifier: Apache-2.0
A genuine finite nonfixed real root-model periodic access lands at a
physical periodic point not fixed by the first parabolic return. This
replaces the degree-two-only use of a global closed HP chart and the
false higher-degree claim that the model has no real fixed points. -/
module
public import GeneralMultibrot.SatelliteHalfPlaneAccessDistinct
public import GeneralMultibrot.SatelliteRootKoenigsAccess

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.SatelliteTwoCoords GeneralMultibrot.SatelliteRootRealExpansion
open GeneralMultibrot.SatelliteRootKoenigsAccess GeneralMultibrot.SatelliteHalfPlaneAccessDistinct
open GeneralMultibrot.FatouComponentCover
namespace GeneralMultibrot.SatelliteRootAccessNonfixed
noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000

/-- The actual landing of a root-model Koenigs access at a nonfixed
finite mark is not fixed by the first parabolic return. -/
theorem actual_root_access_nonfixed {d n : ℕ} (hd : 2≤d)
    {c p v : ℂ} {Φ χ : ℂ→ℂ} (A : Conf Φ (fatouComponent d c 0))
    (hConj : ∀ z∈Hp,(criticalIter d c)^[n] (Φ z)=Φ (rootHalfPlaneModel d z))
    (hv : v.im=0) (hPole : (modelDen d).eval v≠0)
    (hNotFix : rootHalfPlaneModel d v≠v)
    (hχ : AnalyticAt ℂ χ 0) (hχ0 : χ 0=0) {ρ : ℝ} (hρ : 0<ρ)
    (hAccess : ∀ t∈Ioo (0:ℝ) ρ,v+χ ((t:ℂ)*I)∈Hp)
    (hLim : Tendsto (fun t:ℝ=>Φ (v+χ ((t:ℂ)*I))) (𝓝[Ioo 0 ρ] 0) (𝓝 p)) :
    (criticalIter d c)^[n] p≠p := by
  let G := rootHalfPlaneModel d
  obtain ⟨δ,hδ,hδB⟩ := Metric.mem_nhds_iff.mp hχ.eventually_analyticAt
  let R := min ρ δ/2
  have hR : 0<R := by dsimp [R];positivity
  have hRρ : R<ρ := by dsimp [R];linarith [min_le_left ρ δ]
  have hRδ : R<δ := by dsimp [R];linarith [min_le_right ρ δ]
  let u : ℝ→ℂ := fun t=>v+χ (((R*t:ℝ):ℂ)*I)
  have hu0 : u 0=v := by simp [u,hχ0]
  have hu : ContinuousOn u (Icc 0 1) := by
    intro t ht
    have harg : ((R*t:ℝ):ℂ)*I∈ball (0:ℂ) δ := by
      rw [mem_ball_zero_iff,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg hR.le ht.1)]
      exact (mul_le_of_le_one_right hR.le ht.2).trans_lt hRδ
    have hc := (hδB harg).continuousAt.comp (f:=fun t:ℝ=>((R*t:ℝ):ℂ)*I) (by fun_prop)
    exact (hc.const_add v).continuousWithinAt
  have huH : ∀ t∈Ioc (0:ℝ) 1,u t∈Hp := by
    intro t ht
    exact hAccess (R*t) ⟨mul_pos hR ht.1,(mul_le_of_le_one_right hR.le ht.2).trans_lt hRρ⟩
  have hScale : Tendsto (fun t:ℝ=>R*t) (𝓝[>] (0:ℝ)) (𝓝[Ioo 0 ρ] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h : Continuous (fun t:ℝ=>R*t) := by fun_prop
      simpa using h.continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 (0:ℝ) from nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
      exact ⟨mul_pos hR ht.1,(mul_le_of_le_one_right hR.le ht.2.le).trans_lt hRρ⟩
  have huL : Tendsto (Φ∘u) (𝓝[>] (0:ℝ)) (𝓝 p) := hLim.comp hScale
  let w := G∘u
  have hw0 : w 0=G v := by change G (u 0)=_;rw [hu0]
  have hGc : ContinuousOn G ({v}∪Hp) := by
    intro z hz
    rcases hz with h|h
    · have he : z=v := h;subst z
      exact (root_model_analytic hPole).continuousAt.continuousWithinAt
    · exact ((rootHalfPlaneModel_diff (show 0<d by omega) z h).differentiableAt (isOpen_Hp.mem_nhds h)).continuousAt.continuousWithinAt
  have huMaps : MapsTo u (Icc 0 1) ({v}∪Hp) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h|h
    · rw [←h,hu0];exact Or.inl rfl
    · exact Or.inr (huH t ⟨h,ht.2⟩)
  have hw : ContinuousOn w (Icc 0 1) := hGc.comp hu huMaps
  have hwH : ∀ t∈Ioc (0:ℝ) 1,w t∈Hp := fun t ht=>rootHalfPlaneModel_maps (show 0<d by omega) (huH t ht)
  have huR : (u 0).im=0 := by rwa [hu0]
  have hwR : (w 0).im=0 := by rw [hw0];simpa [G] using root_model_iterate_real d hv 1
  intro hfix
  have hwL : Tendsto (Φ∘w) (𝓝[>] (0:ℝ)) (𝓝 p) := by
    have h := (((differentiable_criticalIter d c).iterate n).continuous.continuousAt (x:=p)).tendsto.comp huL
    rw [hfix] at h
    apply h.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    exact hConj _ (huH t ⟨ht.1,ht.2.le⟩)
  exact actual_distinct_halfplane_access_landings hd A hu hw huR hwR
    (by rw [hu0,hw0];exact hNotFix.symm) huH hwH huL hwL

/-- A real finite nonpole nonfixed periodic mark of the genuine root
model supplies an actual physical repelling periodic landing (under
the explicit dynamical classification of non-parabolic periodic
points). The full Koenigs access is retained for continuation. -/
theorem actual_root_repelling_access {d n m : ℕ} (hd : 2≤d) (hn : 0<n) (hm : 0<m)
    {c : ℂ} {Φ : ℂ→ℂ} (A : Conf Φ (fatouComponent d c 0))
    (hConj : ∀ z∈Hp,(criticalIter d c)^[n] (Φ z)=Φ (rootHalfPlaneModel d z))
    {v : ℂ} (hv : v.im=0)
    (hPole : ∀ j<m,(modelDen d).eval ((rootHalfPlaneModel d)^[j] v)≠0)
    (hFix : (rootHalfPlaneModel d)^[m] v=v) (hNotFix : rootHalfPlaneModel d v≠v)
    (hcyc : ∀ y : ℂ,∀ l : ℕ,0<l→(criticalIter d c)^[l] y=y→
      1<‖deriv ((criticalIter d c)^[l]) y‖ ∨ (criticalIter d c)^[n] y=y) :
    ∃ χ : ℂ→ℂ,∃ D>1,∃ ρ>0,∃ p : ℂ,
      AnalyticAt ℂ χ 0 ∧ χ 0=0 ∧ HasDerivAt χ 1 0 ∧
      InjOn χ (ball 0 ρ) ∧
      (∀ t∈Ioo (0:ℝ) ρ,v+χ ((t:ℂ)*I)∈Hp) ∧
      (∀ t∈Ioo (0:ℝ) ρ,(rootHalfPlaneModel d)^[m] (v+χ (((t/D:ℝ):ℂ)*I))=v+χ ((t:ℂ)*I)) ∧
      (criticalIter d c)^[m*n] p=p ∧ 1<‖deriv ((criticalIter d c)^[m*n]) p‖ ∧
      Tendsto (fun t:ℝ=>Φ (v+χ ((t:ℂ)*I))) (𝓝[Ioo 0 ρ] 0) (𝓝 p) := by
  obtain ⟨χ,D,hD,ρ,hρ,p,hχ,hχ0,hdχ,hInj,hAccess,hRec,hp,hLim⟩ := actual_root_koenigs_access hd hn hm A hConj hv hPole hFix
  have hPole0 : (modelDen d).eval v≠0 := by simpa using hPole 0 hm
  have hnf := actual_root_access_nonfixed hd A hConj hv hPole0 hNotFix hχ hχ0 hρ hAccess hLim
  exact ⟨χ,D,hD,ρ,hρ,p,hχ,hχ0,hdχ,hInj,hAccess,hRec,hp,(hcyc p (m*n) (Nat.mul_pos hm hn) hp).resolve_right hnf,hLim⟩

end
end GeneralMultibrot.SatelliteRootAccessNonfixed
