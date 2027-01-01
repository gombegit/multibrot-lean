/-
SPDX-License-Identifier: Apache-2.0
Actual root-model periodic real internal access. Use the genuine
degree-d real expanding derivative, real Koenigs chart, normalization
of the two shrinking access points, and actual physical basin-window
collapse. The physical landing and interior path are consequences,
not assumed Carathéodory boundary values.
-/
module
public import GeneralMultibrot.SatelliteRootRealExpansion
public import GeneralMultibrot.SatelliteRootModelDynamics
public import GeneralMultibrot.SatellitePhysicalAccessLanding
public import GeneralMultibrot.UnboundedPLYLinearize

@[expose] public section
open Set Filter Topology Metric Complex Function Polynomial
open scoped Classical
open GeneralMultibrot.SatelliteTwoCoords GeneralMultibrot.SatelliteRootRealExpansion
open GeneralMultibrot.SatellitePhysicalAccessCollapse GeneralMultibrot.SatellitePhysicalAccessLanding
open GeneralMultibrot.FatouComponentCover
namespace GeneralMultibrot.SatelliteRootKoenigsAccess
noncomputable section
set_option maxHeartbeats 2500000

/-- Derivative-one normalization along a positive imaginary ray.
The filter may be arbitrary, including a moving parameter sequence. -/
theorem koenigs_ray_ratio {ι : Type*} {l : Filter ι} {χ : ℂ→ℂ}
    (hχ : HasDerivAt χ 1 0) (h0 : χ 0=0) {t : ι→ℝ}
    (ht : Tendsto t l (𝓝 0)) (hne : ∀ᶠ i in l,t i≠0) :
    Tendsto (fun i=>χ ((t i:ℂ)*I)/(t i:ℂ)) l (𝓝 I) := by
  have hT : Tendsto (fun i=>(t i:ℂ)*I) l (𝓝 (0:ℂ)) := by
    simpa using ((continuous_ofReal.tendsto (0:ℝ)).comp ht).mul_const I
  have hP : Tendsto (fun i=>(t i:ℂ)*I) l (𝓝[≠] (0:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hT,hne.mono fun i hi=>mul_ne_zero (by exact_mod_cast hi) I_ne_zero⟩
  have hh := (hχ.tendsto_slope_zero.comp hP).mul_const I
  have he : ∀ᶠ i in l, ((t i:ℂ)*I)⁻¹ • (χ (0+(t i:ℂ)*I)-χ 0)*I=χ ((t i:ℂ)*I)/(t i:ℂ) := by
    filter_upwards [hne] with i hi
    rw [zero_add,h0,sub_zero,smul_eq_mul]
    field_simp [show (t i:ℂ)≠0 by exact_mod_cast hi,I_ne_zero]
  simpa only [one_mul] using hh.congr' he

/-- Rational nonpole analyticity of the actual root model. -/
theorem root_model_analytic {d : ℕ} {z : ℂ} (hz : (modelDen d).eval z≠0) :
    AnalyticAt ℂ (rootHalfPlaneModel d) z := by
  unfold rootHalfPlaneModel
  fun_prop (disch := simpa only [modelDen_eval] using hz)

theorem root_model_iterate_analytic {d m : ℕ} {z : ℂ}
    (hPole : ∀ j<m,(modelDen d).eval ((rootHalfPlaneModel d)^[j] z)≠0) :
    AnalyticAt ℂ ((rootHalfPlaneModel d)^[m]) z := by
  induction m with
  | zero=>simpa using analyticAt_id (𝕜:=ℂ) (z:=z)
  | succ m ih=>
    rw [Function.iterate_succ']
    exact (root_model_analytic (hPole m (by omega))).comp (ih (fun j hj=>hPole j (by omega)))

/-- Actual root access at every real finite nonpole periodic model
point. The physical conformal chart is evaluated only on Hp;
a genuine physical periodic endpoint is obtained as a limit. -/
theorem actual_root_koenigs_access {d n m : ℕ} (hd : 2≤d) (hn : 0<n) (hm : 0<m)
    {c : ℂ} {Φ : ℂ→ℂ} (A : Conf Φ (fatouComponent d c 0))
    (hConj : ∀ z∈Hp,(criticalIter d c)^[n] (Φ z)=Φ (rootHalfPlaneModel d z))
    {v : ℂ} (hv : v.im=0)
    (hPole : ∀ j<m,(modelDen d).eval ((rootHalfPlaneModel d)^[j] v)≠0)
    (hFix : (rootHalfPlaneModel d)^[m] v=v) :
    ∃ χ : ℂ→ℂ,∃ D>1,∃ ρ>0,∃ p : ℂ,
      AnalyticAt ℂ χ 0 ∧ χ 0=0 ∧ HasDerivAt χ 1 0 ∧
      InjOn χ (ball 0 ρ) ∧
      (∀ t∈Ioo (0:ℝ) ρ,v+χ ((t:ℂ)*I)∈Hp) ∧
      (∀ t∈Ioo (0:ℝ) ρ,(rootHalfPlaneModel d)^[m] (v+χ (((t/D:ℝ):ℂ)*I))=v+χ ((t:ℂ)*I)) ∧
      (criticalIter d c)^[m*n] p=p ∧
      Tendsto (fun t:ℝ=>Φ (v+χ ((t:ℂ)*I))) (𝓝[Ioo 0 ρ] 0) (𝓝 p) := by
  let G := rootHalfPlaneModel d
  let b : ℂ→ℂ := fun z=>G^[m] (v+z)-v
  have hb : AnalyticAt ℂ b 0 := by
    have h1 := root_model_iterate_analytic hPole
    have hcomp : AnalyticAt ℂ (fun z:ℂ=>G^[m] (v+z)) 0 :=
      (show AnalyticAt ℂ (G^[m]) (v+0) by simpa using h1).comp
        (show AnalyticAt ℂ (fun z:ℂ=>v+z) 0 by fun_prop)
    exact hcomp.sub analyticAt_const
  have hb0 : b 0=0 := by dsimp [b,G];rw [add_zero,hFix,sub_self]
  obtain ⟨D,_,hD,hDer⟩ := root_model_iterate_expansion hd hv hPole
  have hD' : 1<D := hD hm
  have hbDer : HasDerivAt b (D:ℂ) 0 := by
    have h1 : HasDerivAt (G^[m]) (D:ℂ) (v+0) := by simpa [G] using hDer
    simpa [b] using (h1.comp 0 ((hasDerivAt_id (0:ℂ)).const_add v)).sub_const v
  have hbReal : ∀ᶠ x:ℝ in 𝓝 0,(b (x:ℂ)).im=0 :=
    Eventually.of_forall (fun x=>by
      dsimp [b]
      rw [root_model_iterate_real _ (z:=v+(x:ℂ)) (by simp [hv]) m,hv,sub_zero])
  obtain ⟨χ,hχ,hχ0,hχDer,hLin,hSign⟩ :=
    GeneralMultibrot.UnboundedPLYLin.koenigs_real hb hb0 hD' hbDer hbReal
  obtain ⟨L,_,_,_,hL,_⟩ := GeneralMultibrot.UnboundedPLYLin.exists_local_inverse hχ hχ0 hχDer one_ne_zero
  have hAll : ∀ᶠ z:ℂ in 𝓝 0, b (χ z)=χ (D*z) ∧
      ((0<(χ z).im↔0<z.im)∧((χ z).im=0↔z.im=0)) ∧ ContinuousAt χ z ∧ L (χ z)=z := by
    filter_upwards [hLin,hSign,hχ.eventually_analyticAt,hL] with z h1 h2 h3 h4
    exact ⟨h1,h2,h3.continuousAt,h4⟩
  obtain ⟨ρ,hρ,hAllB⟩ := Metric.mem_nhds_iff.mp hAll
  have hInj : InjOn χ (ball 0 ρ) := fun x hx y hy he=>by
    rw [←(hAllB hx).2.2.2,←(hAllB hy).2.2.2,he]
  let V := Ioo (0:ℝ) ρ
  let a : ℝ→ℂ := fun t=>v+χ ((t:ℂ)*I)
  let a' : ℝ→ℂ := fun t=>v+χ (((t/D:ℝ):ℂ)*I)
  have hbmem (t : ℝ) (ht : t∈V) : (t:ℂ)*I∈ball 0 ρ := by
    simpa [mem_ball_zero_iff,norm_mul,Real.norm_of_nonneg ht.1.le] using ht.2
  have haH (t : ℝ) (ht : t∈V) : a t∈Hp := by
    have h := (hAllB (hbmem t ht)).2.1.1.mpr (show 0<((t:ℂ)*I).im by simpa using ht.1)
    change 0<(v+χ ((t:ℂ)*I)).im
    rw [add_im,hv,zero_add]
    exact h
  have hdiv (t : ℝ) (ht : t∈V) : t/D∈V := ⟨div_pos ht.1 (by linarith),
    (div_lt_self ht.1 hD').trans ht.2⟩
  have haH' (t : ℝ) (ht : t∈V) : a' t∈Hp := haH _ (hdiv _ ht)
  have hReturn (t : ℝ) (ht : t∈V) : G^[m] (a' t)=a t := by
    have he := (hAllB (hbmem _ (hdiv _ ht))).1
    change G^[m] (v+χ (((t/D:ℝ):ℂ)*I))-v=χ ((D:ℂ)*(((t/D:ℝ):ℂ)*I)) at he
    rw [show (D:ℂ)*(((t/D:ℝ):ℂ)*I)=(t:ℂ)*I by push_cast;field_simp [show (D:ℂ)≠0 by exact_mod_cast (show D≠0 by linarith)]] at he
    dsimp [a,a']
    linear_combination he
  let l : Filter ℝ := 𝓝[V] 0
  have htv : ∀ᶠ t in l,t∈V := self_mem_nhdsWithin
  have ht0 : Tendsto id l (𝓝 (0:ℝ)) := tendsto_id.mono_left nhdsWithin_le_nhds
  let q : ℝ→ℂ := fun t=>χ ((t:ℂ)*I)/(t:ℂ)
  have hq : Tendsto q l (𝓝 I) :=
    koenigs_ray_ratio hχDer hχ0 ht0 (htv.mono fun t ht=>ht.1.ne')
  have hqd : Tendsto (fun t:ℝ=>q (t/D)) l (𝓝 I) :=
    koenigs_ray_ratio hχDer hχ0 (by simpa using ht0.div_const D)
      (htv.mono fun t ht=>(hdiv t ht).1.ne')
  have hqr : Tendsto (fun t=>(q t).re) l (𝓝 (0:ℝ)) := by
    simpa [Function.comp_def] using (continuous_re.tendsto I).comp hq
  have hqi : Tendsto (fun t=>(q t).im) l (𝓝 (1:ℝ)) := by
    simpa [Function.comp_def] using (continuous_im.tendsto I).comp hq
  let Z : ℝ→ℂ := fun t=>(q (t/D)/(D:ℂ)-((q t).re:ℂ))/((q t).im:ℂ)
  have hZ : Tendsto Z l (𝓝 (I/(D:ℂ))) := by
    have he := (hqd.div_const (D:ℂ)).sub ((continuous_ofReal.tendsto (0:ℝ)).comp hqr)
    have hden := ((continuous_ofReal.tendsto (1:ℝ)).comp hqi)
    simpa [Z,Function.comp_def,Pi.div_def] using he.div hden (by norm_num : (↑(1:ℝ):ℂ)≠0)
  have hZH : I/(D:ℂ)∈Hp := by
    change 0<(I/(D:ℂ)).im
    rw [div_ofReal_im,I_im]
    positivity
  have hZHe : ∀ᶠ t in l,Z t∈Hp := hZ.eventually (isOpen_Hp.mem_nhds hZH)
  let w : ℝ→ℂ := fun t=>chi (Z t)
  have hw : Tendsto w l (𝓝 (chi (I/(D:ℂ)))) :=
    ((chi_diff.differentiableAt (isOpen_Hp.mem_nhds hZH)).continuousAt.tendsto).comp hZ
  have hW := mem_ball_zero_iff.mp (chi_mem hZH)
  obtain ⟨r,hr₀,hr⟩ := exists_between hW
  have hWball : ∀ᶠ t in l,w t∈closedBall 0 r :=
    hw.eventually (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hr₀))
  have ha : Tendsto a l (𝓝 v) := by
    have htI : Tendsto (fun t:ℝ=>(t:ℂ)*I) l (𝓝 0) := by
      simpa using ((continuous_ofReal.tendsto (0:ℝ)).comp ht0).mul_const I
    simpa [a,hχ0] using (hχ.continuousAt.tendsto.comp htI).const_add v
  have hCollapse := actual_rescaled_basin_window_collapse hd A hv ha (htv.mono haH) hr hWball
  have hReconstruct : ∀ᶠ t in l,((a t).re:ℂ)+(a t).im*cay (w t)=a' t := by
    filter_upwards [htv,hZHe] with t ht hZHt
    change ((a t).re:ℂ)+(a t).im*cay (chi (Z t))=a' t
    rw [cay_chi hZHt]
    have htC : (t:ℂ)≠0 := by exact_mod_cast ht.1.ne'
    have hDC : (D:ℂ)≠0 := by exact_mod_cast (show D≠0 by linarith)
    have hχt : χ ((t:ℂ)*I)=(t:ℂ)*q t := by dsimp [q];field_simp
    have hχtd : χ (((t/D:ℝ):ℂ)*I)=((t:ℂ)/D)*q (t/D) := by dsimp [q];push_cast;field_simp
    have haR : (a t).re=v.re+t*(q t).re := by dsimp [a];rw [hχt];simp [mul_re]
    have haI : (a t).im=t*(q t).im := by dsimp [a];rw [hχt];simp [hv,mul_im]
    have hqi0 : (q t).im≠0 := by
      intro he
      have hh : 0<(a t).im := haH t ht
      rw [haI,he,mul_zero] at hh
      exact (lt_irrefl _ hh).elim
    have hvr : v=(v.re:ℂ) := by apply Complex.ext <;> simp [hv]
    rw [haR,haI]
    dsimp [Z,a']
    rw [hχtd]
    push_cast
    field_simp [show ((q t).im:ℂ)≠0 by exact_mod_cast hqi0]
    rw [hvr]
    simp
    ring
  have hDiff : Tendsto (fun t=>Φ (a' t)-Φ (a t)) l (𝓝 0) :=
    hCollapse.congr' (hReconstruct.mono fun t ht=>by rw [ht])
  have hConjIt (j : ℕ) {z : ℂ} (hz : z∈Hp) : (criticalIter d c)^[j*n] (Φ z)=Φ (G^[j] z) := by
    induction j with
    | zero=>simp
    | succ j ih=>
      rw [Nat.succ_mul,Nat.add_comm,Function.iterate_add_apply,ih,Function.iterate_succ_apply']
      exact hConj _ ((rootHalfPlaneModel_maps (show 0<d by omega)).iterate j hz)
  have hEq : ∀ᶠ t in l,(criticalIter d c)^[m*n] (Φ (a' t))=Φ (a t) := by
    filter_upwards [htv] with t ht
    rw [hConjIt m (haH' t ht),hReturn t ht]
  have hCont : ContinuousOn (fun t=>Φ (a t)) V := by
    refine A.diff.continuousOn.comp (f:=a) ?_ haH
    intro t ht
    have hχc : ContinuousAt χ ((t:ℂ)*I) := (hAllB (hbmem t ht)).2.2.1
    have hCc : ContinuousAt (fun t:ℝ=>χ ((t:ℂ)*I)) t := hχc.comp (f:=fun t:ℝ=>(t:ℂ)*I) (by fun_prop)
    exact (hCc.const_add v).continuousWithinAt
  have hK : MapsTo (fun t=>Φ (a t)) V (filledJuliaSet d c) := by
    intro t ht
    have hmem : Φ (a t)∈fatouComponent d c 0 := by rw [←A.img];exact mem_image_of_mem _ (haH t ht)
    exact interior_subset (connectedComponentIn_subset _ _ hmem)
  obtain ⟨p,hp,hlim⟩ := actual_periodic_access_landing hd (Nat.mul_pos hm hn) c hρ hCont hK hEq hDiff
  exact ⟨χ,D,hD',ρ,hρ,p,hχ,hχ0,hχDer,hInj,haH,hReturn,hp,hlim⟩

end
end GeneralMultibrot.SatelliteRootKoenigsAccess
