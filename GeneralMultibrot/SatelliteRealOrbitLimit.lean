/- SPDX-License-Identifier: Apache-2.0
Ultrafilter compactness of all actual positive-side real periodic
model orbit points. The exact rational equation rules out limiting
poles, with no unproved uniform distance-to-pole assumption. -/
module
public import GeneralMultibrot.SatelliteRealOrbitCompactness

@[expose] public section
open Set Filter Topology Metric Complex Polynomial Function
open GeneralMultibrot.SatelliteRealOrbitCompactness GeneralMultibrot.SatelliteTwoCoords
namespace GeneralMultibrot.SatelliteRealOrbitLimit
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

theorem modelDenNum_no_common {d : ℕ} (hd : 0<d) {z : ℂ}
    (hDen : (modelDen d).eval z=0) : (modelNum d).eval z≠0 := by
  intro hNum
  rw [modelDen_eval] at hDen;rw [modelNum_eval] at hNum
  have h1 : (z+I)^d=0 := by linear_combination (hDen+hNum)/2
  have h2 : (z-I)^d=0 := by linear_combination (hNum-hDen)/2
  have h3 := eq_zero_of_pow_eq_zero h1
  have h4 := eq_zero_of_pow_eq_zero h2
  have hI : I=0 := by linear_combination (h3-h4)/2
  exact I_ne_zero hI

theorem scaled_root_equation {d : ℕ} {σ : ℝ} {z : ℂ} (hDen : (modelDen d).eval z≠0) :
    (modelDen d).eval z*scaledRoot d σ z=(σ:ℂ)*(d:ℂ)*I*(modelNum d).eval z := by
  unfold scaledRoot rootHalfPlaneModel
  rw [←modelNum_eval,←modelDen_eval]
  field_simp [hDen]

/-- A bounded marked real periodic orbit sequence under the actual
scalar root model has a finite real nonpole limiting periodic orbit.
The same ultrafilter gives convergence of every marked iterate. -/
theorem actual_scaled_real_periodic_limit {ι : Type*} (U : Ultrafilter ι)
    {d m : ℕ} (hd : 2≤d) (hm : 0<m) {σ : ι→ℝ} {v : ι→ℂ}
    (hσ : Tendsto σ U (𝓝 1))
    (hMark : ∀ᶠ i in (U:Filter ι),(1/2:ℝ)≤σ i ∧ σ i≤1 ∧ (v i).im=0 ∧
      (scaledRoot d (σ i))^[m] (v i)=v i ∧ ∀ j:ℕ,(modelDen d).eval ((scaledRoot d (σ i))^[j] (v i))≠0) :
    ∃ v₀ : ℂ,v₀.im=0 ∧ Tendsto v U (𝓝 v₀) ∧
      (rootHalfPlaneModel d)^[m] v₀=v₀ ∧
      ∀ j:ℕ,(modelDen d).eval ((rootHalfPlaneModel d)^[j] v₀)≠0 ∧
        Tendsto (fun i=>(scaledRoot d (σ i))^[j] (v i)) U (𝓝 ((rootHalfPlaneModel d)^[j] v₀)) := by
  let L := 4^m*realOrbitRadius d
  let O : ℕ→ι→ℂ := fun j i=>(scaledRoot d (σ i))^[j] (v i)
  have hBound : ∀ᶠ i in (U:Filter ι),∀ j:ℕ,O j i∈closedBall 0 L := by
    filter_upwards [hMark] with i hi j
    exact mem_closedBall_zero_iff.mpr (scaled_real_periodic_bound hd hm hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 j)
  have hCompact (j : ℕ) : ∃ w : ℂ,Tendsto (O j) U (𝓝 w) := by
    obtain ⟨w,_,hw⟩ := (isCompact_closedBall (0:ℂ) L).ultrafilter_le_nhds (U.map (O j))
      (by rw [le_principal_iff];change ∀ᶠ i in (U:Filter ι),O j i∈closedBall 0 L;exact hBound.mono fun _ h=>h j)
    exact ⟨w,hw⟩
  obtain ⟨v₀,hv₀⟩ := hCompact 0
  have hvLim : Tendsto v U (𝓝 v₀) := by simpa [O] using hv₀
  have hσC : Tendsto (fun i=>(σ i:ℂ)) U (𝓝 (1:ℂ)) := by
    change Tendsto (Complex.ofReal∘σ) U (𝓝 (1:ℂ))
    simpa using continuous_ofReal.continuousAt.tendsto.comp hσ
  have hStep (j : ℕ) {w : ℂ} (hL : Tendsto (O j) U (𝓝 w)) :
      (modelDen d).eval w≠0 ∧ Tendsto (O (j+1)) U (𝓝 (rootHalfPlaneModel d w)) := by
    obtain ⟨y,hy⟩ := hCompact (j+1)
    have hEq : ∀ᶠ i in (U:Filter ι),
        (modelDen d).eval (O j i)*O (j+1) i=(σ i:ℂ)*(d:ℂ)*I*(modelNum d).eval (O j i) := by
      filter_upwards [hMark] with i hi
      have hh := scaled_root_equation (σ:=σ i) (hi.2.2.2.2 j)
      change (modelDen d).eval (O j i)*scaledRoot d (σ i) (O j i)=_ at hh
      simpa only [O,Function.iterate_succ_apply'] using hh
    have hDL : Tendsto (fun i=>(modelDen d).eval (O j i)) U (𝓝 ((modelDen d).eval w)) :=
      (Polynomial.continuous _).continuousAt.tendsto.comp hL
    have hNL : Tendsto (fun i=>(modelNum d).eval (O j i)) U (𝓝 ((modelNum d).eval w)) :=
      (Polynomial.continuous _).continuousAt.tendsto.comp hL
    have hLeft := hDL.mul hy
    have hRight := ((hσC.mul_const (d:ℂ)).mul_const I).mul hNL
    have hLimEq := tendsto_nhds_unique (hLeft.congr' hEq) hRight
    have hDen : (modelDen d).eval w≠0 := by
      intro he
      rw [he,zero_mul,one_mul] at hLimEq
      exact modelDenNum_no_common (show 0<d by omega) he
        ((mul_eq_zero.mp hLimEq.symm).resolve_left (mul_ne_zero (by exact_mod_cast (show d≠0 by omega)) I_ne_zero))
    have hG : ContinuousAt (rootHalfPlaneModel d) w := by
      unfold rootHalfPlaneModel
      have h : (w+I)^d-(w-I)^d≠0 := by rwa [modelDen_eval] at hDen
      fun_prop
    have hO : Tendsto (fun i=>rootHalfPlaneModel d (O j i)) U (𝓝 (rootHalfPlaneModel d w)) := hG.tendsto.comp hL
    refine ⟨hDen,?_⟩
    have hh := hσC.mul hO
    simpa only [one_mul,O,Function.iterate_succ_apply',scaledRoot] using hh
  have hOrbit : ∀ j:ℕ,Tendsto (O j) U (𝓝 ((rootHalfPlaneModel d)^[j] v₀)) ∧
      (modelDen d).eval ((rootHalfPlaneModel d)^[j] v₀)≠0 := by
    intro j
    induction j with
    | zero=>exact ⟨hv₀,(hStep 0 hv₀).1⟩
    | succ j ih=>
      have hh : Tendsto (O (j+1)) U (𝓝 ((rootHalfPlaneModel d)^[j+1] v₀)) := by
        simpa only [Function.iterate_succ_apply'] using (hStep j ih.1).2
      exact ⟨hh,(hStep (j+1) hh).1⟩
  have hReal : v₀.im=0 := tendsto_nhds_unique (continuous_im.continuousAt.tendsto.comp hvLim)
    (tendsto_const_nhds.congr' (hMark.mono fun _ hi=>hi.2.2.1.symm))
  have hFix : (rootHalfPlaneModel d)^[m] v₀=v₀ := tendsto_nhds_unique ((hOrbit m).1.congr' (hMark.mono fun _ hi=>hi.2.2.2.1)) hvLim
  exact ⟨v₀,hReal,hvLim,hFix,fun j=>⟨(hOrbit j).2,(hOrbit j).1⟩⟩

end
end GeneralMultibrot.SatelliteRealOrbitLimit
