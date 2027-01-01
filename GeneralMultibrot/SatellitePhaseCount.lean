/-
A finite count of actual attracting phases at a satellite root. If a local
parameter root graph has m sheets on which the child multiplier changes
in one common nonzero first-order direction, at most q sheets are possible.
-/
module

public import GeneralMultibrot.ParabolicMultiplicity

@[expose] public section

open Set Filter Topology Metric Function Complex
open scoped BigOperators

namespace GeneralMultibrot.SatelliteMultiplicity
open GeneralMultibrot.ParabolicMultiplicity

/-- An orbit near one old phase can revisit that same neighborhood only
at multiples of the old exact period, for the first n iterates. -/
theorem nearby_phase_index_dvd {d p : ℕ} (n : ℕ) {c z : ℂ}
    (hz : ExactPeriodicPoint d c z p) {ι : Type*} {l : Filter ι} {C X Y : ι→ℂ}
    (hC : Tendsto C l (𝓝 c)) (hX : Tendsto X l (𝓝 z)) (hY : Tendsto Y l (𝓝 z)) :
    ∀ᶠ u in l,∀ j∈Finset.range n,orbitPoint d (C u) (X u) j=Y u→p∣j := by
  have hpair := hC.prodMk_nhds hX
  refine (Filter.eventually_all_finset (Finset.range n)).2 ?_
  intro j hj
  by_cases hdiv : p∣j
  · exact Eventually.of_forall (fun _ _=>hdiv)
  have hneq : orbitPoint d c z j≠z := by
    intro he
    have hper := (show IsPeriodicPt (criticalIter d c) j z from he).minimalPeriod_dvd
    rw [hz.2] at hper
    exact hdiv hper
  have hlim : Tendsto (fun u=>orbitPoint d (C u) (X u) j) l
      (𝓝 (orbitPoint d c z j)) :=
    (continuous_orbitPoint_joint d j).continuousAt.tendsto.comp hpair
  have h := (hlim.sub hY).eventually_ne (sub_ne_zero.mpr hneq)
  exact h.mono (fun _ hne he=>False.elim (hne (sub_eq_zero.mpr he)))

/-- Actual root-graph sheet count: uniform inward motion of all m local sheets creates
m distinct nearby phases at one parameter. A single exact old p orbit permits at most q
such phases for a child orbit of period p*q. Minimality of the child period is not needed. -/
theorem root_graph_sheet_count_le {d p q m : ℕ} (hd : 2≤d) (hq : 0<q) (hm : 0<m)
    {c z : ℂ} (hz : ExactPeriodicPoint d c z p)
    {r : ℝ} (hr : 0<r) {C Z L : ℂ→ℂ}
    (hC0 : C 0=c) (hZ0 : Z 0=z) (hC : ContinuousAt C 0) (hZ : ContinuousAt Z 0)
    (hL : ContinuousAt L 0) (hL0 : L 0≠0)
    (hCpow : ∀ u∈ball (0:ℂ) r,∀ v∈ball (0:ℂ) r,u^m=v^m→C u=C v)
    (hZinj : ∀ u∈ball (0:ℂ) r,∀ v∈ball (0:ℂ) r,C u=C v→Z u=Z v→u=v)
    (hper : ∀ u∈ball (0:ℂ) r,u≠0 → orbitPoint d (C u) (Z u) (p*q)=Z u)
    (hmul : ∀ u∈ball (0:ℂ) r,u≠0→cycleMultiplier d (C u) (Z u) (p*q)=1+u^m*L u) :
    m≤q := by
  classical
  let ζ := Complex.exp (2*Real.pi*Complex.I/(m:ℂ))
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
  have hζ0 : ζ≠0 := hζ.ne_zero hm.ne'
  let b := (-1/L 0)^((m:ℂ)⁻¹)
  have hb : b^m=(-1)/L 0 := Complex.cpow_nat_inv_pow _ hm.ne'
  have hb0 : b≠0 := by
    intro he
    rw [he,zero_pow hm.ne'] at hb
    exact div_ne_zero (by norm_num) hL0 hb.symm
  let w₀ : Fin m := ⟨0,hm⟩
  let B : Fin m→ℝ→ℂ := fun i t=>ζ^i.val*b*(t:ℂ)
  have hBc (i : Fin m) : Continuous (B i) := by unfold B;fun_prop
  have hB0 (i : Fin m) : B i 0=0 := by simp [B]
  have hBt (i : Fin m) : Tendsto (B i) (𝓝 (0:ℝ)) (𝓝 (0:ℂ)) := by
    rw [← hB0 i];exact (hBc i).tendsto _
  have hζpow (i : Fin m) : (ζ^i.val)^m=1 := by
    rw [← pow_mul,Nat.mul_comm i.val m,pow_mul,hζ.pow_eq_one,one_pow]
  have hBpow (i : Fin m) (t : ℝ) : (B i t)^m=(B w₀ t)^m := by
    dsimp [B,w₀]
    rw [mul_pow,mul_pow,mul_pow,mul_pow,hζpow]
    simp
  have hBne (i : Fin m) {t : ℝ} (ht : 0<t) : B i t≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hζ0) hb0) (ofReal_ne_zero.mpr ht.ne')
  have hBinj (t : ℝ) (ht : 0<t) : Injective (fun i : Fin m=>B i t) := by
    intro i j he
    apply Fin.ext
    exact hζ.pow_inj i.isLt j.isLt (mul_right_cancel₀ hb0 (mul_right_cancel₀ (ofReal_ne_zero.mpr ht.ne') he))
  let P : ℝ→ℂ := C ∘ B w₀
  let X : Fin m→ℝ→ℂ := fun i=>Z ∘ B i
  have hPt : Tendsto P (𝓝 (0:ℝ)) (𝓝 c) := by rw [← hC0];exact hC.tendsto.comp (hBt w₀)
  have hXt (i : Fin m) : Tendsto (X i) (𝓝 (0:ℝ)) (𝓝 z) := by rw [← hZ0];exact hZ.tendsto.comp (hBt i)
  have hball : ∀ᶠ t in 𝓝 (0:ℝ),∀ i : Fin m,B i t∈ball 0 r :=
    Filter.eventually_all.2 (fun i=> (hBt i).eventually (ball_mem_nhds _ hr))
  have hsame : ∀ᶠ t in 𝓝 (0:ℝ),∀ i : Fin m,C (B i t)=P t := by
    filter_upwards [hball] with t ht i
    exact hCpow _ (ht i) _ (ht w₀) (hBpow i t)
  let A : Fin m→ℝ→ℂ := fun i t=>(ζ^i.val*b)^m*L (B i t)
  have hAc (i : Fin m) : ContinuousAt (A i) 0 :=
    continuous_const.continuousAt.mul (hL.comp_of_eq (hBc i).continuousAt (hB0 i))
  have hAre (i : Fin m) : (A i 0).re<0 := by
    dsimp only [A]
    rw [hB0,mul_pow,hζpow,one_mul,hb,
      div_mul_cancel₀ _ hL0]
    norm_num
  have hsmall (i : Fin m) := eventually_norm_one_add_scaled_lt_one hm (hAc i) (hAre i)
  have hsmallAll : ∀ᶠ t : ℝ in 𝓝 0,∀ i : Fin m,0<t→‖1+(t:ℂ)^m*A i t‖<1 :=
    Filter.eventually_all.2 hsmall
  have hAll : ∀ᶠ t in 𝓝 (0:ℝ),0<t→∀ i : Fin m,
      PeriodicPointOfPeriod d (P t) (X i t) (p*q) ∧
        ‖cycleMultiplier d (P t) (X i t) (p*q)‖<1 := by
    filter_upwards [hball,hsame,hsmallAll] with t ht hs hsm ht0 i
    have hfix := hper _ (ht i) (hBne i ht0)
    have hμ := hmul _ (ht i) (hBne i ht0)
    refine ⟨⟨Nat.mul_pos hz.1 hq,?_⟩,?_⟩
    · rw [hs i] at hfix
      exact hfix
    · change ‖cycleMultiplier d (P t) (Z (B i t)) (p*q)‖<1
      rw [← hs i,hμ]
      convert hsm i ht0 using 2
      dsimp [B,A]
      rw [mul_pow]
      ring
  have hsep : ∀ᶠ t in 𝓝 (0:ℝ),∀ i : Fin m,∀ j∈Finset.range (p*q),
      orbitPoint d (P t) (X w₀ t) j=X i t→p∣j :=
    Filter.eventually_all.2 (fun i=>nearby_phase_index_dvd (p*q) hz hPt (hXt w₀) (hXt i))
  have hfinite : ∀ᶠ t in 𝓝 (0:ℝ),0<t→m≤q := by
    filter_upwards [hAll,hsep,hball,hsame] with t ht hs hbT hsameT ht0
    have hposition (i : Fin m) : ∃ k : Fin q,
        orbitPoint d (P t) (X w₀ t) (p*k.val)=X i t := by
      obtain ⟨j,hj⟩ := attracting_cycles_same_orbit hd (ht ht0 w₀).1 (ht ht0 i).1
        (ht ht0 w₀).2 (ht ht0 i).2
      have hmod : orbitPoint d (P t) (X w₀ t) (j%(p*q))=X i t :=
        ((show IsPeriodicPt (criticalIter d (P t)) (p*q) (X w₀ t) from
            (ht ht0 w₀).1.2).iterate_mod_apply j).trans hj
      have hlt := Nat.mod_lt j (Nat.mul_pos hz.1 hq)
      obtain ⟨k,hk⟩ := hs i _ (Finset.mem_range.2 hlt) hmod
      have hkq : k<q := by rw [hk] at hlt;exact Nat.lt_of_mul_lt_mul_left hlt
      exact ⟨⟨k,hkq⟩,by rwa [hk] at hmod⟩
    choose f hf using hposition
    have hfinj : Injective f := by
      intro i j he
      have hxij : X i t=X j t := by rw [← hf i,← hf j,he]
      have H : C (B i t)=C (B j t) := (hsameT i).trans (hsameT j).symm
      exact hBinj t ht0 (hZinj _ (hbT i) _ (hbT j) H hxij)
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hfinj
  obtain ⟨δ,hδ,hδall⟩ := Metric.eventually_nhds_iff_ball.1 hfinite
  exact hδall (δ/2) (mem_ball_zero_iff.2 (by rw [Real.norm_of_nonneg (by positivity)];linarith))
    (by positivity)

end GeneralMultibrot.SatelliteMultiplicity
