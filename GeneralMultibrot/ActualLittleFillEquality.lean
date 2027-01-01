/-
Exact equality of two genuine unicritical little fills, once the
old fill is contained in the new actual source, via a real harmonic
separator on the true physical annulus between old K and the new
target. The comparison is a strict maximum-principle inequality,
not a modulus or local-connectivity assumption.
-/
module
public import GeneralMultibrot.ActualLittleFillPreimageEquality
public import GeneralMultibrot.LocalRealMaximum
@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualLittleFillPreimageEquality
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.LocalRealMaximum
namespace GeneralMultibrot.ActualLittleFillEquality
set_option maxHeartbeats 1500000

/-- A continuous harmonic separator represented locally by holomorphic
real parts. Its existence on the actual full annulus is the only
remaining analytic input; the comparison does not assume straightening. -/
structure AnnularSeparator (K V : Set ℂ) (h : ℂ→ℝ) : Prop where
  cont : ContinuousOn h (closure V)
  zeroK : ∀ z∈K,h z=0
  oneFr : ∀ z∈frontier V,h z=1
  strict : ∀ z∈V \ K,0<h z ∧ h z<1
  localReal : LocalRealPartOn h (V \ K)

/-- A genuine full preimage identity in U, plus the annular separator,
forces every orbit trapped in U to remain in K. -/
theorem little_fill_eq_of_annular_separator {d n : ℕ} {c : ℂ}
    (L : LittleReturn d c n) {K : Set ℂ} (hKcl : IsClosed K)
    (hKne : K.Nonempty)
    (hKU : K⊆L.U)
    (hInv : MapsTo ((criticalIter d c)^[n]) K K)
    (hFull : L.U ∩ (((criticalIter d c)^[n]) ⁻¹' K)=K)
    {h : ℂ→ℝ} (H : AnnularSeparator K L.V h) :
    littleFill L=K := by
  let F := (criticalIter d c)^[n]
  let D := L.U \ K
  have hF := return_continuous d c n
  have hFhol := iterate_holo d c n
  have hUV : L.U⊆L.V := subset_closure.trans L.closureIn
  have hKV : K⊆L.V := hKU.trans hUV
  have hDo : IsOpen D := L.Uopen.sdiff hKcl
  have hDb : Bornology.IsBounded D := L.compactClosure.isBounded.subset (sdiff_subset.trans subset_closure)
  have hDUcl : closure D⊆closure L.U := closure_mono sdiff_subset
  have hDUV : closure D⊆L.V := hDUcl.trans L.closureIn
  have hDmap : MapsTo F D (L.V \ K) := by
    intro z hz
    refine ⟨L.maps hz.1,?_⟩
    intro hzK
    have hzFull : z∈L.U∩F ⁻¹' K := ⟨hz.1,hzK⟩
    exact hz.2 (hFull ▸ hzFull)
  have hDsub : D⊆L.V \ K := fun z hz=>⟨hUV hz.1,hz.2⟩
  have hFcl : MapsTo F (closure L.U) (closure L.V) := by
    intro z hz
    exact closure_mono L.maps.image_subset
      (image_closure_subset_closure_image hF ⟨z,hz,rfl⟩)
  have hFclD : MapsTo F (closure D) (closure L.V) :=
    fun _ hz=>hFcl (hDUcl hz)
  -- h is nonnegative and strictly below one on the whole compact
  -- closure of the new source, not just on its boundary.
  have hHrange : ∀ z∈L.V,0≤h z∧h z<1 := by
    intro z hz
    by_cases hzK : z∈K
    · rw [H.zeroK z hzK]; exact ⟨le_rfl,zero_lt_one⟩
    · exact ⟨(H.strict z ⟨hz,hzK⟩).1.le,(H.strict z ⟨hz,hzK⟩).2⟩
  obtain ⟨x,hx,hmax⟩ := L.compactClosure.exists_isMaxOn
    (hKne.mono (hKU.trans subset_closure))
    (H.cont.mono (L.closureIn.trans subset_closure))
  let q := h x
  have hq0 : 0≤q := (hHrange x (L.closureIn hx)).1
  have hq1 : q<1 := (hHrange x (L.closureIn hx)).2
  let v : ℂ→ℝ := fun z=>h z-q*h (F z)
  have hVcont : ContinuousOn v (closure D) :=
    (H.cont.mono (hDUV.trans subset_closure)).sub
      (continuousOn_const.mul (H.cont.comp hF.continuousOn hFclD))
  have hVloc : LocalRealPartOn v D := by
    intro z hz
    obtain ⟨O,hOo,hzO,hOD,g,hgd,hg⟩ := H.localReal z (hDsub hz)
    obtain ⟨P,hPo,hFzP,hPD,k,hkd,hk⟩ := H.localReal (F z) (hDmap hz)
    let N := D∩(O∩F ⁻¹' P)
    have hNo : IsOpen N := hDo.inter (hOo.inter (hPo.preimage hF))
    have hzN : z∈N := ⟨hz,hzO,hFzP⟩
    let f : ℂ→ℂ := fun w=>g w - (q:ℂ) * k (F w)
    have hgN : DifferentiableOn ℂ g N := hgd.mono (show N⊆O from fun _ hw=>hw.2.1)
    have hkN : DifferentiableOn ℂ (fun w=>k (F w)) N :=
      hkd.comp hFhol.differentiableOn (show MapsTo F N P from fun _ hw=>hw.2.2)
    have hfd : DifferentiableOn ℂ f N := hgN.sub (hkN.const_mul (q:ℂ))
    refine ⟨N,hNo,hzN,inter_subset_left,f,hfd,?_⟩
    intro w hw
    dsimp [v,f]
    rw [hg w hw.2.1,hk (F w) hw.2.2]
    simp
  have hFr : ∀ z∈frontier D,v z≤0 := by
    intro z hz
    have hzcl : z∈closure D := hz.1
    by_cases hzK : z∈K
    · dsimp [v]; rw [H.zeroK z hzK,H.zeroK (F z) (hInv hzK)]
      simp
    · have hzU : z∉L.U := by
        intro hz'
        exact hz.2 (hDo.interior_eq.symm ▸ (⟨hz',hzK⟩ : z∈D))
      have hzFrU : z∈frontier L.U := by
        rw [L.Uopen.frontier_eq]
        exact ⟨hDUcl hzcl,hzU⟩
      have hFfr : F z∈frontier L.V := by
        rw [L.Vopen.frontier_eq]
        exact ⟨hFclD hzcl,L.frontierAvoid z hzFrU⟩
      have hm : h z≤q := hmax (hDUcl hzcl)
      dsimp [v]; rw [H.oneFr _ hFfr,mul_one]
      exact sub_nonpos.mpr hm
  have hCompare₀ := localRealPart_le_on_closure hDo hDb hVcont hVloc hFr
  have hCompare : ∀ z∈L.U,h z≤q*h (F z) := by
    intro z hz
    by_cases hzK : z∈K
    · rw [H.zeroK z hzK,H.zeroK (F z) (hInv hzK),mul_zero]
    · exact sub_nonpos.mp (hCompare₀ z (subset_closure (⟨hz,hzK⟩ : z∈D)))
  -- Iterating the strict comparison along any new trapped orbit forces
  -- its separator value to vanish. This identifies the filled set.
  apply subset_antisymm
  · intro z hz
    have horb (m : ℕ) : F^[m] z∈L.U := hz m
    have hIt (m : ℕ) : h z≤q^m*h (F^[m] z) := by
      induction m with
      | zero => simp
      | succ m ih =>
        have hm := hCompare (F^[m] z) (horb m)
        calc
          h z≤q^m*h (F^[m] z) := ih
          _≤q^m*(q*h (F (F^[m] z))) := mul_le_mul_of_nonneg_left hm (pow_nonneg hq0 _)
          _=q^(m+1)*h (F^[m+1] z) := by rw [pow_succ,iterate_succ_apply']; ring
    have hPow (m : ℕ) : h z≤q^m := by
      calc
        h z≤q^m*h (F^[m] z) := hIt m
        _≤q^m*1 := mul_le_mul_of_nonneg_left ((hHrange _ (hUV (horb m))).2.le) (pow_nonneg hq0 _)
        _=q^m := mul_one _
    have hzero : h z≤0 := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1) hPow
    by_contra hzne
    exact (not_le_of_gt (H.strict z ⟨hUV (littleFill_subset_U L hz),hzne⟩).1) hzero
  · intro z hz j
    exact hKU ((hInv.iterate j) hz)

/-- Exact old/new filled-set equality using the already checked
degree-based complete-invariance theorem and the physical separator. -/
theorem actual_old_new_little_fill_eq {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {c : ℂ} (L₁ L₂ : LittleReturn d c n)
    (hU₁ : L₁.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L₁.V) 0)
    (hU₂ : L₂.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L₂.V) 0)
    (hVc₁ : IsPreconnected L₁.V) (hVc₂ : IsPreconnected L₂.V)
    (hVb₁ : Bornology.IsBounded L₁.V) (hVb₂ : Bornology.IsBounded L₂.V)
    (hVf₁ : IsPreconnected L₁.Vᶜ) (hVf₂ : IsPreconnected L₂.Vᶜ)
    (hSkip₁ : ∀ z∈L₁.U,∀ i:ℕ,0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (hSkip₂ : ∀ z∈L₂.U,∀ i:ℕ,0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (h0 : (0:ℂ)∈littleFill L₁) (hSub : littleFill L₁⊆L₂.U)
    {h : ℂ→ℝ} (H : AnnularSeparator (littleFill L₁) L₂.V h) :
    littleFill L₂=littleFill L₁ := by
  apply little_fill_eq_of_annular_separator L₂ (littleFill_isCompact L₁).isClosed ⟨0,h0⟩
    hSub (fun _ hz=>littleFill_return_invariant L₁ hz)
    (old_little_fill_complete_in_new_source hd hn L₁ L₂ hU₁ hU₂ hVc₁ hVc₂ hVb₁ hVb₂ hVf₁ hVf₂
      hSkip₁ hSkip₂ h0 hSub) H

end GeneralMultibrot.ActualLittleFillEquality
