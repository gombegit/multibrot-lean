/- Generic fill equality by true harmonic separator. Reconstructed proof draft. -/
module
public import GeneralMultibrot.LocalRealMaximum
public import GeneralMultibrot.CanonicalSingleHoleSeparator
@[expose] public section
open Set Filter Topology Metric Function Complex
noncomputable section
open GeneralMultibrot GeneralMultibrot.LocalRealMaximum
open GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualPrimitiveGenericFillEquality
set_option maxHeartbeats 2800000

structure AnnularSeparator (K V : Set ℂ) (h : ℂ→ℝ) : Prop where
  cont : ContinuousOn h (closure V)
  zeroK : ∀ z∈K,h z=0
  oneFr : ∀ z∈frontier V,h z=1
  strict : ∀ z∈V \ K,0<h z ∧ h z<1
  localReal : LocalRealPartOn h (V \ K)

theorem actual_generic_fill_eq_of_separator {F:ℂ→ℂ}{U V K:Set ℂ}
    (hUo:IsOpen U)(hVo:IsOpen V)(hUc:IsCompact (closure U))(hNest:closure U⊆V)
    (hF:ContinuousOn F (closure U))(hFhol:DifferentiableOn ℂ F U)
    (hMap:MapsTo F U V)(hFr:∀z∈frontier U,F z∉V)
    (hKcl:IsClosed K)(hKne:K.Nonempty)(hKU:K⊆U)(hInv:MapsTo F K K)
    (hFull:U∩F⁻¹'K=K){h:ℂ→ℝ}(H:AnnularSeparator K V h):
    {z:ℂ|∀m:ℕ,F^[m] z∈U}=K:=by
  let D := U \ K
  have hUV : U⊆V := subset_closure.trans hNest
  have hKV : K⊆V := hKU.trans hUV
  have hDo : IsOpen D := hUo.sdiff hKcl
  have hDb : Bornology.IsBounded D := hUc.isBounded.subset (sdiff_subset.trans subset_closure)
  have hDUcl : closure D⊆closure U := closure_mono sdiff_subset
  have hDUV : closure D⊆V := hDUcl.trans hNest
  have hDmap : MapsTo F D (V \ K) := by
    intro z hz
    refine ⟨hMap hz.1,?_⟩
    intro hzK
    have hzFull : z∈U∩F ⁻¹' K := ⟨hz.1,hzK⟩
    exact hz.2 (hFull ▸ hzFull)
  have hDsub : D⊆V \ K := fun z hz=>⟨hUV hz.1,hz.2⟩
  have hFcl : MapsTo F (closure U) (closure V) := by
    intro z hz
    exact closure_mono hMap.image_subset
      (hF.image_closure ⟨z,hz,rfl⟩)
  have hFclD : MapsTo F (closure D) (closure V) :=
    fun _ hz=>hFcl (hDUcl hz)
  -- h is nonnegative and strictly below one on the whole compact
  -- closure of the new source, not just on its boundary.
  have hHrange : ∀ z∈V,0≤h z∧h z<1 := by
    intro z hz
    by_cases hzK : z∈K
    · rw [H.zeroK z hzK]; exact ⟨le_rfl,zero_lt_one⟩
    · exact ⟨(H.strict z ⟨hz,hzK⟩).1.le,(H.strict z ⟨hz,hzK⟩).2⟩
  obtain ⟨x,hx,hmax⟩ := hUc.exists_isMaxOn
    (hKne.mono (hKU.trans subset_closure))
    (H.cont.mono (hNest.trans subset_closure))
  let q := h x
  have hq0 : 0≤q := (hHrange x (hNest hx)).1
  have hq1 : q<1 := (hHrange x (hNest hx)).2
  let v : ℂ→ℝ := fun z=>h z-q*h (F z)
  have hVcont : ContinuousOn v (closure D) :=
    (H.cont.mono (hDUV.trans subset_closure)).sub
      (continuousOn_const.mul (H.cont.comp (hF.mono hDUcl) hFclD))
  have hVloc : LocalRealPartOn v D := by
    intro z hz
    obtain ⟨O,hOo,hzO,hOD,g,hgd,hg⟩ := H.localReal z (hDsub hz)
    obtain ⟨P,hPo,hFzP,hPD,k,hkd,hk⟩ := H.localReal (F z) (hDmap hz)
    let N := D∩(O∩F ⁻¹' P)
    have hNo : IsOpen N := by
      have hDO: IsOpen (D∩O):=hDo.inter hOo
      have hCF:ContinuousOn F (D∩O):=hF.mono (fun w hw=>subset_closure hw.1.1)
      simpa only [N,inter_assoc] using hCF.isOpen_inter_preimage hDO hPo
    have hzN : z∈N := ⟨hz,hzO,hFzP⟩
    let f : ℂ→ℂ := fun w=>g w - (q:ℂ) * k (F w)
    have hgN : DifferentiableOn ℂ g N := hgd.mono (show N⊆O from fun _ hw=>hw.2.1)
    have hkN : DifferentiableOn ℂ (fun w=>k (F w)) N :=
      hkd.comp (hFhol.mono (fun w hw=>hw.1.1)) (show MapsTo F N P from fun _ hw=>hw.2.2)
    have hfd : DifferentiableOn ℂ f N := hgN.sub (hkN.const_mul (q:ℂ))
    refine ⟨N,hNo,hzN,inter_subset_left,f,hfd,?_⟩
    intro w hw
    dsimp [v,f]
    rw [hg w hw.2.1,hk (F w) hw.2.2]
    simp
  have hFrD : ∀ z∈frontier D,v z≤0 := by
    intro z hz
    have hzcl : z∈closure D := hz.1
    by_cases hzK : z∈K
    · dsimp [v]; rw [H.zeroK z hzK,H.zeroK (F z) (hInv hzK)]
      simp
    · have hzU : z∉U := by
        intro hz'
        exact hz.2 (hDo.interior_eq.symm ▸ (⟨hz',hzK⟩ : z∈D))
      have hzFrU : z∈frontier U := by
        rw [hUo.frontier_eq]
        exact ⟨hDUcl hzcl,hzU⟩
      have hFfr : F z∈frontier V := by
        rw [hVo.frontier_eq]
        exact ⟨hFclD hzcl,hFr z hzFrU⟩
      have hm : h z≤q := hmax (hDUcl hzcl)
      dsimp [v]; rw [H.oneFr _ hFfr,mul_one]
      exact sub_nonpos.mpr hm
  have hCompare₀ := localRealPart_le_on_closure hDo hDb hVcont hVloc hFrD
  have hCompare : ∀ z∈U,h z≤q*h (F z) := by
    intro z hz
    by_cases hzK : z∈K
    · rw [H.zeroK z hzK,H.zeroK (F z) (hInv hzK),mul_zero]
    · exact sub_nonpos.mp (hCompare₀ z (subset_closure (⟨hz,hzK⟩ : z∈D)))
  -- Iterating the strict comparison along any new trapped orbit forces
  -- its separator value to vanish. This identifies the filled set.
  apply subset_antisymm
  · intro z hz
    have horb (m : ℕ) : F^[m] z∈U := hz m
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
    exact (not_le_of_gt (H.strict z ⟨hUV (by simpa using hz 0),hzne⟩).1) hzero
  · intro z hz j
    exact hKU ((hInv.iterate j) hz)

end GeneralMultibrot.ActualPrimitiveGenericFillEquality
