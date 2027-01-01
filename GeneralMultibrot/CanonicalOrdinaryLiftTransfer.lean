/-
Private general-degree Multibrot. Actual cross-surface holomorphic
universal-cover lift of a map equal to the identity near a marked
continuum. The exact low ideal-boundary correspondence is derived from
the common ordinary exterior logarithm, its reflected inverse, and the
true global covering lift. No LC of the continuum, no assumed physical
boundary extension, and no univalence of the cross-surface map.
-/
module
public import GeneralMultibrot.CanonicalOrdinaryReflection
public import GeneralMultibrot.AnalyticRingInterpolation

@[expose] public section
open Set Filter Topology Metric Function Complex
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.CanonicalDeckStrip

namespace ReflectedOrdinaryEnd
variable {θ P : ℂ→ℂ} {h : ℝ} (R : ReflectedOrdinaryEnd θ P h)

theorem b_surj : Surjective R.b := by
  let A : ℝ→ℝ := fun x=> -R.b x/(2*π)
  have hc : Continuous A := R.bc.neg.div_const _
  have hp : ∀ x,A (x+1)=A x+1 := by
    intro x
    dsimp [A]
    rw [R.bp]
    field_simp
    ring
  have hs := GeneralMultibrot.AnalyticRingInterpolation.periodic_real_surjective hc hp
  intro y
  obtain ⟨x,hx⟩ := hs (-y/(2*π))
  dsimp [A] at hx
  exact ⟨x,neg_injective ((div_left_inj' Real.two_pi_pos.ne').mp hx)⟩

lemma int_shift {z : ℂ} (hz : z∈S h) (n : ℤ) :
    R.l (z+n)=R.l z-(n:ℂ)*(2*π*I) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
      have he := R.lp (z+n) (CanonicalIdeal.add_mem hz n)
      push_cast at he ih ⊢
      rw [show z+(n+1:ℂ)=(z+n)+1 by ring,he,ih]
      ring
  | pred n ih =>
      have he := R.lp (z+(-n-1:ℤ)) (CanonicalIdeal.add_mem hz (-n-1))
      push_cast at he ih ⊢
      rw [show z+(-(n:ℂ)-1)+1=z+(-(n:ℂ)) by ring] at he
      rw [ih] at he
      linear_combination -he

lemma axis_mem (x : ℝ) : (x:ℂ)∈idealBand R.ρ := by
  exact ⟨by simp [show -R.ρ<0 by linarith [R.ρpos]],by simpa using R.ρpos⟩

lemma low_mem {z : ℂ} (hz : z∈S R.ρ) : z∈S h :=
  ⟨hz.1,hz.2.trans R.ρlt⟩

lemma low_band {z : ℂ} (hz : z∈S R.ρ) : z∈idealBand R.ρ :=
  ⟨(neg_lt_zero.mpr R.ρpos).trans hz.1,hz.2⟩

lemma axis_image (x : ℝ) : (x:ℂ)*I∈R.L '' idealBand R.ρ := by
  obtain ⟨y,hy⟩ := R.b_surj x
  exact ⟨(y:ℂ),R.axis_mem y,by rw [R.ax,hy]⟩

lemma positive_image_inverse {w z : ℂ} (hw : w∈idealBand R.ρ)
    (he : R.L w=z) (hz : 0<z.re) : w∈S R.ρ := by
  refine ⟨?_,hw.2⟩
  by_contra! hn
  rcases hn.eq_or_lt with h0|hneg
  · have e : w=(w.re:ℂ) := by
      apply Complex.ext
      · simp
      · simp [h0]
    rw [e,R.ax] at he
    have hh := congrArg Complex.re he
    simp at hh
    linarith
  · have hh := R.Ln w hw hneg
    rw [he] at hh
    linarith

/-- The reflected injective log has a uniform right collar in its image,
with actual inverse lying on the chosen low side. This is a finite
compact-axis segment plus the exact deck shift, not a global boundary
continuity argument. -/
theorem low_log_image : ∃ δ>0,∀ z : ℂ,0<z.re→z.re<δ→∃ w∈S R.ρ,R.l w=z := by
  let U := R.L '' idealBand R.ρ
  have hU : IsOpen U := TauCeti.isOpen_image_of_differentiableOn_of_injOn
    (idealBand_open _) R.Ld R.Li
  let K : Set ℂ := Icc 0 0 ×ℂ Icc 0 (2*π)
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hKU : K⊆U := by
    intro z hz
    have hz0 : z.re=0 := le_antisymm hz.1.2 hz.1.1
    have e : z=(z.im:ℂ)*I := by apply Complex.ext <;> simp [hz0]
    rw [e]
    exact R.axis_image z.im
  obtain ⟨δ,hδ,hδU⟩ := hK.exists_thickening_subset_open hU hKU
  refine ⟨δ,hδ,fun z hz hzd=>?_⟩
  obtain ⟨n,hn⟩ := CanonicalDeckStrip.exists_shift z
  let z' := z+n*(2*π*I)
  have hzr : z'.re=z.re := by simp [z']
  have hzK : (z'.im:ℂ)*I∈K := by
    change ((z'.im:ℂ)*I).re∈Icc 0 0 ∧ ((z'.im:ℂ)*I).im∈Icc 0 (2*π)
    simpa [z'] using hn
  have hdist : dist z' ((z'.im:ℂ)*I)<δ := by
    rw [dist_eq_norm,show z'-(z'.im:ℂ)*I=(z'.re:ℂ) by linear_combination (Complex.re_add_im z').symm,
      norm_real,Real.norm_of_nonneg (hzr.symm ▸ hz.le),hzr]
    exact hzd
  obtain ⟨w,hw,he⟩ := hδU (Metric.mem_thickening_iff.mpr ⟨_,hzK,hdist⟩)
  have hw' : w∈S R.ρ := R.positive_image_inverse hw he (hzr.symm ▸ hz)
  have he' : R.l w=z' := (R.Le hw').symm.trans he
  refine ⟨w+n,CanonicalIdeal.add_mem hw' n,?_⟩
  rw [R.int_shift (R.low_mem hw') n,he']
  dsimp [z']
  ring

end ReflectedOrdinaryEnd

/-- Actual cross-level map with the precise lower ideal marking. The
same physical hole is used on both surfaces; choose one permitted deck
normalization so that the shared ordinary log is exactly equal, and
then construct the genuine global lift. -/
theorem actual_ordinary_marked_lift {A Y Y' : Set ℂ}
    {φ θ P P' J : ℂ→ℂ} {h h' : ℝ}
    (E : ExteriorPair A φ θ) (hY : Y⊆Aᶜ) (hY' : Y'⊆Aᶜ)
    (U : UniversalEnd Y (𝓝ˢ A) θ P h)
    (U' : UniversalEnd Y' (𝓝ˢ A) θ P' h')
    (Jd : DifferentiableOn ℂ J Y) (Jm : MapsTo J Y Y')
    {O : Set ℂ} (hO : O∈𝓝ˢ A) (Jid : ∀ z∈O∩Y,J z=z) :
    ∃ T : ℂ→ℂ, DifferentiableOn ℂ T (S h) ∧ MapsTo T (S h) (S h') ∧
      (∀ z∈S h,P' (T z)=J (P z)) ∧
      (∀ z∈S h,T (z+1)=T z+1) ∧
      ∃ b b' k : ℝ→ℝ, Continuous k ∧ StrictMono k ∧ Surjective k ∧
        (∀ x,b' (k x)=b x) ∧ (∀ x,k (x+1)=k x+1) ∧
        (∀ x : ℝ,Tendsto T (𝓝[S h] (x:ℂ)) (𝓝 (k x:ℂ))) ∧
        (∀ x : ℝ,Tendsto (θ∘P) (𝓝[S h] (x:ℂ)) (𝓝 (exp ((b x:ℂ)*I)))) ∧
        (∀ x : ℝ,Tendsto (θ∘P') (𝓝[S h'] (x:ℂ)) (𝓝 (exp ((b' x:ℂ)*I)))) := by
  classical
  obtain ⟨R⟩ := actual_ordinary_reflected_log E hY U
  obtain ⟨R'⟩ := actual_ordinary_reflected_log E hY' U'
  let B := idealBand R'.ρ
  let V := R'.L '' B
  let G := invFunOn R'.L B
  have hV : IsOpen V := TauCeti.isOpen_image_of_differentiableOn_of_injOn
    (idealBand_open _) R'.Ld R'.Li
  obtain ⟨hGR,Gd⟩ := CanonicalQuadCore.inv_holo (idealBand_open R'.ρ) R'.Ld R'.Li
  have hGm : MapsTo G V B := fun z hz=>(hGR z hz).1
  have hGL : ∀ z∈V,R'.L (G z)=z := fun z hz=>(hGR z hz).2
  have hLG : ∀ w∈B,G (R'.L w)=w := R'.Li.leftInvOn_invFunOn
  obtain ⟨δ,hδ,hδL⟩ := R'.low_log_image
  obtain ⟨e,he,hLow⟩ := R.low δ hδ
  obtain ⟨e',he',hO'⟩ := U.af.low O hO
  let τ := min R.ρ (min e e')/2
  have hτ : 0<τ := half_pos (lt_min R.ρpos (lt_min he he'))
  have hτR : τ<R.ρ := (half_lt_self (lt_min R.ρpos (lt_min he he'))).trans_le (min_le_left _ _)
  have hτe : τ<e := (half_lt_self (lt_min R.ρpos (lt_min he he'))).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hτe' : τ<e' := (half_lt_self (lt_min R.ρpos (lt_min he he'))).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hτh : τ<h := hτR.trans R.ρlt
  have hτm : S τ⊆S h := fun _ hz=>⟨hz.1,hz.2.trans hτh⟩
  let D : ℂ→ℂ := G ∘ R.l
  have hlV : MapsTo R.l (S τ) V := by
    intro z hz
    obtain ⟨w,hw,hwz⟩ := hδL (R.l z) (R.lpos z (hτm hz)) (hLow z (hτm hz) (hz.2.trans hτe))
    exact ⟨w,R'.low_band hw,(R'.Le hw).trans hwz⟩
  have Dd : DifferentiableOn ℂ D (S τ) := Gd.comp (R.ld.mono hτm) hlV
  have Dm' : MapsTo D (S τ) (S R'.ρ) := fun z hz=>
    R'.positive_image_inverse (hGm (hlV hz)) (hGL _ (hlV hz)) (R.lpos z (hτm hz))
  have Dm : MapsTo D (S τ) (S h') := fun _ hz=>R'.low_mem (Dm' hz)
  have hlog : ∀ z∈S τ,R'.l (D z)=R.l z := fun z hz=>
    (R'.Le (Dm' hz)).symm.trans (hGL _ (hlV hz))
  have hPhys : ∀ z∈S τ,P' (D z)=J (P z) := by
    intro z hz
    have h1 := congrArg exp (hlog z hz)
    rw [R'.le _ (Dm hz),R.le _ (hτm hz)] at h1
    have hzP := U.af.maps (hτm hz)
    have he := Jid _ ⟨hO' z (hτm hz) (hz.2.trans hτe'),hzP⟩
    rw [he,← E.right _ (hY' (U'.af.maps (Dm hz))),← E.right _ (hY hzP),h1]
  let x₀ : ℂ := (τ/2:ℝ)*I
  have hx₀ : x₀∈S τ := by
    change 0<x₀.im ∧ x₀.im<τ
    simp [x₀,hτ]
  obtain ⟨T,Td,Tm,Tp,T0⟩ := U'.af.lift (S h) (isOpen_S h) (convex_S h)
    (J∘P) (Jd.comp U.af.diff U.af.maps) (Jm.comp U.af.maps)
    x₀ (hτm hx₀) (D x₀) (Dm hx₀) (hPhys x₀ hx₀)
  have hTD : ∀ z∈S τ,T z=D z := U'.af.uniq (convex_S τ).isPreconnected
    (Td.continuousOn.mono hτm) Dd.continuousOn (Tm.comp hτm)
    (fun z hz=>(Tp z (hτm hz)).trans (hPhys z hz).symm) hx₀ T0
  have hDeckD : ∀ z∈S τ,D (z+1)=D z+1 := by
    intro z hz
    have hh : z+1∈S τ := by simpa using CanonicalIdeal.add_mem hz 1
    have hdz : D z+1∈S R'.ρ := by simpa using CanonicalIdeal.add_mem (Dm' hz) 1
    apply R'.Li (R'.low_band (Dm' hh)) (R'.low_band hdz)
    rw [R'.Le (Dm' hh),R'.Le hdz,hlog _ hh,R.lp _ (hτm hz),R'.lp _ (Dm hz),hlog z hz]
  have hDeck : ∀ z∈S h,T (z+1)=T z+1 := U'.af.uniq (convex_S h).isPreconnected
    (Td.continuousOn.comp (by fun_prop) (fun z hz=>by simpa using CanonicalIdeal.add_mem hz 1))
    (Td.continuousOn.add continuousOn_const)
    (fun z hz=>Tm (by simpa using CanonicalIdeal.add_mem hz 1))
    (fun z hz=>by
      rw [Tp _ (by simpa using CanonicalIdeal.add_mem hz 1),U'.af.period _ (Tm hz),Tp z hz]
      change J (P (z+1))=J (P z)
      rw [U.af.period z hz]) (hτm hx₀)
    (by rw [hTD _ (by simpa using CanonicalIdeal.add_mem hx₀ 1),hTD _ hx₀,hDeckD _ hx₀])
  let k : ℝ→ℝ := fun x=>(G (R.L (x:ℂ))).re
  have hAxV : ∀ x : ℝ,R.L (x:ℂ)∈V := fun x=>by rw [R.ax]; exact R'.axis_image _
  have hkC : Continuous k := by
    dsimp [k]
    exact continuous_re.comp (Gd.continuousOn.comp_continuous (R.Lc.comp continuous_ofReal) hAxV)
  have hkAx : ∀ x : ℝ,G (R.L (x:ℂ))=(k x:ℂ) := by
    intro x
    have hB := hGm (hAxV x)
    have hE := hGL _ (hAxV x)
    have hzero : (G (R.L (x:ℂ))).im=0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg|hpos
      · have he := R'.Ln _ hB hneg
        rw [hE,R.ax] at he
        simpa using he
      · have hmem : G (R.L (x:ℂ))∈S R'.ρ := ⟨hpos,hB.2⟩
        have he := R'.lpos _ (R'.low_mem hmem)
        rw [← R'.Le hmem,hE,R.ax] at he
        simpa using he
    apply Complex.ext
    · simp [k]
    · simpa using hzero
  have hkEq : ∀ x,R'.b (k x)=R.b x := by
    intro x
    have he := hGL _ (hAxV x)
    rw [hkAx x,R'.ax,R.ax] at he
    simpa using congrArg Complex.im he
  have hkM : StrictMono k := by
    intro x y hxy
    by_contra! hn
    have he := R'.ba.antitone hn
    rw [hkEq x,hkEq y] at he
    exact (not_le_of_gt (R.ba hxy)) he
  have hkS : Surjective k := by
    intro y
    obtain ⟨x,hx⟩ := R.b_surj (R'.b y)
    exact ⟨x,R'.ba.injective ((hkEq x).trans hx)⟩
  have hkP : ∀ x,k (x+1)=k x+1 := fun x=>R'.ba.injective (by
    rw [hkEq,R'.bp,hkEq,R.bp])
  have hLlim (x : ℝ) : Tendsto R.l (𝓝[S h] (x:ℂ)) (𝓝 (R.L (x:ℂ))) := by
    have hev : ∀ᶠ z in 𝓝[S h] (x:ℂ),z∈S R.ρ := by
      filter_upwards [self_mem_nhdsWithin,
        (continuous_im.continuousAt.tendsto.eventually (gt_mem_nhds (show (x:ℂ).im<R.ρ by simpa using R.ρpos))).filter_mono nhdsWithin_le_nhds]
        with z hz hzi
      exact ⟨hz.1,hzi⟩
    exact (R.Lc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono (fun z hz=>R.Le hz))
  have hTLim (x : ℝ) : Tendsto T (𝓝[S h] (x:ℂ)) (𝓝 (k x:ℂ)) := by
    have hev : ∀ᶠ z in 𝓝[S h] (x:ℂ),z∈S τ := by
      filter_upwards [self_mem_nhdsWithin,
        (continuous_im.continuousAt.tendsto.eventually (gt_mem_nhds (show (x:ℂ).im<τ by simpa using hτ))).filter_mono nhdsWithin_le_nhds]
        with z hz hzi
      exact ⟨hz.1,hzi⟩
    have hlV' : Tendsto R.l (𝓝[S h] (x:ℂ)) (𝓝[V] (R.L (x:ℂ))) :=
      tendsto_nhdsWithin_iff.mpr ⟨hLlim x,hev.mono fun _ hz=>hlV hz⟩
    have he := (Gd.continuousOn _ (hAxV x)).tendsto.comp hlV'
    change Tendsto D (𝓝[S h] (x:ℂ)) (𝓝 (G (R.L (x:ℂ)))) at he
    rw [hkAx x] at he
    exact he.congr' (hev.mono (fun z hz=>(hTD z hz).symm))
  have endLim {θ P : ℂ→ℂ} {h : ℝ} (W : ReflectedOrdinaryEnd θ P h) (x : ℝ) :
      Tendsto (θ∘P) (𝓝[S h] (x:ℂ)) (𝓝 (exp ((W.b x:ℂ)*I))) := by
    have hLL : Tendsto W.L (𝓝[S h] (x:ℂ)) (𝓝 (W.L (x:ℂ))) := W.Lc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have he := continuous_exp.continuousAt.tendsto.comp hLL
    rw [W.ax] at he
    refine he.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      (continuous_im.continuousAt.tendsto.eventually (gt_mem_nhds (show (x:ℂ).im<W.ρ by simpa using W.ρpos))).filter_mono nhdsWithin_le_nhds]
      with z hz hzi
    change exp (W.L z)=θ (P z)
    rw [W.Le ⟨hz.1,hzi⟩,W.le z hz]
  exact ⟨T,Td,Tm,Tp,hDeck,R.b,R'.b,k,hkC,hkM,hkS,hkEq,hkP,hTLim,endLim R,endLim R'⟩

end GeneralMultibrot.CanonicalFullContinuum
