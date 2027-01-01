/-
The actual annular chart is holomorphic across each true analytic boundary
after it is parametrized by the checked reflected end transitions.
-/
module
public import GeneralMultibrot.AnalyticRingInterpolation
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Biholomorph

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.AnnularTurnLift GeneralMultibrot.AnnularMarking GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.ActualAnnularAnalyticLift GeneralMultibrot.ActualAnalyticDiskRing
open GeneralMultibrot.ActualAnalyticRingEnds GeneralMultibrot.ActualAnalyticOuterTransition
open GeneralMultibrot.AnalyticStripReflectionBound GeneralMultibrot.AnalyticRingInterpolation
noncomputable section
namespace GeneralMultibrot.ActualRingBoundaryContinuation
set_option maxHeartbeats 1000000

/-- True analytic extension along the closed strip, with actual boundary
parametrization and increasing angular lifts. The physical annulus has
no unverified regularity assumptions; the disk embedding is analytic on
a strictly larger disk. -/
theorem actual_analytic_ring_boundary {m R:ℂ→ℂ} {r ρ h a:ℝ}
    (hr:1<r) (ha:0<a) (haρ:a<ρ)
    (hm:DifferentiableOn ℂ m (ball (0:ℂ) r)) (hi:InjOn m (ball (0:ℂ) r))
    (hmap:MapsTo m (ball (0:ℂ) r) (ball 0 ρ))
    (hKa:m '' closedBall (0:ℂ) 1⊆ball 0 a)
    (D:DiskRingData m ρ h R) :
    ∃ P:ℂ→ℂ,∃ W:Set ℂ,∃ A B:ℝ→ℝ,
      IsOpen W ∧ closedStripBand 0 h⊆W ∧ DifferentiableOn ℂ P W ∧
      EqOn P R (verticalStrip h) ∧
      (∀z∈closedStripBand 0 h,P (z+I)=P z) ∧
      ContDiff ℝ 1 A ∧ ContDiff ℝ 1 B ∧ StrictMono A ∧ StrictMono B ∧
      (∀t:ℝ,A (t+1)=A t+1) ∧ (∀t:ℝ,B (t+1)=B t+1) ∧
      (∀t:ℝ,∃ c>0,HasDerivAt A c t) ∧ (∀t:ℝ,∃ c>0,HasDerivAt B c t) ∧
      (∀t:ℝ,P ((A t:ℂ)*I)=m (annularExp ((t:ℂ)*I))) ∧
      (∀t:ℝ,P ((h:ℂ)+(B t:ℂ)*I)=(ρ:ℂ)*annularExp ((t:ℂ)*I)) := by
  have hh := D.cover.pos
  have hρ : 0<ρ := ha.trans haρ
  obtain ⟨b,hb,F,hFc,hFd,hFi,hFm,hFR,hFa,hFp,hFmono,hFder,hFneg⟩ :=
    actual_inner_transition hr hρ hm hi hmap D
  obtain ⟨c,hc,G,hGc,hGd,hGi,hGm,hGR,hGa,hGp,hGmono,hGder,hGpos⟩ :=
    actual_outer_transition ha haρ hKa D
  let A : ℝ→ℝ := fun t=>(F ((t:ℂ)*I)).im
  let B : ℝ→ℝ := fun t=>(G ((t:ℂ)*I)).im
  have hAc : Continuous A := Complex.continuous_im.comp (hFc.comp (by fun_prop))
  have hBc : Continuous B := Complex.continuous_im.comp (hGc.comp (by fun_prop))
  have hAp : ∀t:ℝ,A (t+1)=A t+1 := by
    intro t
    exact congrArg Complex.im (hFp t)
  have hAd : ContDiff ℝ 1 A := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    have hz : (t:ℂ)*I∈stripBand (-b) b := by
      change -b<((t:ℂ)*I).re ∧ ((t:ℂ)*I).re<b
      simp [hb]
    have hFcd : ContDiffAt ℝ 1 F ((t:ℂ)*I) :=
      ((hFd.analyticAt ((stripBand_open _ _).mem_nhds hz)).contDiffAt : ContDiffAt ℂ 1 F _).restrict_scalars ℝ
    exact Complex.imCLM.contDiff.contDiffAt.comp t (hFcd.comp t (by exact Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const))
  have hBd : ContDiff ℝ 1 B := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    have hz : (t:ℂ)*I∈stripBand (-c) c := by
      change -c<((t:ℂ)*I).re ∧ ((t:ℂ)*I).re<c
      simp [hc]
    have hGcd : ContDiffAt ℝ 1 G ((t:ℂ)*I) :=
      ((hGd.analyticAt ((stripBand_open _ _).mem_nhds hz)).contDiffAt : ContDiffAt ℂ 1 G _).restrict_scalars ℝ
    exact Complex.imCLM.contDiff.contDiffAt.comp t (hGcd.comp t (by exact Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const))
  have hBp : ∀t:ℝ,B (t+1)=B t+1 := by
    intro t
    exact congrArg Complex.im (hGp t)
  have hAs := periodic_real_surjective hAc hAp
  have hBs := periodic_real_surjective hBc hBp
  let S₀ := stripBand (-b) b
  let S₁ := stripBand (-c) c
  let V₀ := F '' S₀
  let V₁ := G '' S₁
  let H₀ := invFunOn F S₀
  let H₁ := invFunOn G S₁
  have hS₀ : IsOpen S₀ := stripBand_open _ _
  have hS₁ : IsOpen S₁ := stripBand_open _ _
  have hV₀ : IsOpen V₀ := TauCeti.isOpen_image_of_differentiableOn_of_injOn hS₀ hFd hFi
  have hV₁ : IsOpen V₁ := TauCeti.isOpen_image_of_differentiableOn_of_injOn hS₁ hGd hGi
  have hH₀ : DifferentiableOn ℂ H₀ V₀ := DifferentiableOn.invFunOn hFd hS₀ hFi
  have hH₁ : DifferentiableOn ℂ H₁ V₁ := DifferentiableOn.invFunOn hGd hS₁ hGi
  have hH₀m : MapsTo H₀ V₀ S₀ := by rintro _ ⟨x,hx,rfl⟩; exact invFunOn_apply_mem hx
  have hH₁m : MapsTo H₁ V₁ S₁ := by rintro _ ⟨x,hx,rfl⟩; exact invFunOn_apply_mem hx
  have hH₀R : ∀z∈V₀,F (H₀ z)=z := by rintro _ ⟨x,hx,rfl⟩; exact invFunOn_apply_eq hx
  have hH₁R : ∀z∈V₁,G (H₁ z)=z := by rintro _ ⟨x,hx,rfl⟩; exact invFunOn_apply_eq hx
  have hax₀ : ∀t:ℝ,(t:ℂ)*I∈S₀ := by
    intro t
    change -b<((t:ℂ)*I).re ∧ ((t:ℂ)*I).re<b
    simp [hb]
  have hax₁ : ∀t:ℝ,(t:ℂ)*I∈S₁ := by
    intro t
    change -c<((t:ℂ)*I).re ∧ ((t:ℂ)*I).re<c
    simp [hc]
  have hV₀axis : ∀w:ℂ,w.re=0→w∈V₀ := by
    intro w hw
    obtain ⟨t,ht⟩ := hAs w.im
    refine ⟨(t:ℂ)*I,hax₀ t,?_⟩
    rw [hFa t]
    apply Complex.ext
    · simp [hw]
    · simpa using ht
  have hV₁axis : ∀w:ℂ,w.re=h→w∈V₁ := by
    intro w hw
    obtain ⟨t,ht⟩ := hBs w.im
    exact ⟨(t:ℂ)*I,hax₁ t,Complex.ext ((hGa t).trans hw.symm) ht⟩
  have hH₀axis : ∀w∈V₀,w.re=0→ ∃t:ℝ,H₀ w=(t:ℂ)*I := by
    intro w hw hwr
    obtain ⟨t,ht⟩ := hAs w.im
    have he : F ((t:ℂ)*I)=w := by
      rw [hFa t]
      apply Complex.ext
      · simp [hwr]
      · simpa using ht
    exact ⟨t,by rw [←he]; exact hFi.leftInvOn_invFunOn (hax₀ t)⟩
  have hH₁axis : ∀w∈V₁,w.re=h→ ∃t:ℝ,H₁ w=(t:ℂ)*I := by
    intro w hw hwr
    obtain ⟨t,ht⟩ := hBs w.im
    have he : G ((t:ℂ)*I)=w := Complex.ext ((hGa t).trans hwr.symm) ht
    exact ⟨t,by rw [←he]; exact hGi.leftInvOn_invFunOn (hax₁ t)⟩
  let W₀ := V₀ ∩ {w:ℂ|w.re<h} ∩ (annularExp ∘ H₀) ⁻¹' ball 0 r
  let W₁ := V₁ ∩ {w:ℂ|0<w.re}
  have hW₀o : IsOpen W₀ := by
    have hcd : ContinuousOn (annularExp ∘ H₀) (V₀∩{w:ℂ|w.re<h}) :=
      (by unfold annularExp; fun_prop : Continuous annularExp).comp_continuousOn
        (hH₀.continuousOn.mono inter_subset_left)
    exact hcd.isOpen_inter_preimage (hV₀.inter (isOpen_lt Complex.continuous_re continuous_const)) isOpen_ball
  have hW₁o : IsOpen W₁ := hV₁.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hW₀axis : ∀w:ℂ,w.re=0→w∈W₀ := by
    intro w hw
    have hv := hV₀axis w hw
    obtain ⟨t,ht⟩ := hH₀axis w hv hw
    refine ⟨⟨hv,by change w.re<h; rw [hw]; exact hh⟩,?_⟩
    change annularExp (H₀ w)∈ball 0 r
    rw [ht,mem_ball_zero_iff,annular_exp_norm]
    simpa using hr
  have hW₁axis : ∀w:ℂ,w.re=h→w∈W₁ := fun w hw=>⟨hV₁axis w hw,by change 0<w.re; rw [hw]; exact hh⟩
  let L₀ := m ∘ annularExp ∘ H₀
  let L₁ : ℂ→ℂ := fun w=>(ρ:ℂ)*annularExp (H₁ w)
  have hEd : DifferentiableOn ℂ annularExp univ := fun z _=>
    (annularExp_deriv z).differentiableAt.differentiableWithinAt
  have hL₀d : DifferentiableOn ℂ L₀ W₀ := hm.comp
    (hEd.comp (hH₀.mono (show W₀⊆V₀ from fun z hz=>hz.1.1)) (fun _ _=>mem_univ _)) (fun z hz=>hz.2)
  have hL₁d : DifferentiableOn ℂ L₁ W₁ := (differentiableOn_const (ρ:ℂ)).mul
    (hEd.comp (hH₁.mono (show W₁⊆V₁ from inter_subset_left)) (fun _ _=>mem_univ _))
  have hR₀ : ∀w∈W₀,0<w.re→R w=L₀ w := by
    intro w hw hwr
    have hu := hH₀m hw.1.1
    have he := hH₀R w hw.1.1
    have hpos : 0<(H₀ w).re := by
      by_contra! hn
      rcases lt_or_eq_of_le hn with hn|hn
      · have hneg := hFneg _ ⟨hu.1,hn⟩
        rw [he] at hneg
        linarith
      · have heq : H₀ w=(((H₀ w).im:ℝ):ℂ)*I := by
          apply Complex.ext <;> simp [hn]
        have hzero := congrArg Complex.re (hFa (H₀ w).im)
        simp at hzero
        rw [←heq,he] at hzero
        linarith
    have href := hFR _ ⟨hpos,hu.2⟩
    rw [he] at href
    exact href
  have hR₁ : ∀w∈W₁,w.re<h→R w=L₁ w := by
    intro w hw hwr
    have hu := hH₁m hw.1
    have he := hH₁R w hw.1
    have hneg : (H₁ w).re<0 := by
      by_contra! hn
      rcases lt_or_eq_of_le hn with hn|hn
      · have hpos := hGpos _ ⟨hn,hu.2⟩
        rw [he] at hpos
        linarith
      · have heq : H₁ w=(((H₁ w).im:ℝ):ℂ)*I := by
          apply Complex.ext <;> simp [hn.symm]
        have hzero := hGa (H₁ w).im
        rw [←heq,he] at hzero
        linarith
    have href := hGR _ ⟨hu.1,hneg⟩
    rw [he] at href
    exact href
  let P : ℂ→ℂ := fun w=>if w.re≤0 then L₀ w else if h≤w.re then L₁ w else R w
  have hP₀ : EqOn P L₀ W₀ := by
    intro w hw
    by_cases he:w.re≤0
    · simp [P,he]
    · have hwr : w.re<h := hw.1.2
      simp [P,he,not_le_of_gt hwr,hR₀ w hw (lt_of_not_ge he)]
  have hP₁ : EqOn P L₁ W₁ := by
    intro w hw
    by_cases he:h≤w.re
    · simp [P,not_le_of_gt (show 0<w.re from hw.2),he]
    · simp [P,not_le_of_gt (show 0<w.re from hw.2),he,hR₁ w hw (lt_of_not_ge he)]
  have hPmid : EqOn P R (verticalStrip h) := by
    intro w hw; simp [P,not_le_of_gt hw.1,not_le_of_gt hw.2]
  let W := W₀ ∪ verticalStrip h ∪ W₁
  have hWo : IsOpen W := (hW₀o.union (stripBand_open 0 h)).union hW₁o
  have hWcov : closedStripBand 0 h⊆W := by
    intro w hw
    rcases lt_or_eq_of_le hw.1 with hp|hz
    · rcases lt_or_eq_of_le hw.2 with hlt|he
      · exact Or.inl (Or.inr ⟨hp,hlt⟩)
      · exact Or.inr (hW₁axis w he)
    · exact Or.inl (Or.inl (hW₀axis w hz.symm))
  have hPd : DifferentiableOn ℂ P W := by
    intro w hw
    rcases hw with (hw|hw)|hw
    · exact ((hL₀d.congr hP₀).differentiableAt (hW₀o.mem_nhds hw)).differentiableWithinAt
    · exact ((D.cover.holo.congr hPmid).differentiableAt ((stripBand_open 0 h).mem_nhds hw)).differentiableWithinAt
    · exact ((hL₁d.congr hP₁).differentiableAt (hW₁o.mem_nhds hw)).differentiableWithinAt
  have hPL : ∀t:ℝ,P ((A t:ℂ)*I)=m (annularExp ((t:ℂ)*I)) := by
    intro t
    have hax : (((A t:ℂ)*I):ℂ).re=0 := by simp
    rw [hP₀ (hW₀axis _ hax)]
    change m (annularExp (H₀ ((A t:ℂ)*I)))=_
    rw [←hFa t]
    dsimp only [H₀,S₀]
    rw [hFi.leftInvOn_invFunOn (hax₀ t)]
  have hPR : ∀t:ℝ,P ((h:ℂ)+(B t:ℂ)*I)=(ρ:ℂ)*annularExp ((t:ℂ)*I) := by
    intro t
    have hg : G ((t:ℂ)*I)=(h:ℂ)+(B t:ℂ)*I := by
      apply Complex.ext
      · simpa using hGa t
      · simp [B]
    rw [hP₁ (hW₁axis _ (by simp))]
    change (ρ:ℂ)*annularExp (H₁ ((h:ℂ)+(B t:ℂ)*I))=_
    rw [←hg]
    dsimp only [H₁,S₁]
    rw [hGi.leftInvOn_invFunOn (hax₁ t)]
  have hPper : ∀w∈closedStripBand 0 h,P (w+I)=P w := by
    intro w hw
    rcases lt_or_eq_of_le hw.1 with hp|hz
    · rcases lt_or_eq_of_le hw.2 with hlt|he
      · have hw' : w∈verticalStrip h := ⟨hp,hlt⟩
        have hwI : w+I∈verticalStrip h := by simpa [verticalStrip] using hw'
        rw [hPmid hwI,hPmid hw',D.cover.period w hw']
      · obtain ⟨t,ht⟩ := hBs w.im
        have hwEq : w=(h:ℂ)+(B t:ℂ)*I := by apply Complex.ext <;> simp [he,ht]
        rw [hwEq,show (h:ℂ)+(B t:ℂ)*I+I=(h:ℂ)+(B (t+1):ℂ)*I by rw [hBp]; push_cast; ring,
          hPR,hPR]
        rw [show (((t+1:ℝ):ℂ)*I)=(t:ℂ)*I+I by push_cast; ring,annularExp_period]
    · obtain ⟨t,ht⟩ := hAs w.im
      have hwEq : w=(A t:ℂ)*I := by apply Complex.ext <;> simp [hz.symm,ht]
      rw [hwEq,show (A t:ℂ)*I+I=(A (t+1):ℂ)*I by rw [hAp]; push_cast; ring,hPL,hPL]
      rw [show (((t+1:ℝ):ℂ)*I)=(t:ℂ)*I+I by push_cast; ring,annularExp_period]
  exact ⟨P,W,A,B,hWo,hWcov,hPd,hPmid,hPper,hAd,hBd,hFmono,hGmono,hAp,hBp,hFder,hGder,hPL,hPR⟩

end GeneralMultibrot.ActualRingBoundaryContinuation
