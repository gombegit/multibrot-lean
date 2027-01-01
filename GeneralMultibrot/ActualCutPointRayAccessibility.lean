/-
Actual separating-access theorem, every d≥2. Adapted from the
degree-neutral argument of Kaarel Kurik, mandelbrot-mlc commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296, MLC/TnNB.lean, Apache-2.0.
Two actual rays landing in distinct clopen pieces of K∖{v} force an
actual ray landing at v in the intervening angular interval.
-/
module
public import GeneralMultibrot.ActualCutPointShortSemicircle
public import GeneralMultibrot.ActualOrbitPortraitUnlink

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RationalRayLanding GeneralMultibrot.ExteriorCovering
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCutPointShortSemicircle GeneralMultibrot.CutPointSemicircleZeros

namespace GeneralMultibrot.ActualCutPointRayAccessibility
set_option maxHeartbeats 1500000

theorem semicircle_coordinate {θ ρ : ℝ} (hρ : 0<ρ) {ζ : ℂ} (h : ζ∈SC (2*π*θ) ρ) :
    ∃ y : ℝ,|y|<π/2 ∧ ζ=exp ⟨Real.log ρ,y⟩+((2*π*θ:ℝ):ℂ)*I := by
  let η := ζ-((2*π*θ:ℝ):ℂ)*I
  have h1 : η.re=ζ.re := by simp [η]
  have h2 : η.im=ζ.im-2*π*θ := by simp [η]
  have h3 : ‖η‖=ρ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hρ.le,← normSq_eq_norm_sq,normSq_apply,h1,h2,← h.2]
    ring
  have h4 : η≠0 := norm_pos_iff.1 (by rw [h3];exact hρ)
  refine ⟨arg η,abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [h1];exact h.1)),?_⟩
  have h5 : (⟨Real.log ρ,arg η⟩:ℂ)=log η := Complex.ext (by rw [log_re,h3]) (by rw [log_im])
  rw [h5,exp_log h4]
  dsimp [η]
  ring

/-- Genuine ray access between two rays landing in separate pieces of
the connected filled set with a cutpoint removed. -/
theorem actual_ray_between_separate_pieces {d : ℕ} (hd : 2≤d)
    {c v : ℂ} (hc : c∈multibrotSet d) {D : Set ℂ}
    (hv : v∈filledJuliaSet d c) (hDK : D⊆filledJuliaSet d c) (hvD : v∉D)
    (hDclosed : IsClosed (D∪{v})) (hKminus : IsClosed (filledJuliaSet d c\D))
    {a b : ℝ} (hab : a<b) {y y' : ℂ}
    (ha : a∈landingAngles d hd c y) (hb : b∈landingAngles d hd c y')
    (hy : y∈D) (hy' : y'∉D) (hy'v : y'≠v) :
    ∃ θ∈Ioo a b,θ∈landingAngles d hd c v := by
  let C := globalChart d hd
  let χ := fun p : ℂ × ℂ=>globalChi d hd p.1 p.2
  let K := filledJuliaSet d c
  let A := D∪{v}
  let B := K\D
  have hAc : IsClosed A := hDclosed
  have hBc : IsClosed B := hKminus
  have hAn : A.Nonempty := ⟨v,Or.inr rfl⟩
  have hBn : B.Nonempty := ⟨v,hv,hvD⟩
  have hyB : y∉B := fun h=>h.2 hy
  have hy'A : y'∉A := fun h=>h.elim hy' hy'v
  have hy'K : y'∈K := by
    have h := (landing_mem_boundary hd C hc (norm_phaseAngle b) hb).1
    rwa [(isClosed_filledJuliaSet hd c).closure_eq] at h
  have hy'B : y'∈B := ⟨hy'K,hy'⟩
  let u : ℂ→ℝ := fun z=>infDist z A-infDist z B
  have huc : Continuous u := (continuous_infDist_pt _).sub (continuous_infDist_pt _)
  have hzero (z : ℂ) (hz : z∈K) (he : u z=0) : z=v := by
    change infDist z A-infDist z B=0 at he
    by_cases h : z∈D
    · rw [infDist_zero_of_mem (show z∈A from Or.inl h),zero_sub,neg_eq_zero,
        ← hBc.mem_iff_infDist_zero hBn] at he
      exact (he.2 h).elim
    · rw [infDist_zero_of_mem (show z∈B from ⟨hz,h⟩),sub_zero,
        ← hAc.mem_iff_infDist_zero hAn] at he
      exact he.resolve_left h
  have hg : Continuous (fun z : ℂ=>greenPotential d c z) :=
    (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hNear : ∀ ε>0,∃ τ>0,∀ z,greenPotential d c z<τ→u z=0→‖z-v‖<ε := by
    intro ε hε
    let H := greenSet d c (Icc 0 1)∩{z : ℂ | u z=0 ∧ ε≤‖z-v‖}
    have hH : IsCompact H :=
      (isCompact_greenSet hd c (I:=Icc 0 1) isCompact_Icc).inter_right
        ((isClosed_eq huc continuous_const).inter (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))
    rcases H.eq_empty_or_nonempty with he|hNon
    · refine ⟨1,one_pos,fun z hz hu=>?_⟩
      by_contra! h
      exact Set.notMem_empty z (he ▸ (show z∈H from ⟨⟨greenPotential_nonneg d hd c z,hz.le⟩,hu,h⟩))
    · obtain ⟨z₀,hz₀,hmin⟩ := hH.exists_isMinOn hNon hg.continuousOn
      have hG0 : 0<greenPotential d c z₀ := by
        have hnon := greenPotential_nonneg d hd c z₀
        by_contra! h
        have he := le_antisymm h hnon
        have hEq := hzero z₀ ((mem_filledJuliaSet_iff_green hd).2 he) hz₀.2.1
        have h1 := hz₀.2.2
        rw [hEq,sub_self,norm_zero] at h1
        linarith
      refine ⟨min (greenPotential d c z₀) 1,lt_min hG0 one_pos,fun z hz hu=>?_⟩
      by_contra! h
      have hzH : z∈H := ⟨⟨greenPotential_nonneg d hd c z,(hz.trans_le (min_le_right _ _)).le⟩,hu,h⟩
      exact (not_le_of_gt (hz.trans_le (min_le_left _ _))) (hmin hzH)
  let W : ℂ→ℂ := fun ζ=>χ (c,exp ζ)
  have hRay (θ s : ℝ) : W ⟨s,2*π*θ⟩=rayPt χ c (phaseAngle θ) s := by
    dsimp [W]
    unfold rayPt phaseAngle
    congr 2
    rw [Complex.mk_eq_add_mul_I,exp_add,← ofReal_exp]
  have hNy : u y<0 := by
    change infDist y A-infDist y B<0
    rw [infDist_zero_of_mem (show y∈A from Or.inl hy),zero_sub,neg_lt_zero]
    exact (hBc.notMem_iff_infDist_pos hBn).1 hyB
  have hPy : 0<u y' := by
    change 0 < infDist y' A-infDist y' B
    rw [infDist_zero_of_mem hy'B,sub_zero]
    exact (hAc.notMem_iff_infDist_pos hAn).1 hy'A
  have haS : ∃ ρ>0,∀ s,0<s→s<ρ→u (W ⟨s,2*π*a⟩)<0 := by
    have h := (huc.tendsto y).comp ha
    obtain ⟨ρ,hρ,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h.eventually (gt_mem_nhds hNy))
    exact ⟨ρ,hρ,fun s h1 h2=>by rw [hRay];exact hs ⟨h1,h2⟩⟩
  have hbS : ∃ ρ>0,∀ s,0<s→s<ρ→0<u (W ⟨s,2*π*b⟩) := by
    have h := (huc.tendsto y').comp hb
    obtain ⟨ρ,hρ,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h.eventually (lt_mem_nhds hPy))
    exact ⟨ρ,hρ,fun s h1 h2=>by rw [hRay];exact hs ⟨h1,h2⟩⟩
  obtain ⟨ρa,hρa,haS'⟩ := haS
  obtain ⟨ρb,hρb,hbS'⟩ := hbS
  have h2π : 0<2*π := by positivity
  have hWC : ContinuousOn W {ζ : ℂ | 0<ζ.re} := by
    apply C.chi_cont.comp (continuous_const.prodMk continuous_exp).continuousOn
    intro ζ hz
    change Real.exp (greenPotential d c 0)<‖exp ζ‖
    rw [greenPotential_zero_of_mem hd hc,Real.exp_zero,norm_exp]
    exact Real.one_lt_exp_iff.2 hz
  have hSScore : ContinuousOn (fun ζ=>u (W ζ)) {ζ : ℂ | 0<ζ.re} :=
    huc.comp_continuousOn hWC
  obtain ⟨x,hx,ρ,hρ,hSC⟩ := exists_circ hSScore
    (mul_lt_mul_of_pos_left hab h2π) (lt_min hρa hρb)
    (fun s hs hs'=>haS' s hs (hs'.trans_le (min_le_left _ _)))
    (fun s hs hs'=>hbS' s hs (hs'.trans_le (min_le_right _ _)))
  obtain ⟨θ,rfl⟩ : ∃ θ,x=2*π*θ := ⟨x/(2*π),by field_simp⟩
  have hθ : θ∈Icc a b := ⟨le_of_mul_le_mul_left hx.1 h2π,le_of_mul_le_mul_left hx.2 h2π⟩
  let p := phaseAngle θ
  have hp : ‖p‖=1 := norm_phaseAngle θ
  let ψ := logRay χ c p
  have hlim : Tendsto (fun s : ℝ=>ψ (s:ℂ)) atBot (𝓝 v) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨τ,hτ,hNear'⟩ := hNear (ε/3) (by positivity)
    obtain ⟨S₁,hS₁,hShort⟩ := short_logRay_vertical hd hc (ε:=ε/3) (by positivity)
    obtain ⟨S₂,hSmall⟩ := logRay_real_interval_small hd hc (ε:=ε/3) (by positivity) hp
    filter_upwards [Iic_mem_atBot (min (min S₁ S₂) (min (Real.log τ-1) (Real.log ρ-1)))] with s hs
    have hs1 : s≤S₁ := hs.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hs2 : s≤S₂ := hs.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hs3 : s≤Real.log τ-1 := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hs4 : s≤Real.log ρ-1 := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨s',hs',hShort'⟩ := hShort p hp s hs1
    obtain ⟨ζ,hζ,hζ0⟩ := hSC (Real.exp s') (Real.exp_pos _)
      (by rw [← Real.lt_log_iff_exp_lt hρ];linarith [hs'.2])
    obtain ⟨y₀,hy₀,e⟩ := semicircle_coordinate (Real.exp_pos _) hζ
    rw [Real.log_exp] at e
    have e' : W ζ=ψ ⟨s',y₀⟩ := by
      rw [e]
      dsimp [W,ψ,logRay,p,phaseAngle]
      rw [exp_add]
    have hstr : (⟨s',y₀⟩:ℂ)∈logStrip := hy₀
    have h1 : ‖ψ ⟨s',y₀⟩-v‖<ε/3 := by
      apply hNear' _ _ (by rw [← e'];exact hζ0)
      rw [show greenPotential d c (ψ ⟨s',y₀⟩)=(Complex.exp ⟨s',y₀⟩).re from logRay_green hd C hc hp hstr]
      refine ((re_le_norm _).trans_eq (norm_exp _)).trans_lt ?_
      change Real.exp s'<τ
      rw [← Real.lt_log_iff_exp_lt hτ]
      linarith [hs'.2]
    have h2 := hShort' 0 y₀ (by rw [abs_zero];positivity) hy₀
    change ‖ψ (s':ℂ)-ψ ⟨s',y₀⟩‖≤ε/3 at h2
    have h3 := hSmall s hs2 s' ⟨hs'.1.le,hs'.2.le⟩
    change ‖ψ (s:ℂ)-ψ (s':ℂ)‖<ε/3 at h3
    rw [dist_eq_norm]
    calc ‖ψ (s:ℂ)-v‖=‖(ψ (s:ℂ)-ψ (s':ℂ))+
          (ψ (s':ℂ)-ψ ⟨s',y₀⟩)+(ψ ⟨s',y₀⟩-v)‖ := by congr 1;ring
      _ ≤ ‖ψ (s:ℂ)-ψ (s':ℂ)‖+‖ψ (s':ℂ)-ψ ⟨s',y₀⟩‖+‖ψ ⟨s',y₀⟩-v‖ := norm_add₃_le
      _ < ε := by linarith
  have hθL : θ∈landingAngles d hd c v := by
    apply (hlim.comp Real.tendsto_log_nhdsGT_zero).congr'
    filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0,0<t from self_mem_nhdsWithin] with t ht
    change ψ (Real.log t:ℂ)=rayPt χ c p t
    rw [show ψ (Real.log t:ℂ)=rayPt χ c p (Real.exp (Real.log t)) from logRay_real p (Real.log t),Real.exp_log ht]
  refine ⟨θ,⟨lt_of_le_of_ne hθ.1 ?_,lt_of_le_of_ne hθ.2 ?_⟩,hθL⟩
  · intro he
    subst θ
    exact hvD (tendsto_nhds_unique hθL ha ▸ hy)
  · intro he
    subst θ
    exact hy'v (tendsto_nhds_unique hb hθL)

end GeneralMultibrot.ActualCutPointRayAccessibility
