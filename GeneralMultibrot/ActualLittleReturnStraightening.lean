/-
Actual polynomial-like straightening for the genuine degree-d little
return restrictions. Filled-set equality, the critical mark, neighborhood
conjugacy, and a.e. complex differentiability on the little filled set
are conclusions from the verified QC extension, invariant principal
coefficient and exact unicritical polynomialization.
-/
module
public import GeneralMultibrot.ActualLittleFillStraighteningTransfer
public import GeneralMultibrot.RigidityMRMT

@[expose] public section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualReturnAnalyticCollars GeneralMultibrot.ActualLittleFillStraighteningTransfer
open GeneralMultibrot.QCPowerInvariantHolomorphy GeneralMultibrot.ActualPolynomialLikeExtension
open GeneralMultibrot.ActualPrincipalStraightening GeneralMultibrot.ActualExtensionEscape
open GeneralMultibrot.RigidityBeltrami
noncomputable section
namespace GeneralMultibrot.ActualLittleReturnStraightening
set_option maxHeartbeats 2000000

/-- Genuine hybrid straightening of an actual degree-d critical-return
restriction with the standard exact full-target domain geometry.
The dynamical conjugacy holds on an actual open neighborhood of the
whole little filled set, and the conjugating map is complex
differentiable almost everywhere on the filled set itself. -/
theorem actual_little_return_straightening_open {d n:ℕ} (hd:2≤d) (hn:0<n)
    {c:ℂ} (L:LittleReturn d c n)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V) (hVb:Bornology.IsBounded L.V) (hVf:IsPreconnected L.Vᶜ)
    (hSkip : ∀ z ∈ L.U, ∀ i : ℕ, 0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (h0:(0:ℂ)∈littleFill L) :
    ∃ a:ℂ,∃ χ:littleFill L ≃ₜ filledJuliaSet d a,
      a∈multibrotSet d ∧ (χ ⟨0,h0⟩:ℂ)=0 ∧
      ∃ J:ℂ→ℂ, ∃ V0 : Set ℂ,
        ContinuousOn J L.V ∧ InjOn J L.V ∧
        IsOpen V0 ∧ littleFill L⊆V0 ∧ V0⊆L.U ∧
        (∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z)) ∧
        (∀z:littleFill L,(χ z:ℂ)=J z) ∧
        (∀ᵐ z∂volume,z ∈ littleFill L → DifferentiableAt ℂ J z) ∧
        (∀ W : Set ℂ, IsOpen W → W⊆L.V → IsOpen (J '' W)) ∧
        IsOpen (J '' L.V) ∧
        ∃ ψ:ℂ→ℂ, ∃ E:ℂ≃ₜℂ, ∃ b:NoWanderingDomains.BeltramiCoeff, ∃ α u:ℂ,
          DifferentiableOn ℂ ψ L.V ∧ BijOn ψ L.V (ball 0 1) ∧
          (∀ z∈L.V,deriv ψ z≠0) ∧ NoWanderingDomains.IsQCAnalytic E b ∧ α≠0 ∧
          (∀ z∈L.V,J z=α*(E (ψ z)-u)) ∧ (∀ z∈littleFill L,b.μ (ψ z)=0) := by
  let F := (criticalIter d c)^[n]
  obtain ⟨L',C₁,C₂,s,hs,ω,hω,hU',hV',_,_,hContains,hU'U,hV'V,_,_,_,_,_,_,hPower,_,_,_,hFill⟩ :=
    actual_little_return_analytic_collars hd hn L hU hVc hVb hVf hSkip h0
  have h0U : (0:ℂ)∈L.U := littleFill_subset_U L h0
  have h0cl := subset_closure h0U
  obtain ⟨q,hq,hmax⟩ := L.compactClosure.exists_isMaxOn ⟨0,h0cl⟩ (C₂.ψd.continuousOn.norm.mono L.closureIn)
  have hqPow : ‖C₂.ψ q‖<s^d := by
    have hqV := hContains hq
    rw [hV'] at hqV
    obtain ⟨w,hw,he⟩ := hqV
    have hw1 : w∈ball (0:ℂ) 1 := ball_subset_ball (pow_le_one₀ hs.1.le hs.2.le) hw
    rw [←he,C₂.right w hw1]
    exact mem_ball_zero_iff.mp hw
  let ρ := (‖C₂.ψ q‖+s^d)/2
  have hρ : 0<ρ := by dsimp [ρ]; linarith [norm_nonneg (C₂.ψ q),pow_pos hs.1 d]
  have hρs : ρ<s^d := by dsimp [ρ]; linarith
  let ε := ρ/2
  have hε : 0<ε := by dsimp [ε]; linarith
  have hερ : ε<ρ := by dsimp [ε]; linarith
  let r := (1+s⁻¹)/2
  have hr : 1<r := by
    dsimp [r]
    have h := (one_lt_inv₀ hs.1).mpr hs.2
    linarith
  have hrs : s*r<1 := by
    dsimp [r]
    have he : s*((1+s⁻¹)/2)=(s+1)/2 := by field_simp [hs.1.ne'] <;> ring
    rw [he]
    linarith [hs.2]
  let m : ℂ→ℂ := fun z=>C₂.ψ (C₁.φ ((s:ℂ)*z))
  have hs0 : (s:ℂ)≠0 := by exact_mod_cast hs.1.ne'
  have hscale1 : MapsTo (fun z:ℂ=>(s:ℂ)*z) (ball (0:ℂ) r) (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.1.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hs.1).trans hrs
  have hφmap : MapsTo (fun z:ℂ=>C₁.φ ((s:ℂ)*z)) (ball (0:ℂ) r) L.U := fun z hz=>C₁.φb.mapsTo (hscale1 hz)
  have hUsub : L.U⊆L.V := subset_closure.trans L.closureIn
  have hmd : DifferentiableOn ℂ m (ball (0:ℂ) r) := C₂.ψd.comp
    (C₁.φd.comp ((differentiableOn_const (s:ℂ)).mul differentiableOn_id) hscale1) (fun z hz=>hUsub (hφmap hz))
  have hmi : InjOn m (ball (0:ℂ) r) := by
    intro z hz w hw he
    exact mul_left_cancel₀ hs0 (C₁.φb.injOn (hscale1 hz) (hscale1 hw)
      (C₂.ψb.injOn (hUsub (hφmap hz)) (hUsub (hφmap hw)) he))
  have hmm : MapsTo m (ball (0:ℂ) r) (ball 0 ρ) := by
    intro z hz
    apply mem_ball_zero_iff.mpr
    have hb := hmax (subset_closure (hφmap hz))
    change ‖m z‖≤‖C₂.ψ q‖ at hb
    dsimp [ρ]
    linarith
  let A := m '' ball (0:ℂ) 1
  have hAeq : A=C₂.ψ '' L'.U := by
    rw [hU',←image_comp]
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨(s:ℂ)*z,?_,rfl⟩
      rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.1.le]
      simpa only [mul_one] using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hs.1
    · rintro ⟨u,hu,rfl⟩
      refine ⟨u/(s:ℂ),?_,?_⟩
      · rw [mem_ball_zero_iff,norm_div,Complex.norm_real,Real.norm_of_nonneg hs.1.le,div_lt_one hs.1]
        exact mem_ball_zero_iff.mp hu
      · change C₂.ψ (C₁.φ ((s:ℂ)*(u/(s:ℂ))))=C₂.ψ (C₁.φ u)
        rw [←mul_div_assoc,mul_comm (s:ℂ) u,mul_div_cancel_right₀ _ hs0]
  obtain ⟨H,bH,hH,hH0,hQin,hQout,hQexit,hQhol⟩ :=
    actual_polynomialLike_global_extension hd hr hε hερ hs.1 hρs hω hmd hmi hmm
  let Q := qcPower d H
  have hlam : ω*((s/ε:ℝ):ℂ)^d≠0 := mul_ne_zero
    (norm_ne_zero_iff.mp (by rw [hω]; norm_num)) (pow_ne_zero _ (by exact_mod_cast (div_pos hs.1 hε).ne'))
  have hAin : A⊆ball (0:ℂ) ρ := image_subset_iff.mpr
    (fun z hz=>hmm (ball_subset_ball hr.le hz))
  have hAo : IsOpen A := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
    (hmd.mono (ball_subset_ball hr.le)) (hmi.mono (ball_subset_ball hr.le))
  obtain ⟨E,S,b,a,α,hEqc,hbStay,hbOutside,hSform,hα,hS0,hConj⟩ :=
    actual_principal_straightening hd hH hAo.measurableSet hlam hAin
      (fun z hz=>hρs.trans_le (hQexit z hz)) hQhol hQout
  have hBound := actual_extension_bounded_iff_trapped hd hε hερ hs.1 hρs hω hAin hQout hQexit
  let J : ℂ→ℂ := S ∘ C₂.ψ
  have hUsub' : L'.U⊆L.U := subset_closure.trans hU'U
  have hVsub' : L'.V⊆L.V := subset_closure.trans hV'V
  have hConj' : ∀z∈L'.U,Q (C₂.ψ z)=C₂.ψ (F z) := by
    intro z hz
    have hz' := hz
    rw [hU'] at hz'
    obtain ⟨u,hu,heu⟩ := hz'
    let t := u/(s:ℂ)
    have ht : t∈ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff,show ‖t‖=‖u‖/s by simp [t,abs_of_pos hs.1],div_lt_one hs.1]
      exact mem_ball_zero_iff.mp hu
    have hst : (s:ℂ)*t=u := by dsimp [t]; field_simp
    have hmt : m t=C₂.ψ z := by change C₂.ψ (C₁.φ ((s:ℂ)*t))=_; rw [hst,heu]
    change qcPower d H (C₂.ψ z)=C₂.ψ ((criticalIter d c)^[n] z)
    rw [←hmt,hQin t (ball_subset_closedBall ht),hst,←heu,hPower u (ball_subset_closedBall hu)]
    have hunit : ω*u^d∈ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff,norm_mul,hω,one_mul,norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) ((mem_ball_zero_iff.mp hu).trans hs.2) (by omega:d≠0)
    rw [C₂.right _ hunit]
  have hTrapEq : C₂.ψ '' littleFill L'={w:ℂ|∀j:ℕ,Q^[j] w∈A} := by
    rw [hAeq]
    exact trapped_image_eq L' (C₂.ψb.injOn.mono hVsub') hConj'
  have hImg : J '' littleFill L=filledJuliaSet d a := by
    rw [←hFill]
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      have htrap : ∀n:ℕ,Q^[n] (C₂.ψ z)∈A := by
        have h := mem_image_of_mem C₂.ψ hz
        rw [hTrapEq] at h
        exact h
      change IsBounded (range fun n:ℕ=>(criticalIter d a)^[n] (S (C₂.ψ z)))
      exact (bounded_conjugate_iff (S:=S) hConj _).mp ((hBound _).mpr htrap)
    · intro hw
      have hb : IsBounded (range fun n:ℕ=>Q^[n] (S.symm w)) := (bounded_conjugate_iff (S:=S) hConj _).mpr (by
        rw [S.apply_symm_apply]
        exact hw)
      have ht := (hBound _).mp hb
      have hi : S.symm w∈C₂.ψ '' littleFill L' := by rw [hTrapEq]; exact ht
      obtain ⟨z,hz,he⟩ := hi
      exact ⟨z,hz,by change S (C₂.ψ z)=w; rw [he,S.apply_symm_apply]⟩
  have hJc : ContinuousOn J L.V := S.continuous.comp_continuousOn C₂.ψd.continuousOn
  have hJi : InjOn J L.V := S.injective.comp_injOn C₂.ψb.injOn
  have hKsub : littleFill L⊆L.V := (littleFill_subset_U L).trans hUsub
  obtain ⟨χ,hχ⟩ := little_fill_homeomorphism_of_image L (hJc.mono hKsub) (hJi.mono hKsub) hImg
  have hJ0 : J 0=0 := by
    have hm0 : m 0=C₂.ψ 0 := by unfold m; rw [mul_zero,C₁.φ0]
    change S (C₂.ψ 0)=0
    rw [←hm0,←hH0,hS0]
  have hχ0 : (χ ⟨0,h0⟩:ℂ)=0 := (hχ ⟨0,h0⟩).trans hJ0
  have ha : a∈multibrotSet d := by
    apply (mem_multibrotSet_iff_zero_mem_filled d a).mpr
    have hh := (χ ⟨0,h0⟩).2
    rwa [hχ0] at hh
  have hJconj : ∀z∈L'.U,J (F z)=criticalIter d a (J z) := by
    intro z hz
    change S (C₂.ψ (F z))=criticalIter d a (S (C₂.ψ z))
    rw [←hConj' z hz,hConj]
  have hbK : ∀z∈littleFill L,b.μ (C₂.ψ z)=0 := by
    intro z hz
    apply hbStay
    have hm := mem_image_of_mem C₂.ψ (show z∈littleFill L' by rw [hFill]; exact hz)
    rw [hTrapEq] at hm
    exact hm
  have hEcomplex : ∀ᵐ w∂volume,w ∈ C₂.ψ '' littleFill L → DifferentiableAt ℂ E w := by
    filter_upwards [GeneralMultibrot.RigidityMRMT.qc_good_differential hEqc] with w hw hwin
    obtain ⟨z,hz,he⟩ := hwin
    have hzero : b.μ w=0 := by rw [←he]; exact hbK z hz
    have hbar : dzbar E w=b.μ w*dz E w := hw.2.2.2.2
    rw [hzero,zero_mul] at hbar
    exact differentiableAt_complex_of_dzbar_zero hw.1 hbar
  let Bad:Set ℂ := {w|w∈C₂.ψ '' littleFill L ∧ ¬DifferentiableAt ℂ E w}
  have hBad : volume Bad=0 := by
    have h := ae_iff.mp hEcomplex
    have he : {w|¬(w ∈ C₂.ψ '' littleFill L → DifferentiableAt ℂ E w)}=Bad := by
      ext w
      change (¬(w∈C₂.ψ '' littleFill L→DifferentiableAt ℂ E w)) ↔ (w∈C₂.ψ '' littleFill L ∧ ¬DifferentiableAt ℂ E w)
      tauto
    rwa [he] at h
  have hBadSub : Bad⊆ball (0:ℂ) 1 := by
    rintro w ⟨⟨z,hz,rfl⟩,_⟩
    exact C₂.ψb.mapsTo (hKsub hz)
  have hBadPull : volume (C₂.φ '' Bad)=0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((C₂.φd.mono hBadSub).restrictScalars ℝ) hBad
  have hAE : ∀ᵐ z∂volume,z ∈ littleFill L → DifferentiableAt ℂ J z := by
    have hNoBad : ∀ᵐ z∂volume,z∉C₂.φ '' Bad := by
      apply ae_iff.mpr
      have he : {z:ℂ|¬z∉C₂.φ '' Bad}=C₂.φ '' Bad := by ext z; simp only [mem_setOf_eq,not_not]
      rwa [he]
    filter_upwards [hNoBad] with z hz hK
    have hEc : DifferentiableAt ℂ E (C₂.ψ z) := by
      by_contra hbad
      apply hz
      exact ⟨C₂.ψ z,⟨mem_image_of_mem _ hK,hbad⟩,C₂.left z (hKsub hK)⟩
    have hSc : DifferentiableAt ℂ S (C₂.ψ z) := by
      have hSfun : (⇑S:ℂ→ℂ)=fun w=>α*(E w-E (H.symm 0)) := funext hSform
      rw [hSfun]
      exact (hEc.sub_const _).const_mul _
    exact hSc.comp z (C₂.ψd.differentiableAt (L.Vopen.mem_nhds (hKsub hK)))
  have hOpen : ∀ W : Set ℂ, IsOpen W → W⊆L.V → IsOpen (J '' W) := by
    intro W hWo hWV
    have hψo := TauCeti.isOpen_image_of_differentiableOn_of_injOn hWo
      (C₂.ψd.mono hWV) (C₂.ψb.injOn.mono hWV)
    change IsOpen ((⇑S ∘ C₂.ψ) '' W)
    rw [image_comp]
    exact S.isOpenMap _ hψo
  exact ⟨a,χ,ha,hχ0,J,L'.U,hJc,hJi,L'.Uopen,by rw [←hFill]; exact littleFill_subset_U L',
    hUsub',hJconj,hχ,hAE,hOpen,hOpen _ L.Vopen Subset.rfl,
    C₂.ψ,E,b,α,E (H.symm 0),C₂.ψd,C₂.ψb,
    fun z hz=>ProperExterior.deriv_ne_zero_of_injOn L.Vopen C₂.ψd C₂.ψb.injOn hz,
    hEqc,hα,(fun z _=>hSform (C₂.ψ z)),hbK⟩

/-- Original stable API: the stronger open/conformal-QC chart theorem
supplies the requested actual conjugacy and AE complex derivative. -/
theorem actual_little_return_straightening {d n:ℕ} (hd:2≤d) (hn:0<n)
    {c:ℂ} (L:LittleReturn d c n)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V) (hVb:Bornology.IsBounded L.V) (hVf:IsPreconnected L.Vᶜ)
    (hSkip : ∀ z ∈ L.U, ∀ i : ℕ, 0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (h0:(0:ℂ)∈littleFill L) :
    ∃ a:ℂ,∃ χ:littleFill L ≃ₜ filledJuliaSet d a,
      a∈multibrotSet d ∧ (χ ⟨0,h0⟩:ℂ)=0 ∧
      ∃ J:ℂ→ℂ, ∃ V0 : Set ℂ,
        ContinuousOn J L.V ∧ InjOn J L.V ∧
        IsOpen V0 ∧ littleFill L⊆V0 ∧ V0⊆L.U ∧
        (∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z)) ∧
        (∀z:littleFill L,(χ z:ℂ)=J z) ∧
        ∀ᵐ z∂volume,z ∈ littleFill L → DifferentiableAt ℂ J z := by
  obtain ⟨a,χ,ha,hχ0,J,V0,hJc,hJi,hVo,hKV,hVU,hConj,hχ,hAE,_,_,_⟩ :=
    actual_little_return_straightening_open hd hn L hU hVc hVb hVf hSkip h0
  exact ⟨a,χ,ha,hχ0,J,V0,hJc,hJi,hVo,hKV,hVU,hConj,hχ,hAE⟩

end GeneralMultibrot.ActualLittleReturnStraightening
