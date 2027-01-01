/- Actual uniform injectivity on D_a for genuine finite satellite centers.
Uses exact physical center lifts and the uniform near-identity estimates,
not an assumed parameter-plane diameter bound. -/
module
public import GeneralMultibrot.UnboundedActualCenterReturnDerivative
public import GeneralMultibrot.UnboundedCenterInjectivityRadius
public import GeneralMultibrot.UnboundedActualBasedHalfplaneReturn
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate UpperHalfPlane
namespace GeneralMultibrot.UnboundedActualFrameInjectivity
open UnboundedCuspTheory (CuspDegree Univ)
open UnboundedActualCenterFrame UnboundedActualCenterWind
open UnboundedActualFrameReturnPhysical UnboundedActualCenterReturnDerivative
open UnboundedActualBasedHalfplaneReturn
open UnboundedActualCenterCuspFamily CenterPhaseDynamics UnboundedCenterIntegerIndex
open UnboundedFiniteOrbitArea UnboundedCenterInjectivityMetric UnboundedCenterInjectivityRadius
open ActualShortestPortraitSector
open UnboundedCenterAreaSum (ii)
variable [Deg : CuspDegree]
set_option maxHeartbeats 3300000

/-- Actual Lemma 6.5, including disjointness for different physical
old base vertices. All bounds are uniform in the parent period and the
satellite denominator. -/
theorem actual_uniform_frame_based_injectivity {C : ℝ} (hC : 1≤C) :
    ∃ A : ℝ,∃ k₀ : ℕ,6≤A ∧ ∀ (F : Frame C),k₀≤F.k→∀ c : ℂ,IsCenter Deg.d c F.n→
      (F.S:Set ℂ)=centerMarks Deg.d c →
      (∀ i,ExactPeriodicPoint Deg.d c (F.P i 0) F.nm) →
      ∀ (G : MarkedPhaseFamily Deg.d F.n c) (T : ℤ→CuspTuple),
      (∀ i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i)) →
      (∀ i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i) →
      ∀ a : ℝ,A≤a→
      (∀ i,InjOn (F.P i) {u | ‖u‖≤1-a/F.k})∧
      ∀ i j,F.P i 0≠F.P j 0→Disjoint (F.P i '' {u | ‖u‖≤1-a/F.k})
        (F.P j '' {u | ‖u‖≤1-a/F.k}) := by
  letI : DynamicsDegree := ⟨Deg.d,Deg.hd⟩
  obtain ⟨M,hM,hBound⟩ := actual_full_return_inverse_defect hC
  let A := 6+20000*M
  let k₀ := ⌈1000*M⌉₊
  refine ⟨A,k₀,by unfold A;linarith,?_⟩
  intro F hk c hc hS hPeriod G T hT hTau a ha
  have hkR := F.k_pos
  have hkM : 1000*M≤(F.k:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have ha0 : 0<a := by unfold A at ha;linarith
  have hn := F.n_pos
  have hp := F.nm_pos
  have hpN : F.nm<F.n := by unfold Frame.n; nlinarith [F.two_le]
  have hLift := actual_frame_full_return F G T hT hTau
  obtain ⟨hDer,hNear⟩ := hBound F c hLift
  let Y := ((F.S:Set ℂ)ᶜ)
  have hYo : IsOpen Y := F.S.finite_toSet.isClosed.isOpen_compl
  have hcY : c∉Y := by
    intro hcY
    apply hcY
    rw [hS]
    refine ⟨1,?_⟩
    simp [orbitPoint,criticalIter,zero_pow (show Deg.d≠0 from by have := Deg.hd;omega)]
  have hY : ∀ z,f c z∈Y→z∈Y := by
    intro z hz
    change z∉(F.S:Set ℂ)
    intro hz'
    have hzS : z∈centerMarks Deg.d c := hS ▸ hz'
    obtain ⟨j,rfl⟩ := hzS
    apply hz
    change f c (orbitPoint Deg.d c 0 j)∈(F.S:Set ℂ)
    rw [hS]
    exact ⟨j+1,orbitPoint_succ _ _ _ _⟩
  have hR : ∀ i,∃ q : ℍ→ℂ,∃ J : ℍ→ℍ,
      Cov Y q∧Hol (up J)∧q (ii 1)=F.P i 0∧J (ii 1)=ii 1 ∧
      (∀ z,q z=F.P i (ycay (ii 1) z))∧
      (∀ z,ycay (ii 1) (J z)=F.I i F.n (ycay (ii 1) z))∧
      ∀ z,(f c)^[F.n] (q (J z))=q z := by
    intro i
    exact actual_based_halfplane_return hYo F.S_conn (F.P_univ i)
      (F.I_diff i F.n) (F.I_maps i F.n) (F.I_zero i F.n) (hLift i)
  choose q J hq hJ hq0 hJ0 hqP hJY hJlift using hR
  have hPD : Differentiable ℂ (f c)^[F.n] := (differentiable_f c).iterate _
  have hμ : ∀ i,‖1-(cycleMultiplier Deg.d c (F.P i 0) F.nm^F.k)⁻¹‖≤1/1000 := by
    intro i
    have hh := hDer i
    have he : F.n=F.nm*F.k := Nat.mul_comm _ _
    rw [he,cycleMultiplier_period_mul (hPeriod i).periodic] at hh
    exact hh.trans ((div_le_iff₀ hkR).2 (by linarith))
  have hμ0 : ∀ i,cycleMultiplier Deg.d c (F.P i 0) F.nm≠0 := by
    intro i he
    have hh := hμ i
    rw [he,zero_pow (by have := F.two_le;omega),inv_zero,sub_zero,norm_one] at hh
    norm_num at hh
  have hCycle : ∀ i,IsCycle c F.nm (F.P i 0) (cycleMultiplier Deg.d c (F.P i 0) F.nm) :=
    fun i=>⟨(hPeriod i).1,(hPeriod i).2,deriv_iterate_eq_cycleMultiplier _ _ _ _⟩
  have hZ : ∀ i w,w∈cyc c F.nm (F.P i 0)→w∈Y := by
    intro i w hw
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.1 hw
    change (f c)^[m] (F.P i 0)∉(F.S:Set ℂ)
    intro hBad
    rw [hS] at hBad
    obtain ⟨j,hj⟩ := hBad
    have h1 := exact_periodic_shift (hPeriod i) m
    have h2 := exact_periodic_shift hc j
    change orbitPoint Deg.d c 0 j=orbitPoint Deg.d c (F.P i 0) m at hj
    rw [hj] at h2
    exact hpN.ne (h1.2.symm.trans h2.2)
  have hSep0 : ∀ i,Sep (q i) (ii 1) (1/10) := by
    intro i z hz hne
    have hIn : q i (ii 1)∈cyc c F.nm (F.P i 0) := by rw [hq0];exact (hCycle i).mem 0
    have hOut : q i z∈cyc c F.nm (F.P i 0) := hz.symm ▸ hIn
    have h := sep_cycle hYo hcY hY (hCycle i) (hμ0 i) (hZ i)
      (k:=F.k) (by have := F.two_le;omega) (hμ i) (hq i) hIn hOut hne
    linarith
  have hFix : ∀ i z w,J i z=z→J i w=w→z=w := by
    intro i z w hz hw
    have hu : ∀ v : ℍ,J i v=v→v=ii 1 := by
      intro v hv
      by_contra hne
      have hε : ‖1-dh (up (J i)) (ii 1)‖≤‖1-dh (up (J i)) (ii 1)‖ := le_rfl
      have hId := (fixed_disp (hJ i) (hJ0 i) hε).2 ⟨v,hne,hv⟩
      apply iterate_ne_id c hn hYo ⟨_,(hq i).maps (ii 1)⟩
      intro v hv
      obtain ⟨x,rfl⟩ := (hq i).surj v hv
      simpa only [hId] using hJlift i x
    exact (hu z hz).trans (hu w hw).symm
  have hDisp : ∀ i z,‖ycay (ii 1) z‖≤1-a/F.k→∀ u,dist u z≤2→dist u (J i u)≤1/200 := by
    intro i
    apply buffered_return_displacement hkR hM ha
    intro z hz
    rw [hJY]
    exact hNear _ _ hz
  have hSep : ∀ i z,‖ycay (ii 1) z‖≤1-a/F.k→Sep (q i) z (1/10) := fun i=>
    buffered_return_separation (hq i) hPD (hJ i) (hJlift i) (hJ0 i) (hFix i) (hSep0 i) ha0 hkR (hDisp i)
  have hMatch : ∀ i j z z',‖ycay (ii 1) z‖≤1-a/F.k→‖ycay (ii 1) z'‖≤1-a/F.k→q i z=q j z'→
      F.P i 0=F.P j 0 ∧ (i=j→z=z') := by
    intro i j z z' hz hz' h
    obtain ⟨b,hb⟩ := (hq j).surj (q i (ii 1)) ((hq i).maps _)
    obtain ⟨g,k,hg,hk,g1,k1,g2,kg,gk,g3,_⟩ := (hq i).exists_iso (hq j) hb
    have h1 := fixed_match (hq j) hPD (J := g ∘ J i ∘ k) (J' := J j) (v := g (ii 1)) (v' := ii 1)
      (x := g z) (x' := z') (hg.up_comp ((hJ i).up_comp hk)) (hJ j)
      (fun w => by simp only [Function.comp_apply]; rw [g1,hJlift,k1]) (hJlift j) (hFix j)
      (by simp only [Function.comp_apply]; rw [kg,hJ0]) (hJ0 j) (hSep j z' hz')
      (fun w hw => by
        have := hDisp i z hz (k w) (by rw [← g3, gk]; linarith)
        rw [← g3, gk] at this; exact this)
      (fun w hw => hDisp j z' hz' w (by linarith)) (by rw [g1,h])
    refine ⟨by rw [← hq0,← hq0,← g1];exact h1.1,?_⟩
    rintro rfl
    exact (fixed_match (hq i) hPD (hJ i) (hJ i) (hJlift i) (hJlift i) (hFix i)
      (hJ0 i) (hJ0 i) (hSep i z' hz')
      (fun w hw=>hDisp i z hz w (by linarith)) (fun w hw=>hDisp i z' hz' w (by linarith)) h.symm).2 rfl
  have hD1 : ∀ u : ℂ,‖u‖≤1-a/F.k→‖u‖<1 := by
    intro u hu
    have h := div_pos ha0 hkR
    linarith
  constructor
  · intro i u hu u' hu' he
    obtain ⟨z,rfl⟩ := ycay_surj (ii 1) (hD1 u hu)
    obtain ⟨z',rfl⟩ := ycay_surj (ii 1) (hD1 u' hu')
    rw [←hqP,←hqP] at he
    rw [(hMatch i i z z' hu hu' he).2 rfl]
  · intro i j hij
    apply Set.disjoint_left.2
    rintro _ ⟨u,hu,rfl⟩ ⟨u',hu',he⟩
    obtain ⟨z,rfl⟩ := ycay_surj (ii 1) (hD1 u hu)
    obtain ⟨z',rfl⟩ := ycay_surj (ii 1) (hD1 u' hu')
    rw [←hqP,←hqP] at he
    exact hij ((hMatch i j z z' hu hu' he.symm).1)

end GeneralMultibrot.UnboundedActualFrameInjectivity
