/- Explicit logarithmic integer twists. The map is genuinely QC,
by factoring its vertically invariant compact-transition shear into
finitely many small smooth perturbations. Its lifted collar values
are literal (not only the descended annular point values). -/
module
public import GeneralMultibrot.ActualAKLSDoubleDeckDescent
public import GeneralMultibrot.RigidityLocalQC
public import GeneralMultibrot.CanonicalCoreCutoff

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.ActualAKLSDoubleDeckDescent
open GeneralMultibrot.ActualAKLSHomotheticLogLift
open GeneralMultibrot.ActualClosedAnnularQuotient GeneralMultibrot.ActualAnalyticDiskRing
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.ActualLogCollarCone
namespace GeneralMultibrot.ActualAKLSAnnularTwist
set_option maxHeartbeats 4500000

theorem actual_bounded_vertical_shear {g:ℂ→ℂ}(hg:ContDiff ℝ 1 g)
    (hRe:∀z,(g z).re=0)(hInv:∀z w:ℂ,z.re = w.re → g z=g w)
    {C:ℝ}(hC:0≤C)(hBound:∀z,‖fderiv ℝ g z‖≤C):
    ∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic (fun z:ℂ=>z+g z) β:=by
  obtain ⟨N,hN⟩:=exists_nat_gt (max 1 (4*C))
  have hNp:0<(N:ℝ):=by linarith [le_max_left (1:ℝ) (4*C)]
  have hN₀:(N:ℂ)≠0:=by exact_mod_cast hNp.ne'
  let k:ℂ→ℂ:=fun z=>(N:ℂ)⁻¹*g z
  have hk:ContDiff ℝ 1 k:=contDiff_const.mul hg
  have hkD(z:ℂ):‖fderiv ℝ k z‖≤1/4:=by
    have he:=(((hg.differentiable (by norm_num) z).hasFDerivAt).const_smul (N:ℂ)⁻¹).fderiv
    change fderiv ℝ k z=(N:ℂ)⁻¹ • fderiv ℝ g z at he
    rw [he,norm_smul,norm_inv,Complex.norm_natCast,inv_mul_eq_div]
    apply (div_le_iff₀ hNp).2
    nlinarith [hBound z,le_max_right (1:ℝ) (4*C)]
  obtain ⟨β,hβ⟩:=qc_smallPerturbation hk hkD
  let F:ℂ→ℂ:=fun z=>z+k z
  have hF:NoWanderingDomains.IsQCAnalytic F β:=hβ
  have hKre(z:ℂ):(k z).re=0:=by
    dsimp [k]
    rw [←Complex.ofReal_natCast,←Complex.ofReal_inv,mul_re,ofReal_re,ofReal_im,hRe]
    ring
  have hIter(m:ℕ)(z:ℂ):F^[m] z=z+(m:ℂ)*k z:=by
    induction m with
    | zero=>simp
    | succ m ih=>
      rw [iterate_succ_apply',ih]
      have hEq:((z+(m:ℂ)*k z)).re=z.re:=by
        rw [←Complex.ofReal_natCast,add_re,mul_re,ofReal_re,ofReal_im,hKre];ring
      have hh:k (z+(m:ℂ)*k z)=k z:=congrArg ((N:ℂ)⁻¹ * ·) (hInv _ _ hEq)
      change z+(m:ℂ)*k z+k (z+(m:ℂ)*k z)=_
      rw [hh];push_cast;ring
  have hQ(m:ℕ):∃b:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic (F^[m]) b:=by
    induction m with
    | zero=>
      obtain ⟨b,hb⟩:=qc_affine (a:=1) one_ne_zero 0
      exact ⟨b,by simpa only [iterate_zero,one_mul,add_zero,Function.id_def] using hb⟩
    | succ m ih=>
      obtain ⟨b,hb⟩:=ih
      obtain ⟨b',h'⟩:=qc_comp hF hb
      exact ⟨b',by simpa only [iterate_succ'] using h'⟩
  obtain ⟨b,hb⟩:=hQ N
  refine ⟨b,?_⟩
  have he:F^[N]=(fun z:ℂ=>z+g z):=by
    funext z;rw [hIter];dsimp [k];rw [←mul_assoc,mul_inv_cancel₀ hN₀,one_mul]
  exact he ▸ hb

def cutoff (a b:ℝ)(x:ℝ):ℝ:=Real.smoothTransition ((x-a)/(b-a))

theorem actual_cutoff_QC_shear {a b:ℝ}(hab : a < b)(k:ℤ):
    ∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic (fun z:ℂ=>z+(k:ℂ)*I*(cutoff a b z.re:ℂ)) β:=by
  let g:ℂ→ℂ:=fun z=>(k:ℂ)*I*(cutoff a b z.re:ℂ)
  have hχ:ContDiff ℝ 1 (cutoff a b):=Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const (b-a))
  have hg:ContDiff ℝ 1 g:=contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hχ.comp Complex.reCLM.contDiff))
  have hRe(z:ℂ):(g z).re=0:=by
    dsimp [g]
    rw [←Complex.ofReal_intCast,mul_re,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,ofReal_re,ofReal_im]
    ring
  have hInv(z w:ℂ)(he:z.re=w.re):g z=g w:=by simp [g,he]
  have hTrans(z:ℂ):fderiv ℝ g z=fderiv ℝ g (z.re:ℂ):=by
    let c:ℂ:=(z.im:ℂ)*I
    have hz:(z.re:ℂ)+c=z:=by apply Complex.ext <;> simp [c]
    have he:g∘(fun w:ℂ=>w+c)=g:=by
      funext w;apply hInv;change (w+c).re=w.re;rw [add_re];simp [c]
    have hgd:HasFDerivAt g (fderiv ℝ g z) ((z.re:ℂ)+c):=by rw [hz];exact (hg.differentiable (by norm_num) z).hasFDerivAt
    have hD:=(hgd.comp (z.re:ℂ) ((hasFDerivAt_id (𝕜:=ℝ) (z.re:ℂ)).add_const c)).fderiv
    -- the outer derivative is taken at the identical translated point
    change fderiv ℝ (g∘(fun w:ℂ=>w+c)) (z.re:ℂ)=_ at hD
    rw [he,ContinuousLinearMap.comp_id] at hD
    exact hD.symm
  have hDerC:Continuous (fun x:ℝ=>‖fderiv ℝ g (x:ℂ)‖):=
    ((hg.continuous_fderiv (by norm_num)).comp continuous_ofReal).norm
  obtain ⟨M,hM⟩:=((isCompact_Icc (a:=a) (b:=b)).image hDerC).bddAbove
  let C:=max M 0
  have hC:0≤C:=le_max_right _ _
  have hBound(z:ℂ):‖fderiv ℝ g z‖≤C:=by
    rw [hTrans]
    rcases lt_trichotomy z.re a with ha|ha|ha
    · have he:g=ᶠ[𝓝 (z.re:ℂ)] (fun _:ℂ=>0):=by
        have hz':(z.re:ℂ)∈{w:ℂ|w.re<a}:=by simpa using ha
        filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds hz'] with w hw
        change w.re<a at hw
        have hχ0:cutoff a b w.re=0:=Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hw.le) (sub_nonneg.2 hab.le))
        simp [g,hχ0]
      rw [he.fderiv_eq];simpa using hC
    · have h:=hM (mem_image_of_mem _ (show z.re∈Icc a b from ⟨ha.ge,ha.le.trans hab.le⟩))
      exact h.trans (le_max_left _ _)
    · by_cases hB:z.re≤b
      · exact (hM (mem_image_of_mem _ (show z.re∈Icc a b from ⟨ha.le,hB⟩))).trans (le_max_left _ _)
      · have he:g=ᶠ[𝓝 (z.re:ℂ)] (fun _:ℂ=>(k:ℂ)*I):=by
          have hz':(z.re:ℂ)∈{w:ℂ|b<w.re}:=by simpa using lt_of_not_ge hB
          filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz'] with w hw
          change b<w.re at hw
          have hχ1:cutoff a b w.re=1:=Real.smoothTransition.one_of_one_le
            ((one_le_div (sub_pos.2 hab)).2 (by linarith))
          simp [g,hχ1]
        rw [he.fderiv_eq];simpa using hC
  exact actual_bounded_vertical_shear hg hRe hInv hC hBound

theorem actual_integer_annular_twist {a b:ℝ}(hab : a < b)(k:ℤ):
    ∃T:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic T β∧T 0=0∧
      (∀z,T (annularExp z)=annularExp (z+(k:ℂ)*I*(cutoff a b z.re:ℂ)))∧
      (∀z,‖T z‖=‖z‖)∧
      (∀z:ℂ,z.re≤a→T (annularExp z)=annularExp z)∧
      ∀z:ℂ,b≤z.re→T (annularExp z)=annularExp z:=by
  let E:ℂ→ℂ:=fun z=>z+(k:ℂ)*I*(cutoff a b z.re:ℂ)
  obtain ⟨bE,hE⟩:=actual_cutoff_QC_shear hab k
  have hRe(z:ℂ):(E z).re=z.re:=by
    dsimp [E];rw [←Complex.ofReal_intCast,mul_re,mul_re,mul_im,
      ofReal_re,ofReal_im,I_re,I_im,ofReal_re,ofReal_im];ring
  have hPer(z:ℂ):E (z+I)=E z+I:=by dsimp [E];simp [add_re,I_re];ring
  let Eh:=hE.1.1.homeomorph E
  obtain ⟨T,hT,hT0⟩:=actual_global_annular_homeomorph Eh hPer (B:=0)
    (fun z=>by change |(E z).re-z.re|≤0;rw [hRe,sub_self,abs_zero])
  obtain ⟨β,hβ,_⟩:=actual_annular_QC_descent hE hT
  refine ⟨T,β,hβ,hT0,hT,?_,?_,?_⟩
  · intro w
    by_cases hw:w=0
    · simp [hw,hT0]
    · obtain ⟨z,hz⟩:∃z,annularExp z=w:=⟨_,annularExp_normalizedLog hw⟩
      rw [←hz,hT,annular_exp_norm,annular_exp_norm]
      change Real.exp (2*Real.pi*(E z).re)=_
      rw [hRe]
  · intro z hz
    have hχ:cutoff a b z.re=0:=Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hz) (sub_nonneg.2 hab.le))
    rw [hT];change annularExp (E z)=annularExp z; simp [E,hχ]
  · intro z hz
    have hχ:cutoff a b z.re=1:=Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.2 hab)).2 (by linarith))
    rw [hT];change annularExp (z+(k:ℂ)*I*(cutoff a b z.re:ℂ))=annularExp z
    rw [hχ,ofReal_one,mul_one]
    have he:exp ((k:ℂ)*angularDeck)=1:=exp_eq_one_iff.2 ⟨k,by unfold angularDeck;ring⟩
    unfold annularExp
    rw [mul_add,exp_add,show (2*(Real.pi:ℂ))*((k:ℂ)*I)=(k:ℂ)*angularDeck by unfold angularDeck;ring,he,mul_one]

end GeneralMultibrot.ActualAKLSAnnularTwist
