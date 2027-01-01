/- Equivariant extension of a TRUE QC fundamental-annulus seed.
Overwrite finitely inside the contracting inner disk, preserving
the same K since the literal analytic collars agree. The normalized
QC compactness theorem gives an actual local conjugacy; homogeneous
repelling continuation yields the whole-plane equivariant map.
No infinite-seam assertion or uncontrolled product of K's. -/
module
public import GeneralMultibrot.ActualAKLSHomotheticQCExtension
public import GeneralMultibrot.RigidityCompactness

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.ActualUniformGRTubingQC
open GeneralMultibrot.ActualAKLSLocalQCGlobal GeneralMultibrot.ActualAKLSHomotheticQCExtension
open GeneralMultibrot.ActualAKLSPolynomialQCLift
namespace GeneralMultibrot.ActualAKLSDeckOverwrite
set_option maxHeartbeats 5000000

def innerDisk (a:ℂ)(D:Set ℂ):Set ℂ:=(fun z:ℂ=>a*z) '' D

def overwrite (a b:ℂ)(D:Set ℂ)(H F:ℂ→ℂ)(z:ℂ):ℂ:=
  open Classical in if z∈innerDisk a D then b*F (a⁻¹*z) else H z

lemma innerDisk_mem {a:ℂ}(ha:a≠0){D:Set ℂ}{z:ℂ}:
    z∈innerDisk a D↔a⁻¹*z∈D:=by
  constructor
  · rintro ⟨w,hw,rfl⟩
    rw [←mul_assoc,inv_mul_cancel₀ ha,one_mul];exact hw
  · intro hz
    exact ⟨a⁻¹*z,hz,by change a*(a⁻¹*z)=z;rw [←mul_assoc,mul_inv_cancel₀ ha,one_mul]⟩

lemma innerDisk_open {a:ℂ}(ha:a≠0){D:Set ℂ}(hD:IsOpen D):IsOpen (innerDisk a D):=by
  rw [show innerDisk a D=(fun z:ℂ=>a⁻¹*z)⁻¹' D from Set.ext fun _=>innerDisk_mem ha]
  exact hD.preimage (by fun_prop)

lemma innerDisk_closure {a:ℂ}(ha:a≠0)(D:Set ℂ):closure (innerDisk a D)=innerDisk a (closure D):=by
  exact ((Homeomorph.mulLeft₀ a ha).image_closure D).symm

theorem actual_deck_overwrite_step {a b:ℂ}(ha:a≠0)(hb:b≠0)
    {D E:Set ℂ}(hD:IsOpen D)(hE:IsOpen E)(hD0:(0:ℂ)∈D)(hE0:(0:ℂ)∈E)
    (hDnest:innerDisk a (closure D)⊆D)(hEnest:innerDisk b (closure E)⊆E)
    {H F:ℂ→ℂ}{β γ:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H β)(hF:NoWanderingDomains.IsQCAnalytic F γ)
    {K:ℝ}(hK:1≤K)(hβ:β.K≤K)(hγ:γ.K≤K)
    (hH0:H 0=0)(hF0:F 0=0)(hHD:H '' D=E)(hFD:F '' D=E)
    (hHI:H '' innerDisk a D=innerDisk b E)
    (hFO:∀z∉innerDisk a D,F z=H z)
    {W:Set ℂ}(hW:IsOpen W)(hFront:frontier D⊆W)
    (hEq:∀z∈W,H (a*z)=b*H z):
    ∃δ:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic (overwrite a b D H F) δ∧δ.K≤K∧
      overwrite a b D H F 0=0∧
      overwrite a b D H F '' D=E∧
      ∀z∉innerDisk a D,overwrite a b D H F z=H z:=by
  let U:=innerDisk a D
  let V:=innerDisk b E
  have hUo:IsOpen U:=innerDisk_open ha hD
  have hUsub:closure U⊆D:=innerDisk_closure ha D ▸ hDnest
  have hVsub:closure V⊆E:=innerDisk_closure hb E ▸ hEnest
  let A:ℂ→ℂ:=fun z=>a⁻¹*z
  let B:ℂ→ℂ:=fun z=>b*z
  obtain ⟨bA,hA,hAK⟩:=actual_affine_QC_one (inv_ne_zero ha) 0
  obtain ⟨bB,hB,hBK⟩:=actual_affine_QC_one hb 0
  have hA':NoWanderingDomains.IsQCAnalytic A bA:=by simpa [A] using hA
  have hB':NoWanderingDomains.IsQCAnalytic B bB:=by simpa [B] using hB
  let J:=B∘F∘A
  obtain ⟨bFA,hFA,hFAK⟩:=actual_qc_comp_bound hF hA'
  obtain ⟨bJ,hJ,hJK⟩:=actual_qc_comp_bound hB' hFA
  have hJbound:bJ.K≤K:=calc
    _≤bB.K*bFA.K:=hJK
    _≤1*bFA.K:=mul_le_mul_of_nonneg_right hBK (by linarith [bFA.one_le_K])
    _=bFA.K:=one_mul _
    _≤γ.K*bA.K:=hFAK
    _≤γ.K*1:=mul_le_mul_of_nonneg_left hAK (by linarith [γ.one_le_K])
    _=γ.K:=mul_one _
    _≤K:=hγ
  let X:=W∩(closure U)ᶜ
  have hXo:IsOpen X:=hW.inter isClosed_closure.isOpen_compl
  have hXFront:frontier D⊆X:=fun z hz=>⟨hFront hz,fun he=>hz.2 (hD.interior_eq.symm ▸ hUsub he)⟩
  let Y:=innerDisk a X
  have hYo:IsOpen Y:=innerDisk_open ha hXo
  have hYFront:frontier U⊆Y:=by
    have he:frontier U=innerDisk a (frontier D):=
      ((Homeomorph.mulLeft₀ a ha).image_frontier D).symm
    rw [he]
    exact image_mono hXFront
  have hJH:EqOn J H Y:=by
    rintro _ ⟨z,hz,rfl⟩
    change b*F (a⁻¹*(a*z))=H (a*z)
    rw [←mul_assoc,inv_mul_cancel₀ ha,one_mul,hFO z (fun h=>hz.2 (subset_closure h)),hEq z hz.1]
  let G:=overwrite a b D H F
  have hGU:EqOn G J U:=by intro z hz;exact if_pos hz
  have hGO:EqOn G H Uᶜ:=by intro z hz;exact if_neg hz
  have hGY:EqOn G H Y:=by
    intro z hz
    by_cases he:z∈U
    · exact (hGU he).trans (hJH hz)
    · exact hGO he
  have hLocal(z:ℂ):∃P:ℂ→ℂ,∃bP:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic P bP∧bP.K≤K∧P=ᶠ[𝓝 z]G:=by
    by_cases hz:z∈U
    · exact ⟨J,bJ,hJ,hJbound,Filter.eventually_of_mem (hUo.mem_nhds hz) (fun _ hx=>(hGU hx).symm)⟩
    by_cases hc:z∈closure U
    · have hFr:z∈frontier U:=⟨hc,by rwa [hUo.interior_eq]⟩
      exact ⟨H,β,hH,hβ,Filter.eventually_of_mem (hYo.mem_nhds (hYFront hFr)) (fun _ hx=>(hGY hx).symm)⟩
    · exact ⟨H,β,hH,hβ,Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hc)
        (fun w hw=>(hGO (fun he=>hw (subset_closure he))).symm)⟩
  have hGc:Continuous G:=continuous_iff_continuousAt.2 (fun z=>by
    obtain ⟨P,bP,hP,_,he⟩:=hLocal z
    exact hP.1.1.continuous.continuousAt.congr he)
  have hJU:J '' U=V:=by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact mem_image_of_mem _ (hFD ▸ mem_image_of_mem F ((innerDisk_mem ha).1 hw))
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨v,hv,he⟩:w∈F '' D:=hFD.symm ▸ hw
      refine ⟨a*v,mem_image_of_mem _ hv,?_⟩
      change b*F (a⁻¹*(a*v))=b*w
      rw [←mul_assoc,inv_mul_cancel₀ ha,one_mul,he]
  have hGi:Injective G:=by
    intro z w he
    by_cases hz:z∈U <;> by_cases hw:w∈U
    · exact hJ.1.1.injective ((hGU hz).symm.trans (he.trans (hGU hw)))
    · exfalso
      have hzV:J z∈V:=hJU ▸ mem_image_of_mem J hz
      rw [←hGU hz,he,hGO hw] at hzV
      obtain ⟨p,hp,hpEq⟩:H w∈H '' U:=hHI.symm ▸ hzV
      exact hw (hH.1.1.injective hpEq ▸ hp)
    · exfalso
      have hwV:J w∈V:=hJU ▸ mem_image_of_mem J hw
      rw [←hGU hw,←he,hGO hz] at hwV
      obtain ⟨p,hp,hpEq⟩:H z∈H '' U:=hHI.symm ▸ hwV
      exact hz (hH.1.1.injective hpEq ▸ hp)
    · exact hH.1.1.injective ((hGO hz).symm.trans (he.trans (hGO hw)))
  have hGs:Surjective G:=by
    intro z
    by_cases hz:z∈V
    · obtain ⟨w,hw,he⟩:z∈J '' U:=hJU.symm ▸ hz
      exact ⟨w,(hGU hw).trans he⟩
    · obtain ⟨w,he⟩:=hH.1.1.surjective z
      have hw:w∉U:=by
        intro hw
        apply hz
        change z∈innerDisk b E
        rw [←hHI,←he]
        exact mem_image_of_mem H hw
      exact ⟨w,(hGO hw).trans he⟩
  have hGhomeo:IsHomeomorph G:=⟨hGc,(fun O hO=>hO.image_of_continuousOn_of_injOn (E:=ℂ) (F:=ℂ)
    hGc.continuousOn hGi.injOn rfl),hGi,hGs⟩
  obtain ⟨δ,hδ,hDK⟩:=actual_qc_of_local_global_comparisons hGhomeo hK hLocal
  have hG0:G 0=0:=by
    rw [hGU ((innerDisk_mem ha).2 (by simpa using hD0))]
    change b*F (a⁻¹*0)=0
    rw [mul_zero,hF0,mul_zero]
  have hGD:G '' D=E:=by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      by_cases hwU:w∈U
      · rw [hGU hwU]
        exact hVsub (subset_closure (hJU ▸ mem_image_of_mem J hwU))
      · rw [hGO hwU]
        exact hHD ▸ mem_image_of_mem H hw
    · intro hz
      by_cases h:z∈V
      · obtain ⟨w,hw,he⟩:z∈J '' U:=hJU.symm ▸ h
        exact ⟨w,hUsub (subset_closure hw),(hGU hw).trans he⟩
      · obtain ⟨w,hw,he⟩:z∈H '' D:=hHD.symm ▸ hz
        have hwU:w∉U:=by
          intro hew
          apply h
          change z∈innerDisk b E
          rw [←hHI,←he]
          exact mem_image_of_mem H hew
        exact ⟨w,hw,(hGO hwU).trans he⟩
  exact ⟨δ,hδ,hDK,hG0,hGD,fun z hz=>hGO hz⟩

theorem actual_deck_equivariant_extension {a b:ℂ}
    (ha₀:0<‖a‖)(ha:‖a‖<1)(hb₀:0<‖b‖)(hb:‖b‖<1)
    {D E:Set ℂ}(hD:IsOpen D)(hE:IsOpen E)(hDb:Bornology.IsBounded D)
    (hD0:(0:ℂ)∈D)(hE0:(0:ℂ)∈E)
    (hDnest:innerDisk a (closure D)⊆D)(hEnest:innerDisk b (closure E)⊆E)
    {H:ℂ→ℂ}{β:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H β)(hH0:H 0=0)(hHD:H '' D=E)
    (hHI:H '' innerDisk a D=innerDisk b E)
    {W:Set ℂ}(hW:IsOpen W)(hFront:frontier D⊆W)
    (hEq:∀z∈W,H (a*z)=b*H z):
    ∃G:ℂ→ℂ,∃bG:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic G bG∧G 0=0∧
      (∀z:ℂ,G (a*z)=b*G z)∧EqOn G H (closure D\innerDisk a D):=by
  have ha0:a≠0:=norm_ne_zero_iff.1 ha₀.ne'
  have hb0:b≠0:=norm_ne_zero_iff.1 hb₀.ne'
  let U:=innerDisk a D
  let F:ℕ→ℂ→ℂ:=Nat.rec H (fun _ J=>overwrite a b D H J)
  have hF0:F 0=H:=rfl
  have hFS(j:ℕ):F (j+1)=overwrite a b D H (F j):=rfl
  have hAll(j:ℕ):∃γ:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic (F j) γ∧γ.K≤β.K∧F j 0=0∧
      F j '' D=E∧∀z∉U,F j z=H z:=by
    induction j with
    | zero=>exact ⟨β,hH,le_rfl,hH0,hHD,fun _ _=>rfl⟩
    | succ j ih=>
      obtain ⟨γ,hγ,hK,h0,hImg,hOut⟩:=ih
      have hNew:=actual_deck_overwrite_step ha0 hb0 hD hE hD0 hE0 hDnest hEnest hH hγ
        β.one_le_K le_rfl hK hH0 h0 hHD hImg hHI hOut hW hFront hEq
      exact hNew
  choose γ hF hFK hFzero hFimg hFout using hAll
  have hFinner(j:ℕ)(z:ℂ)(hz:z∈D):F (j+1) (a*z)=b*F j z:=by
    rw [hFS]
    change overwrite a b D H (F j) (a*z)=b*F j z
    unfold overwrite
    have hzU:a*z∈innerDisk a D:=⟨z,hz,rfl⟩
    rw [if_pos hzU,←mul_assoc,inv_mul_cancel₀ ha0,one_mul]
  have hStab(j:ℕ)(z:ℂ)(hz:z∉innerDisk (a^(j+1)) D):F (j+1) z=F j z:=by
    induction j generalizing z with
    | zero=>
      have hz':z∉U:=by simpa [U] using hz
      exact hFout 1 z hz'
    | succ j ih=>
      by_cases hzU:z∈U
      · let w:=a⁻¹*z
        have hw:w∈D:=(innerDisk_mem ha0).1 hzU
        have hwz:a*w=z:=by dsimp [w];rw [←mul_assoc,mul_inv_cancel₀ ha0,one_mul]
        have hwNot:w∉innerDisk (a^(j+1)) D:=by
          rintro ⟨v,hv,he⟩
          apply hz
          refine ⟨v,hv,?_⟩
          change a^(j+1)*v=w at he
          change a^(j+1+1)*v=z
          rw [pow_succ',mul_assoc,he,hwz]
        rw [←hwz,hFinner (j+1) w hw,hFinner j w hw,ih w hwNot]
      · rw [hFout (j+1+1) z hzU,hFout (j+1) z hzU]
  obtain ⟨R,hR⟩:=hDb.subset_ball (0:ℂ)
  let M:=max R 1
  have hM:0<M:=zero_lt_one.trans_le (le_max_right _ _)
  have hBound(z:ℂ)(hz:z∈D):‖z‖≤M:=(mem_ball_zero_iff.1 (hR hz)).le.trans (le_max_left _ _)
  have hStabEv(z:ℂ)(hz:z≠0):∃N:ℕ,∀j≥N,F (j+1) z=F j z:=by
    have hT:Tendsto (fun j:ℕ=>‖a‖^j*M) atTop (𝓝 0):=by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha₀.le ha).mul_const M
    obtain ⟨N,hN⟩:=eventually_atTop.1 (hT.eventually (Iio_mem_nhds (norm_pos_iff.2 hz)))
    refine ⟨N,fun j hj=>hStab j z ?_⟩
    rintro ⟨x,hx,he⟩
    have hN':‖a‖^(j+1)*M<‖z‖:=hN (j+1) (by omega)
    have hh:‖z‖≤‖a‖^(j+1)*M:=by
      rw [←he,norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_left (hBound _ hx) (by positivity)
    linarith
  have hQC(j:ℕ):NoWanderingDomains.IsQCGeometric (F j) β.K:=
    NoWanderingDomains.isQCGeometric_of_isQCAnalytic β.one_le_K (normInf_bound_of_K_le β.one_le_K (hFK j)) (hF j)
  let p:ℂ:=((M+1:ℝ):ℂ)
  have hp0:p≠0:=by dsimp [p];exact_mod_cast (show M+1≠0 by linarith)
  have hpU:p∉U:=by
    intro hp
    have hpD:p∈D:=hDnest (show p∈innerDisk a (closure D) from image_mono subset_closure hp)
    have hh:=hBound p hpD
    rw [show ‖p‖=M+1 from by dsimp [p];rw [norm_real,Real.norm_of_nonneg (by linarith)]] at hh
    linarith
  have hHp:H p≠0:=fun he=>hp0 (hH.1.1.injective (he.trans hH0.symm))
  obtain ⟨φ,J,hφ,hJ,hlim⟩:=NoWanderingDomains.exists_subseq_tendstoLocallyUniformly_isQCGeometric
    hQC hp0.symm hHp.symm hFzero (fun j=>hFout j p hpU)
  have hJhomeo:J 0=0:=tendsto_nhds_unique_of_eventuallyEq
    (hlim.tendstoLocallyUniformlyOn.tendsto_at (mem_univ (0:ℂ))) tendsto_const_nhds
    (Filter.Eventually.of_forall fun j=>hFzero (φ j))
  obtain ⟨bJ,_,hJQC⟩:=NoWanderingDomains.isQCAnalytic_of_isQCGeometric hJ.1 hJ
  have hFull(z:ℂ):Tendsto (fun j=>F j z) atTop (𝓝 (J z)):=by
    by_cases hz:z=0
    · subst z;rw [hJhomeo]
      simpa only [hFzero] using tendsto_const_nhds
    · obtain ⟨N,hN⟩:=hStabEv z hz
      have hConst(k:ℕ):F (N+k) z=F N z:=by
        induction k with
        | zero=>simp
        | succ k ih=>exact (hN (N+k) (Nat.le_add_right _ _)).trans ih
      have hEv:(fun j=>F j z)=ᶠ[atTop](fun _=>F N z):=eventually_atTop.2
        ⟨N,fun j hj=>by simpa [Nat.add_sub_of_le hj] using hConst (j-N)⟩
      have hEq:J z=F N z:=tendsto_nhds_unique_of_eventuallyEq
        (hlim.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z)) tendsto_const_nhds (hEv.comp_tendsto hφ.tendsto_atTop)
      rw [hEq]
      exact tendsto_const_nhds.congr' hEv.symm
  have hJH(z:ℂ)(hz:z∉U):J z=H z:=tendsto_nhds_unique_of_eventuallyEq (hFull z) tendsto_const_nhds
    (Filter.Eventually.of_forall fun j=>hFout j z hz)
  have hJE(z:ℂ)(hz:z∈D):J (a*z)=b*J z:=by
    have h₁: Tendsto (fun j:ℕ=>F (j+1) (a*z)) atTop (𝓝 (J (a*z))):=
      (hFull (a*z)).comp (tendsto_add_atTop_nat 1)
    have h₂: Tendsto (fun j:ℕ=>b*F j z) atTop (𝓝 (b*J z)):=(hFull z).const_mul b
    exact tendsto_nhds_unique_of_eventuallyEq h₁ h₂ (Filter.Eventually.of_forall fun j=>hFinner j z hz)
  obtain ⟨ρ,hρ,hρD⟩:=Metric.mem_nhds_iff.1 (hD.mem_nhds hD0)
  let r:=‖a‖*ρ/2
  have hr:0<r:=half_pos (mul_pos ha₀ hρ)
  have hJexp(z:ℂ)(hz:z∈ball (0:ℂ) r):J (a⁻¹*z)=b⁻¹*J z:=by
    have hd:a⁻¹*z∈D:=hρD (mem_ball_zero_iff.2 (by
      rw [norm_mul,norm_inv,mul_comm,←div_eq_mul_inv,div_lt_iff₀ ha₀]
      have h:=mem_ball_zero_iff.1 hz
      dsimp [r] at h
      nlinarith [mul_pos ha₀ hρ]))
    have h:=hJE _ hd
    rw [←mul_assoc,mul_inv_cancel₀ ha0,one_mul] at h
    rw [h,←mul_assoc,inv_mul_cancel₀ hb0,one_mul]
  obtain ⟨G,bG,hG,_,hG0,hGJ,hGexp⟩:=actual_homothetic_QC_extension hJQC hJhomeo
    (by rw [norm_inv];exact (one_lt_inv₀ ha₀).2 ha)
    (by rw [norm_inv];exact (one_lt_inv₀ hb₀).2 hb) hr hJexp
  have hGstep(z:ℂ):G (a*z)=b*G z:=by
    have he:=hGexp (a*z)
    rw [←mul_assoc,inv_mul_cancel₀ ha0,one_mul] at he
    rw [he,←mul_assoc,mul_inv_cancel₀ hb0,one_mul]
  have hAD:MapsTo (fun z=>a*z) D D:=fun z hz=>hDnest (mem_image_of_mem _ (subset_closure hz))
  have hJpow(z:ℂ)(hz:z∈D)(k:ℕ):a^k*z∈D∧J (a^k*z)=b^k*J z:=by
    induction k with
    | zero=>simpa using hz
    | succ k ih=>rw [pow_succ',mul_assoc,pow_succ',mul_assoc,hJE _ ih.1,ih.2];exact ⟨hAD ih.1,rfl⟩
  have hGpow(z:ℂ)(k:ℕ):G (a^k*z)=b^k*G z:=by
    induction k with
    | zero=>simp
    | succ k ih=>rw [pow_succ',mul_assoc,hGstep,ih,pow_succ',mul_assoc]
  have hGJD:EqOn G J D:=by
    intro z hz
    have hT:Tendsto (fun k:ℕ=>a^k*z) atTop (𝓝 0):=by simpa using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha).mul_const z
    obtain ⟨k,hk⟩:∃k:ℕ,a^k*z∈ball (0:ℂ) r:=(hT.eventually (ball_mem_nhds 0 hr)).exists
    have he:=hGJ hk
    rw [hGpow,(hJpow z hz k).2] at he
    exact mul_left_cancel₀ (pow_ne_zero _ hb0) he
  have hGJcl:EqOn G J (closure D):=hGJD.closure hG.1.1.continuous hJQC.1.1.continuous
  exact ⟨G,bG,hG,hG0,hGstep,fun z hz=>(hGJcl hz.1).trans (hJH z hz.2)⟩

end GeneralMultibrot.ActualAKLSDeckOverwrite

