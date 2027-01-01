/- The closed physical multiplier shell is connected on the entire
logarithmic cover, using the actual nested QC contour normalization.
The global equivariant extension therefore admits one uniquely
matched logarithm on the whole shell. Matching its two actual
boundary anchors determines the transverse deck exactly. -/
module
public import GeneralMultibrot.ActualAKLSLiftedQuotientPhaseSew
public import GeneralMultibrot.ActualAKLSDeckOverwrite

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.CanonicalWinding
open GeneralMultibrot.ActualAKLSNestedContourNormalization
open GeneralMultibrot.ActualAKLSNestedLogNormalization
open GeneralMultibrot.ActualAKLSHomotheticLogLift
open GeneralMultibrot.ActualAKLSLiftedQuotientPhaseSew
open GeneralMultibrot.ActualAKLSDeckOverwrite
namespace GeneralMultibrot.ActualAKLSEquivariantShellLog
set_option maxHeartbeats 4000000

theorem actual_closed_shell_log_preconnected {a:ℂ}(ha0:a≠0)
    {F:ℂ→ℂ}{bF:NoWanderingDomains.BeltramiCoeff}(hF:NoWanderingDomains.IsQCAnalytic F bF)
    (hF0:0∈diskImage F)(hNest:innerDisk a (closure (diskImage F))⊆diskImage F):
    IsPreconnected (exp ⁻¹' (closure (diskImage F)\innerDisk a (diskImage F))):=by
  let D:=diskImage F
  let A:ℕ→ℂ→ℂ:=fun j=>if j=0 then F else fun z=>a*F z
  have hA0:A 0=F:=by simp [A]
  have hA1:A 1=(fun z=>a*F z):=by simp [A]
  obtain ⟨bA,hA⟩:=qc_affine (a:=a) ha0 0
  have hA':NoWanderingDomains.IsQCAnalytic (fun z:ℂ=>a*z) bA:=by simpa using hA
  obtain ⟨bAF,hAF⟩:=qc_comp hA' hF
  let β:ℕ→NoWanderingDomains.BeltramiCoeff:=fun j=>if j=0 then bF else bAF
  have hQC(j:ℕ)(hj:j<2):NoWanderingDomains.IsQCAnalytic (A j) (β j):=by
    by_cases h:j=0
    · simp [A,β,h,hF]
    · simpa [A,β,h,Function.comp_def] using hAF
  have hAD:A 1 '' ball (0:ℂ) 1=innerDisk a D:=by
    rw [hA1]
    change ((fun z:ℂ=>a*z) ∘ F) '' ball (0:ℂ) 1=(fun z:ℂ=>a*z) '' (F '' ball (0:ℂ) 1)
    rw [image_comp]
  have hAC:A 1 '' closedBall (0:ℂ) 1=innerDisk a (closure D):=by
    rw [hA1,show closure D=F '' closedBall (0:ℂ) 1 from actual_diskImage_closure hF]
    change ((fun z:ℂ=>a*z) ∘ F) '' closedBall (0:ℂ) 1=(fun z:ℂ=>a*z) '' (F '' closedBall (0:ℂ) 1)
    rw [image_comp]
  let r:ℕ→ℝ:=fun j=>(1/2:ℝ)^j
  have hR(j:ℕ):0<r j:=pow_pos (by norm_num) _
  have hDec(i j:ℕ)(h:i<j):r j<r i:=pow_lt_pow_right_of_lt_one₀ (a:=(1/2:ℝ)) (by norm_num) (by norm_num) h
  obtain ⟨P,bP,hP,hP0,hImg,hCol⟩:=actual_nested_contour_normalization 2 (by omega) A β hQC r
    (fun i _=>hR i) (fun i j hij _=>hDec i j hij) (by
      intro i j hij hj
      have hi:i=0:=by omega
      have hj':j=1:=by omega
      rw [hi,hj',hA0,hAC]
      exact hNest) (by
      change 0∈A 1 '' ball (0:ℂ) 1
      rw [hAD]
      exact (innerDisk_mem ha0).2 (by simpa using hF0))
  obtain ⟨Plog,hPlogE,_⟩:=actual_QC_has_global_exp_lift hP hP0
  have hOuter:P '' D=ball 0 1:=by
    have h:=hImg 0 (by omega)
    rw [hA0] at h
    simpa [r,D,diskImage] using h
  have hOuterC:P '' closure D=closedBall 0 1:=by
    rw [show closure D=F '' closedBall (0:ℂ) 1 from actual_diskImage_closure hF]
    exact exact_round_closed_image hP hF one_pos hOuter
  have hInner:P '' innerDisk a D=ball 0 (1/2:ℝ):=by
    have h:=hImg 1 (by omega)
    rw [hAD] at h
    simpa [r] using h
  let C:=closure D\innerDisk a D
  have hMem(w:ℂ):w∈C↔P w∈closedBall (0:ℂ) 1\ball (0:ℂ) (1/2:ℝ):=by
    constructor
    · intro hw
      refine ⟨hOuterC ▸ mem_image_of_mem P hw.1,?_⟩
      intro h
      obtain ⟨z,hz,he⟩:=hInner.symm ▸ h
      exact hw.2 (hP.1.1.injective he ▸ hz)
    · intro hw
      obtain ⟨z,hz,he⟩:=hOuterC.symm ▸ hw.1
      exact ⟨hP.1.1.injective he ▸ hz,fun h=>hw.2 (hInner ▸ mem_image_of_mem P h)⟩
  let S:Set ℂ:={z|z.re∈Icc (Real.log (1/2:ℝ)) 0}
  have hS:IsPreconnected S:=((convex_Icc (Real.log (1/2:ℝ)) 0).linear_preimage Complex.reLm).isPreconnected
  have hEq:exp ⁻¹' C=Plog ⁻¹' S:=by
    ext z
    change exp z∈C↔ (Plog z).re∈Icc (Real.log (1/2:ℝ)) 0
    rw [hMem,←hPlogE]
    simp only [mem_diff,mem_closedBall_zero_iff,mem_ball_zero_iff,norm_exp,not_lt,mem_Icc,
      Real.exp_le_one_iff,←Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<1/2)]
    tauto
  change IsPreconnected (exp ⁻¹' C)
  rw [hEq]
  have hImage:Plog ⁻¹' S=Plog.symm '' S:=by
    ext w
    constructor
    · intro hw
      exact ⟨Plog w,hw,Plog.symm_apply_apply w⟩
    · rintro ⟨q,hq,rfl⟩
      change Plog (Plog.symm q)∈S
      rw [Plog.apply_symm_apply]
      exact hq
  rw [hImage]
  exact hS.image _ Plog.symm.continuous.continuousOn

/-- Match the global log of the actual homothetic extension to the
one sewn lift on the entire physical fundamental shell. The actual
base and inner contour labels rule out every spurious angular turn. -/
theorem actual_equivariant_log_extension_of_shell_match
    {a b u v:ℂ}(ha0:a≠0)(hu:exp u=a)(hv:exp v=b)
    {F:ℂ→ℂ}{bF:NoWanderingDomains.BeltramiCoeff}(hF:NoWanderingDomains.IsQCAnalytic F bF)
    (hF0:0∈diskImage F)(hNest:innerDisk a (closure (diskImage F))⊆diskImage F)
    {G H M:ℂ→ℂ}{bG:NoWanderingDomains.BeltramiCoeff}
    (hG:NoWanderingDomains.IsQCAnalytic G bG)(hG0:G 0=0)
    (hGeq:∀w,G (a*w)=b*G w)
    (hMc:Continuous M)(hME:∀z,exp (M z)=H (exp z))
    (hGH:EqOn G H (closure (diskImage F)\innerDisk a (diskImage F)))
    {z₀:ℂ}(hMark:exp z₀∈frontier (diskImage F))(hMarkL:M (z₀+u)=M z₀+v):
    ∃N:ℂ≃ₜℂ,(∀z,exp (N z)=G (exp z))∧
      (∀z,N (z+angularDeck)=N z+angularDeck)∧(∀z,N (z+u)=N z+v)∧
      EqOn N M (exp ⁻¹' (closure (diskImage F)\innerDisk a (diskImage F))):=by
  let D:=diskImage F
  let C:=closure D\innerDisk a D
  let S:=exp ⁻¹' C
  have hDo:IsOpen D:=hF.1.1.isOpenMap _ isOpen_ball
  have hS:IsPreconnected S:=actual_closed_shell_log_preconnected ha0 hF hF0 hNest
  have hNot:exp z₀∉D:=by
    intro h
    exact hMark.2 (hDo.interior_eq.symm ▸ h)
  have h0:z₀∈S:=by
    refine ⟨hMark.1,fun h=>hNot (hNest ?_)⟩
    exact image_mono subset_closure h
  have h1:z₀+u∈S:=by
    have he:exp (z₀+u)=a*exp z₀:=by rw [exp_add,hu,mul_comm]
    change exp (z₀+u)∈C
    rw [he]
    refine ⟨subset_closure (hNest (mem_image_of_mem _ hMark.1)),?_⟩
    intro hz
    have hZ: a⁻¹*(a*exp z₀)∈D:=(innerDisk_mem ha0).1 hz
    rw [←mul_assoc,inv_mul_cancel₀ ha0,one_mul] at hZ
    exact hNot hZ
  obtain ⟨E,hEE,hED⟩:=actual_QC_has_global_exp_lift hG hG0
  let c:=M z₀-E z₀
  have hc:exp c=1:=by
    dsimp [c]
    rw [exp_sub,hME,hEE,hGH h0,div_self]
    intro hz
    exact (exp_ne_zero (M z₀)) ((hME z₀).trans hz)
  let N:ℂ≃ₜℂ:=E.trans (Homeomorph.addRight c)
  have hNE(z:ℂ):exp (N z)=G (exp z):=by
    change exp (E z+c)=G (exp z)
    rw [exp_add,hEE,hc,mul_one]
  have hND(z:ℂ):N (z+angularDeck)=N z+angularDeck:=by
    change E (z+angularDeck)+c=E z+c+angularDeck
    rw [hED];ring
  have hN0:N z₀=M z₀:=by change E z₀+(M z₀-E z₀)=M z₀;ring
  have hEq:EqOn N M S:=by
    intro z hz
    have h:=log_unique hS N.continuous.continuousOn hMc.continuousOn
      (fun z hz=>by rw [hNE,hME,hGH hz]) h0 hz
    rw [hN0] at h
    linear_combination h
  have hN1:N (z₀+u)=N z₀+v:=by rw [hEq h1,hEq h0,hMarkL]
  have hExp(z:ℂ):exp (N (z+u))=exp (N z+v):=by
    rw [hNE,exp_add,hu,mul_comm (exp z) a,hGeq,exp_add,hNE,hv,mul_comm]
  refine ⟨N,hNE,hND,?_,hEq⟩
  intro z
  have hA:Continuous (fun z:ℂ=>N (z+u)):=N.continuous.comp (continuous_id.add continuous_const)
  have hB:Continuous (fun z:ℂ=>N z+v):=N.continuous.add continuous_const
  have he:=log_unique (S:=(univ:Set ℂ)) isPreconnected_univ
    hA.continuousOn hB.continuousOn (fun q _=>hExp q) (mem_univ z₀) (mem_univ z)
  change N (z+u)-N (z₀+u)=(N z+v)-(N z₀+v) at he
  rw [hN1] at he
  linear_combination he

end GeneralMultibrot.ActualAKLSEquivariantShellLog
