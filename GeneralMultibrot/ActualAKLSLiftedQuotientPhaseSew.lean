/- Actual finite marked multiplier-cylinder quotient sewing with
one exact *global* logarithmic lift.  Both complete real-time
contour logs and every disconnected compact trace lift are retained.
No angle-side correspondence or strip nesting is assumed proved here;
the actual physical nested disk/trace hypotheses are explicit. -/
module
public import GeneralMultibrot.ActualAKLSAnnularPhaseSpliceLift
public import GeneralMultibrot.ActualAKLSLogCollarCalibration
public import GeneralMultibrot.ActualAKLSNestedLogNormalization

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualAKLSNestedContourNormalization
open GeneralMultibrot.ActualAKLSAnnularPhaseSpliceLift
open GeneralMultibrot.ActualAKLSLogCollarCalibration
open GeneralMultibrot.ActualAKLSNestedLogNormalization
open GeneralMultibrot.ActualAKLSHomotheticLogLift
namespace GeneralMultibrot.ActualAKLSLiftedQuotientPhaseSew
set_option maxHeartbeats 6500000

def diskImage (F:ℂ→ℂ):Set ℂ:=F '' ball (0:ℂ) 1

lemma actual_diskImage_closure {F:ℂ→ℂ}{b:NoWanderingDomains.BeltramiCoeff}
    (hF:NoWanderingDomains.IsQCAnalytic F b):closure (diskImage F)=F '' closedBall (0:ℂ) 1:=by
  let H:=hF.1.1.homeomorph F
  change closure (H '' ball (0:ℂ) 1)=H '' closedBall (0:ℂ) 1
  rw [←H.image_closure,closure_ball (x:=(0:ℂ)) one_ne_zero]

lemma exact_round_closed_image {G F:ℂ→ℂ}{bG bF:NoWanderingDomains.BeltramiCoeff}
    (hG:NoWanderingDomains.IsQCAnalytic G bG)(hF:NoWanderingDomains.IsQCAnalytic F bF)
    {r:ℝ}(hr:0<r)(hEq:G '' diskImage F=ball 0 r):G '' (F '' closedBall (0:ℂ) 1)=closedBall 0 r:=by
  let Gh:=hG.1.1.homeomorph G
  rw [←actual_diskImage_closure hF]
  change Gh '' closure (diskImage F)=closedBall 0 r
  rw [Gh.image_closure,show Gh '' diskImage F=ball 0 r from hEq]
  exact closure_ball (x:=(0:ℂ)) hr.ne'

theorem actual_finite_lifted_quotient_phase_sew (m:ℕ)
    (A B:ℕ→ℂ→ℂ)(βA βB:ℕ→NoWanderingDomains.BeltramiCoeff)
    (hA:∀j≤m,NoWanderingDomains.IsQCAnalytic (A j) (βA j))
    (hB:∀j≤m,NoWanderingDomains.IsQCAnalytic (B j) (βB j))
    (hNA:∀i j,i<j→j≤m→ A j '' closedBall (0:ℂ) 1⊆diskImage (A i))
    (hNB:∀i j,i<j→j≤m→ B j '' closedBall (0:ℂ) 1⊆diskImage (B i))
    (hA0:(0:ℂ)∈diskImage (A m))(hB0:(0:ℂ)∈diskImage (B m))
    (JA JB:ℕ→ℝ→ℂ)
    (hJAc:∀j≤m,Continuous (JA j))(hJBc:∀j≤m,Continuous (JB j))
    (hJAE:∀j≤m,∀t:ℝ,exp (JA j t)=A j (exp (angularDeck*(t:ℂ))))
    (hJBE:∀j≤m,∀t:ℝ,exp (JB j t)=B j (exp (angularDeck*(t:ℂ))))
    (K:Fin m→Set ℂ)(hK:∀i,IsCompact (K i))
    (L:Fin m→ℂ→ℂ)(βL:Fin m→NoWanderingDomains.BeltramiCoeff)
    (hL:∀i,NoWanderingDomains.IsQCAnalytic (L i) (βL i))
    (hL0:∀i,L i 0=0)
    (LL:Fin m→ℂ→ℂ)(hLLc:∀i,Continuous (LL i))
    (hLLE:∀i z,exp (LL i z)=L i (exp z))
    (hKA:∀i,K i⊆diskImage (A i.val)\(A (i.val+1) '' closedBall (0:ℂ) 1))
    (hKB:∀i,L i '' K i⊆diskImage (B i.val)\(B (i.val+1) '' closedBall (0:ℂ) 1)):
    ∃H:ℂ→ℂ,∃βH:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H βH∧H 0=0∧
      (∀j≤m,H '' diskImage (A j)=diskImage (B j))∧
      (∀j≤m,∃V:Set ℂ,IsOpen V∧sphere (0:ℂ) 1⊆V∧∀z∈V,H (A j z)=B j z)∧
      ∃M:ℂ≃ₜℂ,(∀z,exp (M z)=H (exp z))∧
      (∀z,M (z+angularDeck)=M z+angularDeck)∧
      (∀j≤m,∀t:ℝ,M (JA j t)=JB j t)∧
      ∀i,∃O:Set ℂ,IsOpen O∧K i⊆O∧EqOn H (L i) O∧
        ∀z:ℂ,exp z∈O→M z=LL i z:=by
  let r(j:ℕ):ℝ:=(1/2:ℝ)^j
  have hR(j:ℕ):0<r j:=pow_pos (by norm_num) _
  have hDec(i j:ℕ)(h:i<j):r j<r i:=pow_lt_pow_right_of_lt_one₀ (a:=(1/2:ℝ)) (by norm_num) (by norm_num) h
  obtain ⟨GA,bGA,hGA,hGA0,hGAimg,hGAcol,NA,hNAE,hNAD,hNAL⟩:=
    actual_nested_log_contour_normalization m A βA hA r (fun i _=>hR i) (fun i j h _=>hDec i j h)
      hNA hA0 JA hJAc hJAE
  obtain ⟨GB,bGB,hGB,hGB0,hGBimg,hGBcol,NB,hNBE,hNBD,hNBL⟩:=
    actual_nested_log_contour_normalization m B βB hB r (fun i _=>hR i) (fun i j h _=>hDec i j h)
      hNB hB0 JB hJBc hJBE
  let EA:=hGA.1.1.homeomorph GA
  let EB:=hGB.1.1.homeomorph GB
  obtain ⟨bIA,hIA⟩:=hGA.inverse_isQCAnalytic
  obtain ⟨bIB,hIB⟩:=hGB.inverse_isQCAnalytic
  have hClosedA(j:ℕ)(hj:j≤m):GA '' (A j '' closedBall (0:ℂ) 1)=closedBall 0 (r j):=
    exact_round_closed_image hGA (hA j hj) (hR j) (hGAimg j hj)
  have hClosedB(j:ℕ)(hj:j≤m):GB '' (B j '' closedBall (0:ℂ) 1)=closedBall 0 (r j):=
    exact_round_closed_image hGB (hB j hj) (hR j) (hGBimg j hj)
  let K'(i:Fin m):Set ℂ:=GA '' K i
  have hNAinv(z:ℂ):exp (NA.symm z)=EA.symm (exp z):=by
    apply EA.injective
    rw [EA.apply_symm_apply]
    change GA (exp (NA.symm z))=exp z
    rw [←hNAE,NA.apply_symm_apply]
  have hNBinv(z:ℂ):exp (NB.symm z)=EB.symm (exp z):=by
    apply EB.injective
    rw [EB.apply_symm_apply]
    change GB (exp (NB.symm z))=exp z
    rw [←hNBE,NB.apply_symm_apply]
  let L'(i:Fin m):ℂ→ℂ:=GB ∘ L i ∘ EA.symm
  let LL'(i:Fin m):ℂ→ℂ:=NB ∘ LL i ∘ NA.symm
  have hLL'c(i:Fin m):Continuous (LL' i):=NB.continuous.comp ((hLLc i).comp NA.symm.continuous)
  have hLL'E(i:Fin m)(z:ℂ):exp (LL' i z)=L' i (exp z):=by
    change exp (NB (LL i (NA.symm z)))=GB (L i (EA.symm (exp z)))
    rw [hNBE,hLLE,hNAinv]
  have hL'(i:Fin m):∃b:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic (L' i) b:=by
    obtain ⟨bL,hL⟩:=qc_comp (hL i) hIA
    exact qc_comp hGB hL
  choose βL' hL' using hL'
  have hL'0(i:Fin m):L' i 0=0:=by
    change GB (L i (EA.symm 0))=0
    have he:EA.symm 0=0:=by
      apply EA.injective
      rw [EA.apply_symm_apply]
      change 0=GA 0
      exact hGA0.symm
    rw [he,hL0,hGB0]
  have hBandA(i:Fin m):K' i⊆roundBand (r (i.val+1)) (r i.val):=by
    rintro _ ⟨z,hz,rfl⟩
    have hA':GA z∈ball (0:ℂ) (r i.val):=hGAimg i.val (Nat.le_of_lt i.isLt) ▸ mem_image_of_mem GA (hKA i hz).1
    have hB':GA z∉closedBall (0:ℂ) (r (i.val+1)):=by
      intro h
      obtain ⟨w,hw,he⟩:GA z∈GA '' (A (i.val+1) '' closedBall (0:ℂ) 1):=
        (hClosedA (i.val+1) (by omega)).symm ▸ h
      exact (hKA i hz).2 (hGA.1.1.injective he ▸ hw)
    exact ⟨lt_of_not_ge (fun h=>hB' (mem_closedBall_zero_iff.2 h)),mem_ball_zero_iff.1 hA'⟩
  have hBandB(i:Fin m):L' i '' K' i⊆roundBand (r (i.val+1)) (r i.val):=by
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    change GB (L i (EA.symm (EA z)))∈_
    rw [EA.symm_apply_apply]
    have hZ:=hKB i (mem_image_of_mem _ hz)
    have hB':GB (L i z)∈ball (0:ℂ) (r i.val):=hGBimg i.val (Nat.le_of_lt i.isLt) ▸ mem_image_of_mem GB hZ.1
    have hA':GB (L i z)∉closedBall (0:ℂ) (r (i.val+1)):=by
      intro h
      obtain ⟨w,hw,he⟩:GB (L i z)∈GB '' (B (i.val+1) '' closedBall (0:ℂ) 1):=
        (hClosedB (i.val+1) (by omega)).symm ▸ h
      exact hZ.2 (hGB.1.1.injective he ▸ hw)
    exact ⟨lt_of_not_ge (fun h=>hA' (mem_closedBall_zero_iff.2 h)),mem_ball_zero_iff.1 hB'⟩
  have hFrag(i:Fin m):∃D:ℂ→ℂ,∃bD:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic D bD∧D 0=0∧
      ∃DL:ℂ→ℂ,Continuous DL∧(∀z,exp (DL z)=D (exp z))∧
      (∃V:Set ℂ,IsOpen V∧K' i⊆V∧EqOn D (L' i) V∧
        ∀z:ℂ,exp z∈V→DL z=LL' i z)∧
      ∃l R:ℝ,r (i.val+1)<l∧R<r i.val∧
        (∀z:ℂ,‖z‖≤l∨R≤‖z‖→D z=z)∧
        ∀z:ℂ,‖exp z‖≤l∨R≤‖exp z‖→DL z=z:=by
    by_cases hNonempty:(K' i).Nonempty
    · exact actual_round_annulus_QC_fragment_calibrated (hL' i) (hL'0 i) (hLL'c i) (hLL'E i)
        (hR (i.val+1)) (hDec i.val (i.val+1) (by omega))
        ((hK i).image hGA.1.1.continuous) hNonempty
        (fun z hz=>hBandA i hz) (fun z hz=>hBandB i (mem_image_of_mem _ hz))
    · obtain ⟨b,hb⟩:=qc_affine (a:=1) one_ne_zero 0
      have hId:NoWanderingDomains.IsQCAnalytic (id:ℂ→ℂ) b:=by
        change NoWanderingDomains.IsQCAnalytic (fun z:ℂ=>z) b
        simpa only [one_mul,add_zero] using hb
      have he:K' i=∅:=Set.not_nonempty_iff_eq_empty.1 hNonempty
      let x:ℝ:=(r (i.val+1)+r i.val)/2
      refine ⟨id,b,hId,rfl,id,continuous_id,fun _=>rfl,
        ⟨∅,isOpen_empty,he.symm ▸ Subset.rfl,by simp,by simp⟩,x,x,?_,?_,fun _ _=>rfl,fun _ _=>rfl⟩
      · dsimp [x];linarith [hDec i.val (i.val+1) (by omega)]
      · dsimp [x];linarith [hDec i.val (i.val+1) (by omega)]
  choose D bD hD hD0 DL hDL hDLE hDU hSupp using hFrag
  obtain ⟨J,E,bJ,hJ,hE,hEE,_,_,hJpatch,hJcol,hJimg,hJ0⟩:=
    actual_round_phase_splice_lift m r (fun i _=>hR i) (fun i j h _=>hDec i j h)
      K' L' LL' hBandA D DL bD hD hDL hDLE hDU hSupp
  obtain ⟨bJA,hJA⟩:=qc_comp hJ hGA
  obtain ⟨bH,hH⟩:=qc_comp hIB hJA
  let H:=EB.symm ∘ J ∘ GA
  let M:=NB.symm ∘ E ∘ NA
  have hH0:H 0=0:=by
    change EB.symm (J (GA 0))=0
    rw [hGA0,hJ0]
    apply EB.injective
    rw [EB.apply_symm_apply]
    change 0=GB 0
    exact hGB0.symm
  have hMc:Continuous M:=NB.symm.continuous.comp (hE.comp NA.continuous)
  have hME(z:ℂ):exp (M z)=H (exp z):=by
    change exp (NB.symm (E (NA z)))=EB.symm (J (GA (exp z)))
    rw [hNBinv,hEE,hNAE]
  obtain ⟨hMH,hMD⟩:=actual_any_exp_log_lift_homeomorph hH hH0 hMc hME
  refine ⟨H,bH,hH,hH0,?_,?_,hMH.homeomorph M,hME,hMD,?_,?_⟩
  · intro j hj
    rw [show H=EB.symm ∘ J ∘ GA from rfl,image_comp,image_comp]
    change EB.symm '' (J '' (GA '' (A j '' ball (0:ℂ) 1)))=diskImage (B j)
    rw [hGAimg j hj,hJimg j hj,←hGBimg j hj]
    change EB.symm '' (EB '' diskImage (B j))=diskImage (B j)
    rw [←image_comp,Homeomorph.symm_comp_self,image_id]
  · intro j hj
    obtain ⟨U,hU,hUS,hAU⟩:=hGAcol j (by omega)
    obtain ⟨V,hV,hVS,hBV⟩:=hGBcol j (by omega)
    obtain ⟨W,hW,hWS,hJW,_⟩:=hJcol j hj
    let X:=U∩V∩(fun z:ℂ=>(r j:ℂ)*z)⁻¹' W
    refine ⟨X,(hU.inter hV).inter (hW.preimage (by fun_prop)),?_,?_⟩
    · intro z hz
      refine ⟨⟨hUS hz,hVS hz⟩,hWS ?_⟩
      rw [mem_sphere_zero_iff_norm,norm_mul,norm_real,Real.norm_of_nonneg (hR j).le,
        mem_sphere_zero_iff_norm.1 hz,mul_one]
    · intro z hz
      change EB.symm (J (GA (A j z)))=B j z
      rw [hAU z hz.1.1]
      have hMem:(r j:ℂ)*z∈W:=hz.2
      rw [hJW hMem]
      change EB.symm ((r j:ℂ)*z)=B j z
      rw [←hBV z hz.1.2]
      exact EB.symm_apply_apply _
  · intro j hj t
    change NB.symm (E (NA (JA j t)))=JB j t
    rw [hNAL j hj t]
    obtain ⟨W,hW,hWS,_,hJE⟩:=hJcol j hj
    have hUnit:‖exp (angularDeck*(t:ℂ))‖=1:=by rw [norm_exp];unfold angularDeck;simp [mul_re,mul_im]
    have hMem:exp (log (r j:ℂ)+angularDeck*(t:ℂ))∈W:=by
      apply hWS
      rw [mem_sphere_zero_iff_norm,exp_add,exp_log (ofReal_ne_zero.2 (hR j).ne'),
        norm_mul,norm_real,Real.norm_of_nonneg (hR j).le,hUnit,mul_one]
    rw [hJE _ hMem,←hNBL j hj t,NB.symm_apply_apply]
  · intro i
    obtain ⟨W,hW,hKW,hJW,hJE⟩:=hJpatch i
    let O:=GA⁻¹' W
    refine ⟨O,hW.preimage hGA.1.1.continuous,fun z hz=>hKW (mem_image_of_mem _ hz),?_,?_⟩
    · intro z hz
      change EB.symm (J (GA z))=L i z
      rw [hJW hz]
      change EB.symm (EB (L i (EA.symm (EA z))))=L i z
      rw [EA.symm_apply_apply,EB.symm_apply_apply]
    · intro z hz
      change NB.symm (E (NA z))=LL i z
      have hMem:exp (NA z)∈W:=by rw [hNAE];exact hz
      rw [hJE _ hMem]
      change NB.symm (NB (LL i (NA.symm (NA z))))=LL i z
      rw [NA.symm_apply_apply,NB.symm_apply_apply]

end GeneralMultibrot.ActualAKLSLiftedQuotientPhaseSew
