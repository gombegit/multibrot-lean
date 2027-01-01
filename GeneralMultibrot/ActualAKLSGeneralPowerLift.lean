/- Genuine normalized degree-d topological lift of an arbitrary
sense-preserving ambient homeomorphism fixing the origin.
Positive orientation is used through the actual winding witness,
not an assumed branch of the logarithm on the punctured plane. -/
module
public import GeneralMultibrot.ActualAKLSPowerTopologicalLift
public import GeneralMultibrot.ActualUniformGRTubingQC
public import GeneralMultibrot.CanonicalWinding

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real
open GeneralMultibrot.CanonicalWinding
namespace GeneralMultibrot.ActualAKLSGeneralPowerLift
set_option maxHeartbeats 3800000

/-- Actual sense-preserving image circles about every center
have the same genuine logarithmic period. -/
theorem actual_homeomorph_log_winding {H:ℂ→ℂ}(hH:NoWanderingDomains.SensePreserving H):
    ∃L:ℂ × ℂ→ℂ,Continuous L∧
      (∀x z:ℂ,exp (L (x,z))=H (x+exp z)-H x)∧
      (∀x z:ℂ,L (x,z+2*(Real.pi:ℂ)*I)-L (x,z)=2*(Real.pi:ℂ)*I):=by
  let F:ℂ × ℂ→ℂ:=fun p=>H (p.1+exp p.2)-H p.1
  have hFc:Continuous F:=(hH.1.continuous.comp
    (continuous_fst.add (continuous_exp.comp continuous_snd))).sub (hH.1.continuous.comp continuous_fst)
  have hF0(p:ℂ × ℂ):F p ≠ 0:=by
    intro he
    have hE:=hH.1.injective (sub_eq_zero.1 he)
    change p.1+exp p.2=p.1 at hE
    exact exp_ne_zero _ (by linear_combination hE)
  have hSc:IsSimplyConnected (univ:Set (ℂ × ℂ)):=
    (convex_univ (𝕜:=ℝ) (E:=ℂ × ℂ)).isSimplyConnected ⟨(0,0),mem_univ _⟩
  obtain ⟨L,hL,hExp⟩:=Complex.exists_continuousOn_eqOn_exp_comp hSc isOpen_univ hFc.continuousOn
    (by rintro ⟨p,_,he⟩;exact hF0 p he)
  have hLc:Continuous L:=continuousOn_univ.mp hL
  have hE(x z:ℂ):exp (L (x,z))=H (x+exp z)-H x:=hExp (mem_univ _)
  let T:ℂ:=2*(Real.pi:ℂ)*I
  have hT:exp T=1:=exp_two_pi_mul_I
  let S:ℂ × ℂ→ℂ × ℂ:=fun p=>(p.1,p.2+T)
  have hSc':Continuous S:=by unfold S;fun_prop
  have hShared(p:ℂ × ℂ):exp (L (S p))=exp (L p):=by
    change exp (L (p.1,p.2+T))=exp (L (p.1,p.2))
    rw [hE,hE,exp_add,hT,mul_one]
  have hConst(p q:ℂ × ℂ):L (S p)-L p=L (S q)-L q:=by
    have he:=log_unique (S:=(univ:Set (ℂ × ℂ))) isPreconnected_univ
      (hLc.comp hSc').continuousOn hLc.continuousOn (fun p _=>hShared p) (mem_univ q) (mem_univ p)
    change L (S p)-L (S q)=L p-L q at he
    linear_combination he
  obtain ⟨x,hx⟩:=hH.2.exists
  have hPos:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),r∈Ioi (0:ℝ):=self_mem_nhdsWithin
  obtain ⟨r,hr,hWitness⟩:=(hPos.and hx).exists
  obtain ⟨M,hMc,hMe,hMstep⟩:=hWitness
  let t:ℂ:=((Real.log r:ℝ):ℂ)
  have ht:exp t=(r:ℂ):=by rw [←ofReal_exp,Real.exp_log hr]
  let Lr:ℝ→ℂ:=fun θ=>L (x,t+(θ:ℂ)*I)
  have hLr:Continuous Lr:=hLc.comp (by fun_prop)
  have hMr(θ:ℝ):exp (Lr θ)=exp (M θ):=by
    change exp (L (x,t+(θ:ℂ)*I))=exp (M θ)
    rw [hE,hMe,exp_add,ht]
  have he:=log_unique (S:=(univ:Set ℝ)) isPreconnected_univ hLr.continuousOn hMc.continuousOn
    (fun θ _=>hMr θ) (mem_univ (0:ℝ)) (mem_univ (2*Real.pi))
  have hStep:L (S (x,t))-L (x,t)=T:=by
    simpa [Lr,S,T] using he.trans hMstep
  refine ⟨L,hLc,hE,fun a z=>?_⟩
  exact (hConst (a,z) (x,t)).trans hStep

/-- Descend the actual periodic logarithm of H(z)/z on ℂ∖{0}
and construct the genuine normalized degree-d homeomorphic lift. -/
theorem actual_general_power_homeomorph_lift {d:ℕ}(hd:0 < d)
    {H:ℂ→ℂ}(hH:NoWanderingDomains.SensePreserving H)(h0:H 0=0):
    ∃J:ℂ→ℂ,IsHomeomorph J∧J 0=0∧(∀w:ℂ,(J w)^d=H (w^d))∧
      (∀w ζ:ℂ,ζ^d=1→J (w*ζ)=J w*ζ):=by
  obtain ⟨L,hL,hE,hPer⟩:=actual_homeomorph_log_winding hH
  let T:ℂ:=2*(Real.pi:ℂ)*I
  let l:ℂ→ℂ:=fun z=>L (0,z)-z
  have hl:Continuous l:=(hL.comp (continuous_const.prodMk continuous_id)).sub continuous_id
  have hlE(z:ℂ):exp (l z)=H (exp z)/exp z:=by
    rw [show l z=L (0,z)-z from rfl,exp_sub,hE,zero_add,h0,sub_zero]
  have hlP:Function.Periodic l T:=by
    intro z
    have h:=hPer 0 z
    change L (0,z+T)-L (0,z)=T at h
    change L (0,z+T)-(z+T)=L (0,z)-z
    linear_combination h
  have hFiber(a b:ℂ)(he:exp a=exp b):l a=l b:=by
    obtain ⟨k,hk⟩:=exp_eq_exp_iff_exists_int.1 he
    have heq:a=b+k • T:=by dsimp [T];rw [zsmul_eq_mul];linear_combination hk
    rw [heq]
    exact (hlP.zsmul k) b
  let Z:=({0}:Set ℂ)ᶜ
  let e:ℂ→Z:=fun z=>⟨exp z,exp_ne_zero z⟩
  have hEc:Continuous e:=continuous_exp.subtype_mk _
  have hEo:IsOpenMap e:= (IsOpen.isOpenEmbedding_subtypeVal isClosed_singleton.isOpen_compl).isOpenMap_iff.mpr
    Complex.isOpenMap_exp
  have hEs:Surjective e:=fun z=>⟨log z,Subtype.ext (exp_log z.2)⟩
  have hEq:IsQuotientMap e:=hEo.isQuotientMap hEc hEs
  let q:Z→ℂ:=fun w=>l (log w)
  have hqe(z:ℂ):q (e z)=l z:=hFiber (log (exp z)) z (exp_log (exp_ne_zero _))
  have hqc:Continuous q:=hEq.continuous_iff.2 (by simpa only [Function.comp_def,hqe] using hl)
  have hqE(w:Z):exp (q w)=H w/w:=by simp only [q,hlE,exp_log w.2]
  let J:ℂ→ℂ:=fun w=>if hw:w=0 then 0 else w*exp (q ⟨w^d,pow_ne_zero _ hw⟩/(d:ℂ))
  have hJ0:J 0=0:=by simp [J]
  have hdC:(d:ℂ) ≠ 0:=by exact_mod_cast hd.ne'
  have hPow(w:ℂ):(J w)^d=H (w^d):=by
    by_cases hw:w=0
    · subst w;rw [hJ0,zero_pow hd.ne',h0]
    · rw [show J w=w*exp (q ⟨w^d,pow_ne_zero _ hw⟩/(d:ℂ)) from dif_neg hw,
        mul_pow,←exp_nat_mul,show (d:ℂ)*(q ⟨w^d,pow_ne_zero _ hw⟩/(d:ℂ))=q ⟨w^d,pow_ne_zero _ hw⟩ by field_simp,
        hqE]
      exact mul_div_cancel₀ _ (pow_ne_zero _ hw)
  have hJc:Continuous J:=by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz:z=0
    · subst z
      apply Metric.continuousAt_iff.2
      intro ε hε
      have hεP:0 < ε^d:=pow_pos hε d
      obtain ⟨δ,hδ,hB⟩:=Metric.continuousAt_iff.1 (hH.1.continuous.continuousAt (x:=(0:ℂ))) _ hεP
      refine ⟨δ^(1/(d:ℝ)),Real.rpow_pos_of_pos hδ _,?_⟩
      intro w hw
      have hwn:‖w‖ < δ^(1/(d:ℝ)):=by simpa only [dist_zero_right] using hw
      have hwd:‖w^d‖ < δ:=by
        rw [norm_pow]
        have hp:=pow_lt_pow_left₀ hwn (norm_nonneg _) hd.ne'
        rwa [←Real.rpow_mul_natCast hδ.le,div_mul_cancel₀ _ (by exact_mod_cast hd.ne'),Real.rpow_one] at hp
      have h:=hB (by simpa only [dist_zero_right] using hwd)
      rw [h0,dist_zero_right,←hPow,norm_pow] at h
      rw [hJ0,dist_zero_right]
      exact lt_of_not_ge fun hge=>not_lt_of_ge (pow_le_pow_left₀ hε.le hge d) h
    · let P:Z→Z:=fun w=>⟨(w:ℂ)^d,pow_ne_zero _ w.2⟩
      have hPc:Continuous P:=(continuous_subtype_val.pow d).subtype_mk _
      let g:Z→ℂ:=fun w=>(w:ℂ)*exp (q (P w)/(d:ℂ))
      have hgc:Continuous g:=continuous_subtype_val.mul (continuous_exp.comp ((hqc.comp hPc).div_const _))
      have hJOn:ContinuousOn J Z:=by
        rw [continuousOn_iff_continuous_domRestrict]
        convert hgc using 1
        ext w
        exact dif_neg w.2
      exact hJOn.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hz)
  have hEquiv(w ζ:ℂ)(hζ:ζ^d=1):J (w*ζ)=J w*ζ:=by
    by_cases hw:w=0
    · simp [hw,hJ0]
    have hζ0:ζ ≠ 0:=fun he=>by rw [he,zero_pow hd.ne'] at hζ;exact zero_ne_one hζ
    have hP:(w*ζ)^d=w^d:=by rw [mul_pow,hζ,mul_one]
    rw [show J (w*ζ)=(w*ζ)*exp (q ⟨(w*ζ)^d,pow_ne_zero _ (mul_ne_zero hw hζ0)⟩/(d:ℂ)) from dif_neg (mul_ne_zero hw hζ0),
      show J w=w*exp (q ⟨w^d,pow_ne_zero _ hw⟩/(d:ℂ)) from dif_neg hw,
      show (⟨(w*ζ)^d,pow_ne_zero _ (mul_ne_zero hw hζ0)⟩:Z)=⟨w^d,pow_ne_zero _ hw⟩ from Subtype.ext hP]
    ring
  have hJi:Injective J:=by
    intro w v he
    have hP:w^d=v^d:=hH.1.injective ((hPow w).symm.trans ((congrArg (fun z:ℂ=>z^d) he).trans (hPow v)))
    by_cases hw:w=0
    · subst w;rw [zero_pow hd.ne'] at hP;exact (pow_eq_zero_iff hd.ne').1 hP.symm |>.symm
    have hv:v ≠ 0:=fun ev=>by rw [ev,zero_pow hd.ne'] at hP;exact pow_ne_zero _ hw hP
    rw [show J w=w*exp (q ⟨w^d,pow_ne_zero _ hw⟩/(d:ℂ)) from dif_neg hw,
      show J v=v*exp (q ⟨v^d,pow_ne_zero _ hv⟩/(d:ℂ)) from dif_neg hv,
      show (⟨w^d,pow_ne_zero _ hw⟩:Z)=⟨v^d,pow_ne_zero _ hv⟩ from Subtype.ext hP] at he
    exact mul_right_cancel₀ (exp_ne_zero _) he
  have hJs:Surjective J:=by
    intro v
    by_cases hv:v=0
    · subst v;exact ⟨0,hJ0⟩
    obtain ⟨y,hy⟩:=hH.1.surjective (v^d)
    obtain ⟨w,hw⟩:=IsAlgClosed.exists_pow_nat_eq y hd
    have hRoot:(J w)^d=v^d:=by rw [hPow,hw,hy]
    have hJw:J w ≠ 0:=fun he=>by rw [he,zero_pow hd.ne'] at hRoot;exact pow_ne_zero _ hv hRoot.symm
    let ζ:=v/J w
    have hζ:ζ^d=1:=by dsimp [ζ];rw [div_pow,hRoot,div_self (pow_ne_zero _ hv)]
    refine ⟨w*ζ,?_⟩
    rw [hEquiv w ζ hζ]
    exact mul_div_cancel₀ _ hJw
  exact ⟨J,⟨hJc,(fun U hU=>hU.image_of_continuousOn_of_injOn (E:=ℂ) (F:=ℂ) hJc.continuousOn hJi.injOn rfl),hJi,hJs⟩,
    hJ0,hPow,hEquiv⟩

end GeneralMultibrot.ActualAKLSGeneralPowerLift
