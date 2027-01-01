/- Exact analytic quotient contour of a TRUE periodic dynamical
external ray at a repelling periodic contact. The local analytic
Böttcher height chart is holomorphic for complex time, and its
literal d^n-return law is derived from the actual global conjugacy.
No local connectivity or artificial periodic access is introduced. -/
module
public import GeneralMultibrot.ActualAKLSAccessQuotient
public import GeneralMultibrot.ActualAKLSPeriodicRaySeedPullback
public import GeneralMultibrot.ActualLogRayAnalytic
public import GeneralMultibrot.ActualAKLSLocalContactWindingBundle

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualLogRayDepth GeneralMultibrot.ActualLogRayAnalytic
open GeneralMultibrot.ActualAKLSPeriodicRaySeedPullback GeneralMultibrot.ActualAKLSAccessQuotient
open GeneralMultibrot.ActualAKLSAnalyticAnnularContour GeneralMultibrot.ActualAKLSPeriodicAnalyticDescent
open GeneralMultibrot.ActualAKLSHomotheticLogLift GeneralMultibrot.CanonicalWinding
open GeneralMultibrot.AnnularCollarCover
namespace GeneralMultibrot.ActualAKLSPhysicalAccessContour
set_option maxHeartbeats 5000000

def realRayTime (d:ℕ)(hd:2≤d)(a u:ℂ)(n:ℕ)(t:ℝ):ℂ:=
  actualRay d hd a u (Real.exp (t*Real.log ((d:ℝ)^n)))

lemma actual_realRayTime_injective {d n:ℕ}(hd:2≤d)(hn:0<n){a u:ℂ}
    (ha:a∈multibrotSet d)(hu:‖u‖=1):Injective (realRayTime d hd a u n):=by
  have hD:1<(d:ℝ)^n:=one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hn.ne'
  intro s t h
  have he:=congrArg (greenPotential d a) h
  change greenPotential d a (actualRay d hd a u (Real.exp (s*Real.log ((d:ℝ)^n))))=
    greenPotential d a (actualRay d hd a u (Real.exp (t*Real.log ((d:ℝ)^n)))) at he
  rw [show greenPotential d a (actualRay d hd a u (Real.exp (s*Real.log ((d:ℝ)^n))))=
    Real.exp (s*Real.log ((d:ℝ)^n)) from ray_green hd (globalChart d hd) ha hu (Real.exp_pos _),
    show greenPotential d a (actualRay d hd a u (Real.exp (t*Real.log ((d:ℝ)^n))))=
      Real.exp (t*Real.log ((d:ℝ)^n)) from ray_green hd (globalChart d hd) ha hu (Real.exp_pos _)] at he
  exact mul_right_cancel₀ (Real.log_pos hD).ne' (Real.exp_injective he)

lemma global_access_log_exp_injective {L:ℝ→ℂ}{v:ℂ}(hSL:∀t,L (t+1)=L t+v)
    {T:ℝ}(hI:InjOn (fun t:ℝ=>exp (L t)) (Iic T)):
    Injective (fun t:ℝ=>exp (L t)):=by
  intro s t h
  obtain ⟨N,hN⟩:=exists_nat_gt (max (s-T) (t-T))
  have hs:s-(N:ℝ)≤T:=by linarith [le_max_left (s-T) (t-T)]
  have ht:t-(N:ℝ)≤T:=by linarith [le_max_right (s-T) (t-T)]
  have hS:=real_deck_shift hSL (N:ℤ) (s-(N:ℝ))
  have hT:=real_deck_shift hSL (N:ℤ) (t-(N:ℝ))
  push_cast at hS hT
  rw [sub_add_cancel] at hS hT
  change exp (L s)=exp (L t) at h
  rw [hS,hT,exp_add,exp_add] at h
  have he:=hI hs ht (mul_right_cancel₀ (exp_ne_zero _) h)
  linarith

lemma accessRect_thickening {δ e:ℝ}(he:0<e)(heδ:2*e<δ):
    accessRect e⊆thickening δ ((fun t:ℝ=>(t:ℂ)) '' Icc 0 1):=by
  intro z hz
  let t:=max 0 (min 1 z.re)
  have hT:t∈Icc (0:ℝ) 1:=⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have hR:|z.re-t|<e:=by
    dsimp [t]
    rcases le_or_gt z.re 0 with h|h
    · rw [max_eq_left (le_trans (min_le_right _ _) h),sub_zero,abs_of_nonpos h]
      linarith [hz.1]
    · rcases le_or_gt z.re 1 with h'|h'
      · rw [min_eq_right h',max_eq_right h.le,sub_self,abs_zero];exact he
      · rw [min_eq_left h'.le,max_eq_right zero_le_one,abs_of_nonneg (sub_nonneg.2 h'.le)]
        linarith [hz.2.1]
  have hIm:|z.im|<e:=abs_lt.2 ⟨hz.2.2.1,hz.2.2.2⟩
  refine Metric.mem_thickening_iff.2 ⟨(t:ℂ),mem_image_of_mem _ hT,?_⟩
  have heq:z-(t:ℂ)=((z.re-t:ℝ):ℂ)+(z.im:ℂ)*I:=by apply Complex.ext <;> simp
  rw [dist_eq_norm,heq]
  calc
    _≤‖((z.re-t:ℝ):ℂ)‖+‖(z.im:ℂ)*I‖:=norm_add_le _ _
    _<e+e:=by rw [norm_real,Real.norm_eq_abs,norm_mul,norm_real,Real.norm_eq_abs,norm_I,mul_one]; exact add_lt_add hR hIm
    _<δ:=by linarith

theorem actual_physical_periodic_access_contour {d n:ℕ}(hd:2≤d)(hn:0<n)
    {a u x lam:ℂ}(ha:a∈multibrotSet d)(hu:‖u‖=1)(hPer:u^(d^n)=u)
    (hx:x∈filledJuliaSet d a)(hRay:Tendsto (actualRay d hd a u) (𝓝[>]0) (𝓝 x))
    {R:ℝ}(hR:0<R){ψ:ℂ→ℂ}(hψ:DifferentiableOn ℂ ψ (ball x R))
    (hψI:InjOn ψ (ball x R))(hψ0:ψ x=0)
    (hLin:∀z∈ball x R,ψ ((criticalIter d a)^[n] z)=lam*ψ z)
    {v:ℂ}(hv:0<v.re)(hvl:exp v=lam)
    {L:ℝ→ℂ}(hL:Continuous L)(hSL:∀t,L (t+1)=L t+v)
    {T₀:ℝ}(hLE:∀t≤T₀,exp (L t)=ψ (realRayTime d hd a u n t)):
    ∃h>0,∃P:ℂ→ℂ,DifferentiableOn ℂ P (annularBand h)∧InjOn P (annularBand h)∧
      (∀w∈annularBand h,P w≠0)∧
      (∃T c:ℂ,∃TReal:ℝ,T=(TReal:ℂ)∧∀t:ℝ,t∈Icc (0:ℝ) 1→
        P (annularExp ((t:ℂ)*I))=exp (angularDeck*(L (TReal+t)+c)/v))∧
      wind (fun t:ℝ=>P (annularExp ((t:ℂ)*I))) 0=1:=by
  let D:ℝ:=(d:ℝ)^n
  have hD:1<D:=one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hn.ne'
  have hLog:0<Real.log D:=Real.log_pos hD
  have hTR:Tendsto (realRayTime d hd a u n) atBot (𝓝 x):=by
    have hT:Tendsto (fun t:ℝ=>Real.exp (t*Real.log D)) atBot (𝓝 0):=
      Real.tendsto_exp_atBot.comp ((tendsto_mul_const_atBot_of_pos hLog).2 tendsto_id)
    have hT':Tendsto (fun t:ℝ=>Real.exp (t*Real.log D)) atBot (𝓝[>]0):=
      tendsto_nhdsWithin_iff.mpr ⟨hT,Filter.Eventually.of_forall fun t=>Real.exp_pos _⟩
    exact hRay.comp hT'
  obtain ⟨T₁,hT₁⟩:=eventually_atBot.1 (hTR.eventually (ball_mem_nhds x hR))
  let T:=min T₀ T₁-3
  have hTinj:InjOn (fun t:ℝ=>exp (L t)) (Iic (min T₀ T₁)):=by
    intro s hs t ht he
    change exp (L s)=exp (L t) at he
    rw [hLE _ (hs.trans (min_le_left _ _)),hLE _ (ht.trans (min_le_left _ _))] at he
    exact actual_realRayTime_injective hd hn ha hu (hψI (hT₁ _ (hs.trans (min_le_right _ _)))
      (hT₁ _ (ht.trans (min_le_right _ _))) he)
  have hLI:=global_access_log_exp_injective hSL hTinj
  have hu0:u≠0:=norm_ne_zero_iff.1 (hu.trans_ne one_ne_zero)
  let ζ:ℂ→ℂ:=fun z=>exp (((T:ℂ)+z)*(Real.log D:ℂ))+log u
  let B:ℂ→ℂ:=fun z=>logRay d hd a (ζ z)
  let S: Set ℂ:={z:ℂ|0<(ζ z).re}
  have hζ:Differentiable ℂ ζ:=by dsimp [ζ];fun_prop
  have hS:IsOpen S:=isOpen_lt continuous_const (continuous_re.comp hζ.continuous)
  have hUlog:(log u).re=0:=by rw [Complex.log_re,hu,Real.log_one]
  have hReal(t:ℝ):(t:ℂ)∈S:=by
    change 0<(ζ (t:ℂ)).re
    dsimp [ζ]
    simp only [←ofReal_add,←ofReal_mul,←ofReal_exp,add_re,ofReal_re,hUlog,add_zero]
    exact Real.exp_pos _
  have hBreal(t:ℝ):B (t:ℂ)=realRayTime d hd a u n (T+t):=by
    unfold B logRay ζ realRayTime actualRay rayPt
    rw [←ofReal_add,←ofReal_mul,←ofReal_exp,exp_add,exp_log hu0,←ofReal_exp]
  have hBd:DifferentiableOn ℂ B S:=logRay_differentiableOn hd hS
    (differentiableOn_const a) hζ.differentiableOn (fun z hz=>by
      rw [greenPotential_zero_of_mem hd ha];exact hz)
  let O:=S∩B⁻¹' ball x R
  have hO:IsOpen O:=hBd.continuousOn.isOpen_inter_preimage hS isOpen_ball
  let C:=((fun t:ℝ=>(t:ℂ)) '' Icc (0:ℝ) 1)
  have hC:IsCompact C:=isCompact_Icc.image continuous_ofReal
  have hCO:C⊆O:=by
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨hReal t,?_⟩
    rw [mem_preimage,hBreal]
    exact hT₁ _ (by dsimp [T];linarith [min_le_right T₀ T₁,ht.2])
  obtain ⟨δ,hδ,hTh⟩:=hC.exists_thickening_subset_open hO hCO
  let e:=min (δ/3) (1/4)
  have he:0<e:=lt_min (by positivity) (by norm_num)
  have he1:e<1/2:=(min_le_right _ _).trans_lt (by norm_num)
  have hEO:accessRect e⊆O:=(accessRect_thickening he (by dsimp [e];linarith [min_le_left (δ/3) (1/4)])).trans hTh
  let η:=ψ∘B
  have hη:DifferentiableOn ℂ η (accessRect e):=hψ.comp (hBd.mono (hEO.trans inter_subset_left))
    (fun z hz=>(hEO hz).2)
  have hExt(z:ℂ)(hz:z∈S):greenPotential d a 0<greenPotential d a (B z):=
    logRay_domain hd (by rw [greenPotential_zero_of_mem hd ha];exact hz)
  have hη0(z:ℂ)(hz:z∈accessRect e):η z≠0:=by
    intro heq
    have he:B z=x:=hψI (hEO hz).2 (mem_ball_self hR) (heq.trans hψ0.symm)
    have hh:=hExt z (hEO hz).1
    rw [he,greenPotential_zero_of_mem hd ha,greenPotential_zero_of_mem_filled hd hx] at hh
    linarith
  have hPhi(z:ℂ)(hz:z∈S):globalPhi d hd a (B z)=exp (ζ z):=logRay_coordinate hd
    (by rw [greenPotential_zero_of_mem hd ha];exact hz)
  have hDζ(z:ℂ):HasDerivAt ζ ((Real.log D:ℂ)*exp (((T:ℂ)+z)*(Real.log D:ℂ))) z:=by
    simpa only [ζ,mul_comm,one_mul,Function.comp_apply] using (((hasDerivAt_exp (((T:ℂ)+z)*(Real.log D:ℂ))).comp z
      (((hasDerivAt_id' z).const_add (T:ℂ)).mul_const (Real.log D:ℂ))).add_const (log u))
  have hDer(t:ℝ)(ht:t∈Icc (0:ℝ) 1):deriv η (t:ℂ)≠0:=by
    have hz:(t:ℂ)∈accessRect e:=⟨by simpa using (show -e<t by linarith [ht.1]),by simpa using (show t<1+e by linarith [ht.2]),
      by simpa using neg_lt_zero.2 he,by simpa using he⟩
    have hzU:=hEO hz
    have hBB:deriv B (t:ℂ)≠0:=by
      have hBF:exp∘ζ=ᶠ[𝓝 (t:ℂ)]globalPhi d hd a∘B:=Filter.eventually_of_mem (hS.mem_nhds hzU.1)
        (fun z hz=>(hPhi z hz).symm)
      have hLhs:=((hasDerivAt_exp (ζ (t:ℂ))).comp _ (hDζ _)).deriv
      have hPD: DifferentiableAt ℂ (globalPhi d hd a) (B (t:ℂ)):= (differentiableOn_globalPhi d hd a).differentiableAt
        ((isOpen_lt continuous_const (continuous_greenPotential d hd |>.comp (continuous_const.prodMk continuous_id))).mem_nhds
          (hExt _ hzU.1))
      have hRhs:=(hPD.hasDerivAt.comp (t:ℂ) ((hBd.differentiableAt (hS.mem_nhds hzU.1)).hasDerivAt)).deriv
      rw [←hBF.deriv_eq,hLhs] at hRhs
      intro heq
      rw [heq,mul_zero] at hRhs
      exact mul_ne_zero (exp_ne_zero _) (mul_ne_zero (by exact_mod_cast hLog.ne') (exp_ne_zero _)) hRhs
    have hp:=TauCeti.deriv_ne_zero_of_injOn hψ isOpen_ball hψI hzU.2
    have heq:=((hψ.differentiableAt (isOpen_ball.mem_nhds hzU.2)).hasDerivAt.comp (t:ℂ)
        (hBd.differentiableAt (hS.mem_nhds hzU.1)).hasDerivAt).deriv
    change deriv (ψ∘B) (t:ℂ)≠0
    rw [heq]
    exact mul_ne_zero hp hBB
  have hStep(z:ℂ)(hz:z∈accessRect e)(hz':z+1∈accessRect e):η (z+1)=exp v*η z:=by
    have hZ:exp (ζ (z+1))=(exp (ζ z))^(d^n):=by
      dsimp [ζ]
      have heq:exp (((T:ℂ)+(z+1))*(Real.log D:ℂ))=(D:ℂ)*exp (((T:ℂ)+z)*(Real.log D:ℂ)):=by
        rw [show ((T:ℂ)+(z+1))*(Real.log D:ℂ)=((T:ℂ)+z)*(Real.log D:ℂ)+(Real.log D:ℂ) by ring,
          exp_add,←ofReal_exp,Real.exp_log (zero_lt_one.trans hD),mul_comm]
      rw [heq,exp_add,exp_log hu0,exp_add,exp_log hu0,mul_pow,←exp_nat_mul,hPer]
      congr 2
      dsimp [D];push_cast;ring
    have hBB: (criticalIter d a)^[n] (B z)=B (z+1):=by
      have hBD:(a,B z)∈dynamicalDomain d:=hExt z (hEO hz).1
      have hBD':(a,B (z+1))∈dynamicalDomain d:=hExt (z+1) (hEO hz').1
      have hIter(w:ℂ)(hw:(a,w)∈dynamicalDomain d)(j:ℕ):
          (a,(criticalIter d a)^[j] w)∈dynamicalDomain d∧
          globalPhi d hd a ((criticalIter d a)^[j] w)=(globalPhi d hd a w)^(d^j):=by
        induction j with
        | zero=>simp;exact hw
        | succ j ih=>
          rw [Function.iterate_succ_apply']
          have hG:0<greenPotential d a ((criticalIter d a)^[j] w):=by
            have h:=ih.1
            change greenPotential d a 0<greenPotential d a ((criticalIter d a)^[j] w) at h
            rwa [greenPotential_zero_of_mem hd ha] at h
          refine ⟨?_,?_⟩
          · change greenPotential d a 0<greenPotential d a (criticalIter d a ((criticalIter d a)^[j] w))
            rw [greenPotential_zero_of_mem hd ha,greenPotential_step d hd]
            exact mul_pos (by exact_mod_cast (show 0<d by omega)) hG
          · rw [show globalPhi d hd a (criticalIter d a ((criticalIter d a)^[j] w))=
                (globalPhi d hd a ((criticalIter d a)^[j] w))^d from (globalChart d hd).conjugacy _ ih.1,
              ih.2,pow_succ,←pow_mul]
      obtain ⟨hDI,hPI⟩:=hIter _ hBD n
      have hEq:globalPhi d hd a ((criticalIter d a)^[n] (B z))=globalPhi d hd a (B (z+1)):=by
        rw [hPI,hPhi _ (hEO hz).1,hPhi _ (hEO hz').1,hZ]
      exact (globalChart d hd).chi_phi _ hDI |>.symm.trans
        ((congrArg (globalChi d hd a) hEq).trans ((globalChart d hd).chi_phi _ hBD'))
    change ψ (B (z+1))=exp v*ψ (B z)
    rw [←hBB,hLin _ (hEO hz).2,hvl]
  let L':ℝ→ℂ:=fun t=>L (T+t)
  have hL':Continuous L':=hL.comp (by fun_prop)
  have hSL'(t:ℝ):L' (t+1)=L' t+v:=by dsimp [L'];rw [←add_assoc,hSL]
  have hLI':Injective (fun t:ℝ=>exp (L' t)):=hLI.comp (add_right_injective T)
  have hAg(t:ℝ)(ht:t∈Ioo (-e) (1+e)):η (t:ℂ)=exp (L' t):=by
    change ψ (B (t:ℂ))=exp (L (T+t))
    rw [hBreal,hLE _ (by dsimp [T];linarith [min_le_left T₀ T₁,ht.2,he1])]
  obtain ⟨h,hp,_,P,hPd,hPi,hPn,⟨c,hC⟩,hW⟩:=actual_holomorphic_access_quotient he he1
    (fun h=>by rw [h,zero_re] at hv;exact (lt_irrefl _ hv))
    hη hη0 hDer hStep hL' hSL' hLI' hAg
  exact ⟨h,hp,P,hPd,hPi,hPn,⟨(T:ℂ),c,T,rfl,hC⟩,hW⟩

end GeneralMultibrot.ActualAKLSPhysicalAccessContour
