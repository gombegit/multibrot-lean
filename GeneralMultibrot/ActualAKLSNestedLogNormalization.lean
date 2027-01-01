/- Exact finite normalization of nested analytic ray contours on
the universal logarithmic cover. Pointwise circle matching is
insufficient: independent integer radial twists must be calibrated.
This theorem retains all literal real ray-time lifts. -/
module
public import GeneralMultibrot.ActualAKLSRoundLogLevels
public import GeneralMultibrot.ActualAKLSNestedContourNormalization

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.ActualAKLSHomotheticLogLift
open GeneralMultibrot.ActualAKLSNestedContourNormalization GeneralMultibrot.ActualAKLSRoundLogLevels
open GeneralMultibrot.ActualAKLSLogCollarCalibration GeneralMultibrot.CanonicalWinding
namespace GeneralMultibrot.ActualAKLSNestedLogNormalization
set_option maxHeartbeats 5000000

theorem actual_QC_has_global_exp_lift {H:ℂ → ℂ}{b:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H b) (hH0:H 0=0):
    ∃E:ℂ≃ₜℂ,(∀z,exp (E z)=H (exp z))∧∀z,E (z+angularDeck)=E z+angularDeck:=by
  have hH1:H 1≠0:=fun h=>one_ne_zero (hH.1.1.injective (h.trans hH0.symm))
  obtain ⟨F,hF,hFE,hFDeck,_⟩:=actual_homothetic_log_topology hH hH0
    (u:=0) (v:=0) (fun z=>by simp)
    (L:=fun _:ℝ=>0) (M:=fun _:ℝ=>log (H 1))
    continuous_const continuous_const (fun _=>by simp) (fun _=>by simp)
    (T:=0) (fun t _=>by rw [exp_zero,exp_log hH1])
  exact ⟨hF.homeomorph F,hFE,hFDeck⟩

theorem actual_any_exp_log_lift_homeomorph {H L:ℂ → ℂ}{b:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H b) (hH0:H 0=0)
    (hLc:Continuous L) (hLE:∀z,exp (L z)=H (exp z)):
    IsHomeomorph L∧∀z,L (z+angularDeck)=L z+angularDeck:=by
  obtain ⟨E,hEE,hED⟩:=actual_QC_has_global_exp_lift hH hH0
  let c:=L 0-E 0
  have hEq(z:ℂ):L z=E z+c:=by
    have he:=log_unique (S:=(univ:Set ℂ)) isPreconnected_univ hLc.continuousOn E.continuous.continuousOn
      (fun z _=>by rw [hLE,hEE]) (x:=0) (y:=z) (mem_univ _) (mem_univ _)
    dsimp [c];linear_combination he
  have hF:L=⇑(E.trans (Homeomorph.addRight c)):=funext hEq
  refine ⟨?_,?_⟩
  · rw [hF];exact (E.trans (Homeomorph.addRight c)).isHomeomorph
  · intro z;rw [hEq,hEq z,hED];ring

theorem actual_nested_log_contour_normalization (m:ℕ)
    (F:ℕ → ℂ → ℂ) (β:ℕ → NoWanderingDomains.BeltramiCoeff)
    (hF:∀j≤m,NoWanderingDomains.IsQCAnalytic (F j) (β j))
    (r:ℕ → ℝ) (hr:∀j≤m,0<r j) (hDec:∀i j,i<j → j≤m → r j<r i)
    (hNest:∀i j,i<j → j≤m → F j '' closedBall (0:ℂ) 1⊆F i '' ball 0 1)
    (hZero:(0:ℂ)∈F m '' ball 0 1)
    (L:ℕ → ℝ → ℂ) (hL:∀j≤m,Continuous (L j))
    (hLE:∀j≤m,∀t:ℝ,exp (L j t)=F j (exp (angularDeck*(t:ℂ)))):
    ∃G:ℂ → ℂ,∃bG:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic G bG∧G 0=0∧
      (∀j≤m,G '' (F j '' ball (0:ℂ) 1)=ball 0 (r j))∧
      (∀j≤m,exactCollar G (F j) (r j))∧
      ∃M:ℂ≃ₜℂ,(∀z,exp (M z)=G (exp z))∧
        (∀z,M (z+angularDeck)=M z+angularDeck)∧
        ∀j≤m,∀t:ℝ,M (L j t)=log (r j:ℂ)+angularDeck*(t:ℂ):=by
  obtain ⟨H,bH,hH,hH0,hImg,hCol⟩:=actual_nested_contour_normalization (m+1) (by omega)
    F β (fun j hj=>hF j (by omega)) r (fun j hj=>hr j (by omega))
    (fun i j hij hj=>hDec i j hij (by omega)) (fun i j hij hj=>hNest i j hij (by omega))
    (by simpa using hZero)
  obtain ⟨E,hEE,hED⟩:=actual_QC_has_global_exp_lift hH hH0
  have hUnit(t:ℝ):‖exp (angularDeck*(t:ℂ))‖=1:=by rw [norm_exp];unfold angularDeck;simp [mul_re,mul_im]
  have hRLog(j:ℕ) (hj:j≤m) (t:ℝ):exp (log (r j:ℂ)+angularDeck*(t:ℂ))=
      (r j:ℂ)*exp (angularDeck*(t:ℂ)):=by rw [exp_add,exp_log (ofReal_ne_zero.2 (hr j hj).ne')]
  have hEeq(j:ℕ) (hj:j≤m) (t:ℝ):exp (E (L j t))=exp (log (r j:ℂ)+angularDeck*(t:ℂ)):=by
    obtain ⟨V,hV,hSV,hHV⟩:=hCol j (by omega)
    rw [hEE,hLE _ hj,hRLog _ hj,hHV _ (hSV (mem_sphere_zero_iff_norm.2 (hUnit t)))]
  have hOff(j:ℕ):∃k:ℤ, j≤m →∀t:ℝ,E (L j t)=log (r j:ℂ)+angularDeck*(t:ℂ)+(k:ℂ)*angularDeck:=by
    by_cases hj:j≤m
    · obtain ⟨k,hk⟩:=exp_eq_exp_iff_exists_int.1 (hEeq j hj 0)
      have he:E (L j 0)=log (r j:ℂ)+(k:ℂ)*angularDeck:=by
        simpa [angularDeck,mul_assoc] using hk
      refine ⟨k,fun _ t=>?_⟩
      have hh:=log_unique (S:=(univ:Set ℝ)) isPreconnected_univ
        (E.continuous.comp (hL j hj)).continuousOn (show Continuous (fun t:ℝ=>log (r j:ℂ)+angularDeck*(t:ℂ)) by fun_prop).continuousOn
        (fun t _=>hEeq j hj t) (x:=0) (y:=t) (mem_univ _) (mem_univ _)
      change E (L j t)-E (L j 0)=_ at hh
      rw [he] at hh
      simp at hh
      linear_combination hh
    · exact ⟨0,fun h=>False.elim (hj h)⟩
  choose k hk using hOff
  obtain ⟨T,bT,hT,hT0,hTn,N,hNc,hNE,_,hNC,_⟩:=actual_round_log_level_calibration m r (fun j=>-k j) hr hDec
  let G:=T∘H
  let M:=N∘E
  obtain ⟨bG,hG⟩:=qc_comp hT hH
  have hG0:G 0=0:=by dsimp [G];rw [hH0,hT0]
  have hMc:Continuous M:=hNc.comp E.continuous
  have hME(z:ℂ):exp (M z)=G (exp z):=by dsimp [M,G];rw [hNE,hEE]
  obtain ⟨hM,hMD⟩:=actual_any_exp_log_lift_homeomorph hG hG0 hMc hME
  have hBall(j:ℕ) (hj:j≤m):G '' (F j '' ball (0:ℂ) 1)=ball 0 (r j):=by
    rw [show G=T∘H from rfl,image_comp,hImg j (by omega)]
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [mem_ball_zero_iff,hTn]
      exact mem_ball_zero_iff.1 hz
    · intro hw
      obtain ⟨z,hz⟩:=hT.1.1.surjective w
      refine ⟨z,mem_ball_zero_iff.2 ?_,hz⟩
      rw [←hTn z,hz]
      exact mem_ball_zero_iff.1 hw
  have hId(j:ℕ) (hj:j≤m):∃U:Set ℂ,IsOpen U∧sphere (0:ℂ) (r j)⊆U∧EqOn T id U:=by
    obtain ⟨l,R,hl,hR,hNR⟩:=hNC j hj
    let U:={z:ℂ|l<‖z‖∧‖z‖<R}
    refine ⟨U,(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const),?_,?_⟩
    · intro z hz
      change l<‖z‖∧‖z‖<R
      rw [mem_sphere_zero_iff_norm.1 hz];exact ⟨hl,hR⟩
    · intro z hz
      by_cases hz0:z=0
      · rw [hz0,hT0];rfl
      have he:exp (log z)=z:=exp_log hz0
      have h:=hNR (log z) (by rw [he];exact hz.1) (by rw [he];exact hz.2)
      rw [show id z=z from rfl,←he,←hNE,h,exp_add,exp_int_deck,mul_one]
  have hGcol(j:ℕ) (hj:j≤m):exactCollar G (F j) (r j):=by
    obtain ⟨U,hU,hSU,hTU⟩:=hId j hj
    obtain ⟨V,hV,hSV,hHV⟩:=hCol j (by omega)
    let W:=V∩(fun z=>H (F j z))⁻¹' U
    refine ⟨W,hV.inter (hU.preimage (hH.1.1.continuous.comp (hF j hj).1.1.continuous)),?_,?_⟩
    · intro z hz
      refine ⟨hSV hz,hSU ?_⟩
      change H (F j z)∈sphere (0:ℂ) (r j)
      rw [hHV _ (hSV hz),mem_sphere_zero_iff_norm,norm_mul,norm_real,
        Real.norm_of_nonneg (hr j hj).le,mem_sphere_zero_iff_norm.1 hz,mul_one]
    · intro z hz
      change T (H (F j z))=_
      rw [hTU hz.2]
      change H (F j z)=_
      exact hHV z hz.1
  refine ⟨G,bG,hG,hG0,hBall,hGcol,hM.homeomorph M,hME,hMD,?_⟩
  intro j hj t
  change N (E (L j t))=_
  obtain ⟨l,R,hl,hR,hNR⟩:=hNC j hj
  have hn:‖exp (E (L j t))‖=r j:=by rw [hEeq _ hj,hRLog _ hj,norm_mul,norm_real,Real.norm_of_nonneg (hr j hj).le,hUnit,mul_one]
  rw [hNR _ (hn.symm ▸ hl) (hn.symm ▸ hR),hk j hj t]
  push_cast;ring

end GeneralMultibrot.ActualAKLSNestedLogNormalization
