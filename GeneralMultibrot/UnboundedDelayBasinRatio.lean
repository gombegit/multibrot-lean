/- Degree-d variant of Section 8.1 attracting critical-lobe orbit
comparison. Only true normalized disk dynamics are used. A k^8 bound
is sufficient for the logarithmic radius-delay proof; no effort is
made to optimize it to k^4. -/
module
public import GeneralMultibrot.UnboundedKoebeGrowth
public import GeneralMultibrot.UnboundedChartDistortion
public import GeneralMultibrot.BasinBlaschkeReal
public import GeneralMultibrot.UnboundedDiskMetric
@[expose] public section
noncomputable section
open Set Filter Topology Function Metric Complex
open GeneralMultibrot.ActualBasinBlaschke GeneralMultibrot.BasinBlaschkeReal
open GeneralMultibrot.AttractingBasinImmediate GeneralMultibrot.ActualFirstReturnLifting
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.UnboundedChartDistortion
open GeneralMultibrot.UnboundedDiskMetric
open scoped ComplexConjugate
namespace GeneralMultibrot.UnboundedDelayBasinRatio
set_option maxHeartbeats 2200000

lemma one_sub_pow_le {x:ℝ} (hx:0≤x) (hx1:x≤1) (m:ℕ):
    1-x^m≤(m:ℝ)*(1-x):=by
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [pow_succ,Nat.cast_succ]
    have h:=mul_le_mul_of_nonneg_right (pow_le_one₀ hx hx1 (n:=m)) (sub_nonneg.2 hx1)
    nlinarith

lemma modulus_from_return_multiplier {d:ℕ} (hd:2≤d) {r lam:ℝ} (hr:0≤r) (hr1:r<1)
    (hlam:1/2≤lam) (hEq:lam*(1-r^(2*d))=(d:ℝ)*r^(d-1)*(1-r^2)):
    1/(2*(d:ℝ))≤r∧1-lam≤(d:ℝ)*(1-r):=by
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hr2:0≤r^2:=by positivity
  have hr2le:r^2≤1:=pow_le_one₀ hr hr1.le
  have hA:1-r^(2*d)≤(d:ℝ)*(1-r^2):=by rw [pow_mul];exact one_sub_pow_le hr2 hr2le d
  have hB:1-r^2≤1-r^(2*d):=by
    rw [pow_mul]
    have hh:=pow_le_pow_of_le_one hr2 hr2le (show (1:ℕ)≤d by omega)
    simp only [pow_one] at hh
    linarith
  have hp:0<1-r^2:=by nlinarith
  have hM:0<1-r^(2*d):=hp.trans_le hB
  have hlam0:0≤lam:=by linarith
  have hLow:r^(d-1)≤lam:=by
    have hh:=mul_le_mul_of_nonneg_left hA hlam0
    rw [hEq] at hh
    exact le_of_mul_le_mul_right (show r^(d-1)*((d:ℝ)*(1-r^2))≤lam*((d:ℝ)*(1-r^2)) by nlinarith) (by positivity)
  have hUp:lam≤(d:ℝ)*r^(d-1):=by
    have hh:=mul_le_mul_of_nonneg_left hB hlam0
    rw [hEq] at hh
    exact le_of_mul_le_mul_right (show lam*(1-r^2)≤(d:ℝ)*r^(d-1)*(1-r^2) by exact hh) hp
  have hrPow:r^(d-1)≤r:=by
    simpa using pow_le_pow_of_le_one hr hr1.le (show (1:ℕ)≤d-1 by omega)
  refine ⟨(div_le_iff₀ (by positivity)).2 (by nlinarith [hlam,hUp,mul_le_mul_of_nonneg_left hrPow hdR.le]),?_⟩
  calc
    _≤1-r^(d-1):=by linarith
    _≤((d-1:ℕ):ℝ)*(1-r):=one_sub_pow_le hr hr1.le _
    _≤(d:ℝ)*(1-r):=mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le d 1) (by linarith)

/-- Pseudohyperbolic norms cannot approach zero near the positive
return of the critical point in an attracting-normalized chart. -/
lemma pd_lower {u w:ℂ} (hu:‖u‖<1) {a:ℝ} (ha:0<a) (hA:a≤‖u‖)
    (hw:‖w‖≤‖u‖^2):a/(2+a)≤‖m u w‖:=by
  let r:=‖u‖
  let t:=‖w‖
  have hr:0<r:=ha.trans_le hA
  have ht:0≤t:=norm_nonneg _
  have htr:t≤r^2:=hw
  have htw:t<1:=by nlinarith
  have hrt:0<r-t:=by nlinarith
  have hD:0<1-r*t:=by nlinarith
  have hDen:1-r*t≤‖1-conj u*w‖:=by
    have hh:=norm_sub_norm_le (1:ℂ) (conj u*w)
    rw [norm_one,norm_mul,Complex.norm_conj] at hh
    exact hh
  have hEq:=Pick.φ_sq hu htw
  change 1-‖m u w‖^2=(1-t^2)*(1-r^2)/‖1-conj u*w‖^2 at hEq
  have hGT:0≤(1-t^2)*(1-r^2):=by nlinarith [mul_nonneg (show 0≤1-t^2 by nlinarith) (show 0≤1-r^2 by nlinarith)]
  have hDenPow:(1-r*t)^2≤‖1-conj u*w‖^2:=pow_le_pow_left₀ hD.le hDen _
  have hEst:((r-t)/(1-r*t))^2≤‖m u w‖^2:=by
    have hh:=div_le_div_of_nonneg_left hGT (sq_pos_of_pos hD) hDenPow
    rw [←hEq] at hh
    have he:((r-t)/(1-r*t))^2=1-(1-t^2)*(1-r^2)/(1-r*t)^2:=by rw [div_pow];field_simp [hD.ne'];ring
    rw [he];linarith
  have hNorm:(r-t)/(1-r*t)≤‖m u w‖:=le_of_sq_le_sq hEst (norm_nonneg _)
  have hrt1:r*(1-r)≤r-t:=by nlinarith
  have hD1:a*(1-r*t)≤(2+a)*(r-t):=by
    have hhelp:a*(1-r)≤r-t:=(mul_le_mul_of_nonneg_right hA (by linarith)).trans hrt1
    have hhelp':a*r*(r-t)≤a*(r-t):=by nlinarith [mul_nonneg (mul_nonneg ha.le hrt.le) (sub_nonneg.2 hu.le)]
    have hhelp'':a*(1-r^2)≤2*(r-t):=by nlinarith [mul_nonneg ha.le (sq_nonneg (1-r)),hhelp]
    nlinarith
  exact ((div_le_div_iff₀ (by positivity) hD).2 (by nlinarith [hD1])).trans hNorm

lemma pd_upper {u w:ℂ} (hu:‖u‖<1) (hw:‖w‖≤‖u‖^2):
    (1-‖u‖)^2/8≤1-‖m u w‖:=by
  have hr:0≤‖u‖:=norm_nonneg _
  have hwt:‖w‖<1:=hw.trans_lt (by nlinarith)
  have hEq:=Pick.φ_sq hu hwt
  have hO:‖m u w‖<1:=mem_ball_zero_iff.1 (m_maps hu (mem_ball_zero_iff.2 hwt))
  have hDen:‖1-conj u*w‖≤2:=by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,norm_mul,Complex.norm_conj]
    nlinarith [norm_nonneg w]
  have hDen0:0<‖1-conj u*w‖:=norm_pos_iff.2 (Pick.den_ne hu hwt)
  change 1-‖m u w‖^2=(1-‖w‖^2)*(1-‖u‖^2)/‖1-conj u*w‖^2 at hEq
  have hL:(1-‖u‖)^2/4≤1-‖m u w‖^2:=by
    rw [hEq,le_div_iff₀ (by positivity)]
    have hD:‖1-conj u*w‖^2≤4:=by nlinarith
    have hM:(1-‖u‖)^2≤(1-‖w‖^2)*(1-‖u‖^2):=by
      calc
        _=(1-‖u‖)*(1-‖u‖):=by ring
        _≤(1-‖w‖^2)*(1-‖u‖^2):=mul_le_mul (by nlinarith [norm_nonneg w]) (by nlinarith) (by linarith) (by nlinarith [norm_nonneg w])
    exact (show (1-‖u‖)^2/4*‖1-conj u*w‖^2≤(1-‖u‖)^2 by nlinarith [mul_le_mul_of_nonneg_left hD (sq_nonneg (1-‖u‖))]).trans hM
  nlinarith [sq_nonneg (1-‖m u w‖)]

/-- True orbit comparison from a normalized critical basin model:
g maps zero-centered attracting disk coordinates to the physical
critical Fatou component, u is its critical-point coordinate.
No specific quadratic Blaschke expression is used. -/
theorem basin_ratio_from_model {d p k:ℕ} (hd:2≤d) (hp:0<p) (hk:2≤k)
    {c:ℂ} {e lam:ℝ} (he:0<e) (he1:e≤1/2) (hlam:1-lam=e/(k:ℝ)^2)
    {g B:ℂ→ℂ} {u:ℂ} (hu:‖u‖<1)
    (hg:DifferentiableOn ℂ g (ball 0 1)) (hgi:InjOn g (ball 0 1)) (hg0:g u=0)
    (hB:DifferentiableOn ℂ B (ball 0 1)) (hBm:MapsTo B (ball 0 1) (ball 0 1)) (hB0:B 0=0)
    (hBu:‖B u‖=‖u‖^d)
    (hMult:lam*(1-‖u‖^(2*d))=(d:ℝ)*‖u‖^(d-1)*(1-‖u‖^2))
    (hConj:∀ w∈ball (0:ℂ) 1,orbitPoint d c (g w) p=g (B w))
    (hOut:∀ i:ℕ,¬ (p ∣ i) → orbitPoint d c 0 i∉g '' ball 0 1):
    ∀ i>0,‖orbitPoint d c 0 p‖≤
      (256*(d:ℝ)^4/e^4*(4*(d:ℝ)+1))*(k:ℝ)^8*‖orbitPoint d c 0 i‖:=by
  have hkR:(2:ℝ)≤k:=by exact_mod_cast hk
  have hlam0:1/2≤lam:=by
    have he' :e/(k:ℝ)^2≤1/2:=by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  obtain ⟨hLower,hUpper⟩:=modulus_from_return_multiplier hd (norm_nonneg u) hu hlam0 hMult
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  let a:=1/(2*(d:ℝ))
  let b:=a/(2+a)
  have ha:0<a:=by dsimp [a];positivity
  have hb:0<b:=by dsimp [b];positivity
  have hb1:b<1:=by dsimp [b];exact (div_lt_one (by positivity)).2 (by linarith)
  have hgap:e/(d:ℝ)/(k:ℝ)^2≤1-‖u‖:=by
    rw [div_right_comm,div_le_iff₀ hdR,hlam.symm];nlinarith
  have hU:u∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 hu
  have hBU:‖B u‖≤‖u‖^2:=by rw [hBu];exact pow_le_pow_of_le_one (norm_nonneg _) hu.le hd
  have hShrink:∀ z∈ball (0:ℂ) 1,‖B z‖≤‖z‖:=fun z hz=>
    Complex.norm_le_norm_of_mapsTo_ball hB (hBm.mono_right ball_subset_closedBall) hB0 (mem_ball_zero_iff.1 hz)
  have horb:∀ j:ℕ,B^[j+1] u∈ball (0:ℂ) 1∧‖B^[j+1] u‖≤‖u‖^2∧
      orbitPoint d c 0 (p*(j+1))=g (B^[j+1] u):=by
    intro j
    induction j with
    | zero=>
      simp only [Nat.zero_add,Nat.mul_one,Function.iterate_one]
      exact ⟨hBm hU,hBU,by simpa only [hg0] using hConj u hU⟩
    | succ j ih=>
      obtain ⟨hm,hn,he⟩:=ih
      rw [iterate_succ_apply' B (j+1)]
      refine ⟨hBm hm,(hShrink _ hm).trans hn,?_⟩
      rw [show p*(j+1+1)=p+p*(j+1) by ring]
      change (criticalIter d c)^[p+p*(j+1)] 0=g (B (B^[j+1] u))
      rw [iterate_add_apply]
      change (criticalIter d c)^[p] (orbitPoint d c 0 (p*(j+1)))=_
      rw [he];exact hConj _ hm
  let K:ℂ→ℂ:=fun z=>g (m (-u) z)
  have huN:‖-u‖<1:=by simpa
  have hK:DifferentiableOn ℂ K (ball 0 1):=hg.comp (m_holo huN) (m_maps huN)
  have hKi:InjOn K (ball 0 1):=hgi.comp (m_inj huN) (m_maps huN)
  have hK0:K 0=0:=by dsimp [K];rw [m_zero,neg_neg,hg0]
  let R:=‖deriv K 0‖
  have hR:0<R:=norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hK hKi (mem_ball_self one_pos))
  have hKg:∀ w∈ball (0:ℂ) 1,K (m u w)=g w:=fun w hw=>by dsimp [K];rw [m_inv hu hw]
  have hBdisk:=hBm hU
  have hUp:‖orbitPoint d c 0 p‖≤R*(64*(d:ℝ)^4/e^4*(k:ℝ)^8):=by
    have hG:=GeneralMultibrot.UnboundedKoebeGrowth.growth hK hKi (mem_ball_zero_iff.1 (m_maps hu hBdisk))
    rw [hKg _ hBdisk,hK0,sub_zero,←hConj u hU,hg0] at hG
    have hPos:0<1-‖m u (B u)‖:=sub_pos.2 (mem_ball_zero_iff.1 (m_maps hu hBdisk))
    have hDef:=pd_upper hu hBU
    have he1:(e/(d:ℝ)/(k:ℝ)^2)^2/8≤1-‖m u (B u)‖:=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hgap 2) (by norm_num)).trans hDef
    refine hG.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have hd2:( (e/(d:ℝ)/(k:ℝ)^2)^2/8 )^2≤(1-‖m u (B u)‖)^2:=pow_le_pow_left₀ (by positivity) he1 2
    calc
      R*‖m u (B u)‖≤R*1:=mul_le_mul_of_nonneg_left (by linarith) hR.le
      _=R*(64*(d:ℝ)^4/e^4*(k:ℝ)^8)*(((e/(d:ℝ)/(k:ℝ)^2)^2/8)^2):=by field_simp;ring
      _≤_:=mul_le_mul_of_nonneg_left hd2 (by positivity)
  have hLow:∀ i>0,b*R/4≤‖orbitPoint d c 0 i‖:=by
    intro i hi
    have hsub:ball (0:ℂ) b⊆ball 0 1:=ball_subset_ball hb1.le
    have hQuarter:=KoebeQuarter.quarter' hb (hK.mono hsub) (hKi.mono hsub)
    by_contra! h
    obtain ⟨w,hw,hew⟩:=hQuarter (show orbitPoint d c 0 i∈ball (K 0) (b*‖deriv K 0‖/4) by rw [hK0,mem_ball_zero_iff];exact h)
    by_cases hdiv:p ∣ i
    · obtain ⟨j,rfl⟩:=hdiv
      obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show j≠0 from fun he=>by rw [he,mul_zero] at hi;omega)
      obtain ⟨hm,hn,he⟩:=horb j
      have hθ:=pd_lower hu ha hLower hn
      rw [Nat.succ_eq_add_one,he,←hKg _ hm] at hew
      have he':w=m u (B^[j+1] u):=hKi (hsub hw) (m_maps hu hm) hew
      rw [←he'] at hθ
      exact not_lt_of_ge hθ (mem_ball_zero_iff.1 hw)
    · exact hOut i hdiv ⟨m (-u) w,m_maps huN (hsub hw),hew⟩
  intro i hi
  have hbE:b=1/(4*(d:ℝ)+1):=by dsimp [a,b];field_simp;ring
  have hLR:=hLow i hi
  rw [hbE] at hLR
  have hRle:R≤4*(4*(d:ℝ)+1)*‖orbitPoint d c 0 i‖:=by
    rw [one_div_mul_eq_div,div_div,div_le_iff₀ (by positivity)] at hLR
    nlinarith
  refine hUp.trans ?_
  have hC:0≤64*(d:ℝ)^4/e^4*(k:ℝ)^8:=by positivity
  calc
    _≤(4*(4*(d:ℝ)+1)*‖orbitPoint d c 0 i‖)*(64*(d:ℝ)^4/e^4*(k:ℝ)^8):=mul_le_mul_of_nonneg_right hRle hC
    _=_:=by ring

/-- Every premise of the disk ratio theorem is supplied by the actual
period-p attracting basin, with its genuine critical phase. -/
theorem actual_attracting_basin_ratio {d p k:ℕ} (hd:2≤d) (hk:2≤k)
    {c z:ℂ} (hz:ExactPeriodicPoint d c z p)
    {e:ℝ} (he:0<e) (he1:e≤1/2)
    (hm:1-‖cycleMultiplier d c z p‖=e/(k:ℝ)^2):
    ∀ i>0,‖orbitPoint d c 0 p‖≤
      (256*(d:ℝ)^4/e^4*(4*(d:ℝ)+1))*(k:ℝ)^8*‖orbitPoint d c 0 i‖:=by
  let μ:=cycleMultiplier d c z p
  have hμ:‖μ‖<1:=by
    dsimp [μ]
    have hgap:0<e/(k:ℝ)^2:=by positivity
    linarith
  obtain ⟨a,ha,haP,haM,hc,hPer,hMin⟩:=actual_attracting_criticalValue_period hd hz hμ
  have h0P:0<p:=hz.1
  let f:=criticalIter d c
  let U:=fatouComponent d c c
  let C:=fatouComponent d c 0
  let A:=f^[p-1]
  obtain ⟨h0,hA,I,hI,hIC,hIL,hIR⟩:=criticalValue_firstReturn_prefix hd hc h0P hPer hMin
  obtain ⟨D⟩:=fatou_basin_disc hd c a (connectedComponentIn_subset _ _ ha)
  have hUeq:fatouComponent d c c=fatouComponent d c a:=connectedComponentIn_eq ha
  let G:BasinDisc U a:=by
    change BasinDisc (fatouComponent d c c) a
    rw [hUeq]
    exact D
  obtain ⟨u,v,χ,hu,hv,hχ,hvC,huCrit,hvPow,hEq⟩:=actual_return_blaschke hd hc h0P hPer hMin ha haP.periodic.2 G
  let B:ℂ→ℂ:=fun w=>G.φ (f^[p] (G.ψ w))
  let g:ℂ→ℂ:=fun w=>A (G.ψ w)
  have hFm:MapsTo f^[p] U U:=by
    intro w hw
    change (criticalIter d c)^[p] w∈fatouComponent d c c
    rw [←hPer]
    exact mem_image_of_mem _ hw
  have hB:DifferentiableOn ℂ B (ball 0 1):=
    G.normφ.differentiableOn.comp ((iterate_holo d c p).differentiableOn.comp G.ψholo (mapsTo_univ _ _))
      (hFm.comp G.ψbij.mapsTo)
  have hBm:MapsTo B (ball 0 1) (ball 0 1):=G.normφ.mapsTo.comp (hFm.comp G.ψbij.mapsTo)
  have hB0:B 0=0:=by dsimp [B];rw [G.ψ0,show f^[p] a=a from haP.periodic.2,G.normφ.map_base]
  have hRel:∀ w∈ball (0:ℂ) 1,m v (B w)=χ*(m u w)^d:=by
    intro w hw
    have ha':‖-v‖<1:=by simpa
    have hD':χ*(m u w)^d∈ball (0:ℂ) 1:=by
      rw [mem_ball_zero_iff,norm_mul,hχ,one_mul,norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 (m_maps hu hw)) (by omega)
    have hh:=m_inv ha' hD'
    simp only [neg_neg] at hh
    rw [show B w=m (-v) (χ*(m u w)^d) from hEq w hw]
    exact hh
  have hNorm:‖B u‖=‖u‖^d:=by
    have he:=hRel u (mem_ball_zero_iff.2 hu)
    rw [m_self,zero_pow (by omega:d≠0),mul_zero] at he
    have hvE:B u=v:=m_inj hv (hBm (mem_ball_zero_iff.2 hu)) (mem_ball_zero_iff.2 hv) (he.trans (m_self v).symm)
    rw [hvE]
    simpa [norm_mul,norm_pow,hχ] using congrArg norm hvPow
  have hBM:=blaschke_multiplier_norm hd hu hv hχ hvPow hB hB0 hRel
  have hD:deriv B 0=μ:=by
    rw [show B=G.φ ∘ f^[p] ∘ G.ψ from rfl,chart_multiplier (fatouComponent_isOpen _ _ _) G (iterate_holo d c p).differentiableOn haP.periodic.2,
      deriv_iterate_eq_cycleMultiplier,haM]
  rw [hD,mul_comm] at hBM
  have hg:DifferentiableOn ℂ g (ball 0 1):=(iterate_holo d c (p-1)).differentiableOn.comp G.ψholo (mapsTo_univ _ _)
  have hgi:InjOn g (ball 0 1):=hA.injOn.comp G.ψbij.injOn G.ψbij.mapsTo
  have hg0:g u=0:=huCrit
  have hConj:∀ w∈ball (0:ℂ) 1,orbitPoint d c (g w) p=g (B w):=by
    intro w hw
    change f^[p] (f^[p-1] (G.ψ w))=f^[p-1] (G.ψ (B w))
    rw [show G.ψ (B w)=f^[p] (G.ψ w) from G.inv.2 (hFm (G.ψbij.mapsTo hw)),←iterate_add_apply,←iterate_add_apply,add_comm]
  have hOut:∀ i:ℕ,¬ (p ∣ i) → orbitPoint d c 0 i∉g '' ball 0 1:=by
    intro i hi
    rintro ⟨w,hw,hew⟩
    have hCi:orbitPoint d c 0 i∈C:=hew ▸ hA.mapsTo (G.ψbij.mapsTo hw)
    have hf0:f 0=c:=by simp [f,criticalIter,zero_pow (by omega:d≠0)]
    have hCU:f '' C=U:=by
      change (criticalIter d c) '' fatouComponent d c 0=fatouComponent d c c
      rw [image_fatouComponent hd h0]
      exact congrArg (fatouComponent d c) hf0
    have hFic:f^[i] c=f (orbitPoint d c 0 i):=by
      calc
        _=f^[i] (f 0):=congrArg (f^[i]) hf0.symm
        _=f (f^[i] 0):=by rw [←iterate_succ_apply,iterate_succ_apply']
        _=_:=rfl
    have hUic:f^[i] c∈U:=by rw [hFic,←hCU];exact mem_image_of_mem _ hCi
    have hFam:f^[i] '' U=fatouComponent d c (f^[i] c):=iterate_image_fatouComponent hd hc i
    have hFamEq:fatouComponent d c (f^[i] c)=U:=(connectedComponentIn_eq hUic).symm
    rw [hFamEq] at hFam
    have hPer' : f^[p] '' U=U:=hPer
    have hImg:∀j:ℕ,f^[p*j] '' U=U:=by
      intro j;induction j with
      | zero=>simp
      | succ j ih=>rw [Nat.mul_succ,Function.iterate_add,image_comp,hPer',ih]
    have hResid:f^[(i % p)] '' U=U:=by
      have h:=hFam
      rw [←Nat.mod_add_div i p,Function.iterate_add,image_comp,hImg] at h
      exact h
    have hmPos : 0 < (i % p) :=Nat.pos_of_ne_zero (fun he=>hi (Nat.dvd_of_mod_eq_zero he))
    exact hMin _ hmPos (Nat.mod_lt _ h0P) hResid
  exact basin_ratio_from_model hd h0P hk he he1 hm hu hg hgi hg0 hB hBm hB0 hNorm hBM hConj hOut

end GeneralMultibrot.UnboundedDelayBasinRatio
