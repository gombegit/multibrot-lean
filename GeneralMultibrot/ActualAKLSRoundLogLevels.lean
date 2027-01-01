/- Calibrate a finite list of prescribed integer logarithmic values
on strict nested round circles, by successively adding an inner twist.
Physical circle collars remain literally fixed and all radial norms
remain unchanged. -/
module
public import GeneralMultibrot.ActualAKLSLogCollarCalibration

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.ActualAKLSHomotheticLogLift
open GeneralMultibrot.ActualAKLSLogCollarCalibration
namespace GeneralMultibrot.ActualAKLSRoundLogLevels
set_option maxHeartbeats 4500000

theorem actual_round_log_level_calibration (m:ℕ)(r:ℕ → ℝ)(k:ℕ → ℤ)
    (hR:∀j≤m,0<r j)(hDec:∀i j,i<j → j≤m → r j<r i):
    ∃T:ℂ → ℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic T β∧T 0=0∧(∀z,‖T z‖=‖z‖)∧
      ∃M:ℂ → ℂ,Continuous M∧(∀z,exp (M z)=T (exp z))∧(∀z,(M z).re=z.re)∧
      (∀j≤m,∃l R:ℝ,l<r j∧r j<R∧∀z:ℂ,l<‖exp z‖→‖exp z‖<R → M z=z+(k j:ℂ)*angularDeck)∧
      ∀z:ℂ,‖exp z‖≤r m → M z=z+(k m:ℂ)*angularDeck:=by
  induction m with
  | zero=>
    obtain ⟨β,hβ⟩:=qc_affine (a:=1) one_ne_zero 0
    let M:ℂ → ℂ:=fun z=>z+(k 0:ℂ)*angularDeck
    have hMd:∀z,exp (M z)=exp z:=by intro z;dsimp [M];rw [exp_add,exp_int_deck,mul_one]
    have hMr:∀z,(M z).re=z.re:=by
      intro z
      have he:angularDeck.re=0:=by unfold angularDeck;norm_num [mul_re,mul_im]
      dsimp [M];rw [mul_re,←ofReal_intCast];simp [he]
    refine ⟨id,β,by simpa only [one_mul,add_zero,Function.id_def] using hβ,rfl,fun _=>rfl,M,
      by fun_prop,hMd,hMr,?_,fun _ _=>rfl⟩
    intro j hj
    have he:j=0:=by omega
    subst j
    exact ⟨r 0-1,r 0+1,by linarith,by linarith,fun _ _ _=>rfl⟩
  | succ m ih=>
    obtain ⟨T,β,hT,hT0,hTn,M,hMc,hME,hMr,hCols,hMin⟩:=ih (fun j hj=>hR j (by omega))
      (fun i j hij hj=>hDec i j hij (by omega))
    let a:ℝ:=(2*r (m+1)+r m)/3
    let b:ℝ:=(r (m+1)+2*r m)/3
    have hm:hR (m+1) (le_refl _)=hR (m+1) (le_refl _):=rfl
    have hlt:r (m+1)<r m:=hDec _ _ (by omega) (le_refl _)
    have ha:r (m+1)<a:=by dsimp [a];linarith
    have hab:a<b:=by dsimp [a,b];linarith
    have hb:b<r m:=by dsimp [b];linarith
    have hapos:0<a:=(hR _ (le_refl _)).trans ha
    let j:ℤ:=k m-k (m+1)
    obtain ⟨A,bA,hA,hA0,E,hEc,hEE,hEr,hEL,hEU⟩:=actual_standard_log_twist hapos hab j
    let E':ℂ → ℂ:=fun z=>E z-(j:ℂ)*angularDeck
    have hE'c:Continuous E':=hEc.sub continuous_const
    have hE'E(z:ℂ):exp (E' z)=A (exp z):=by dsimp [E'];rw [exp_sub,exp_int_deck,div_one,hEE]
    have hE'r(z:ℂ):(E' z).re=z.re:=by
      dsimp [E'];rw [hEr,←ofReal_intCast,mul_re]
      have hd:angularDeck.re=0:=by unfold angularDeck;norm_num [mul_re,mul_im]
      simp [hd]
    have hE'norm(z:ℂ):‖exp (E' z)‖=‖exp z‖:=by rw [norm_exp,norm_exp,hE'r]
    have hAnorm(z:ℂ):‖A z‖=‖z‖:=by
      by_cases hz:z=0
      · rw [hz,hA0]
      · have he:exp (log z)=z:=exp_log hz
        rw [←he,←hE'E,hE'norm]
    let T':ℂ → ℂ:=T∘A
    let M':ℂ → ℂ:=M∘E'
    obtain ⟨β',hβ'⟩:=qc_comp hT hA
    have hT'0:T' 0=0:=by dsimp [T'];rw [hA0,hT0]
    have hT'n(z:ℂ):‖T' z‖=‖z‖:=by dsimp [T'];rw [hTn,hAnorm]
    have hM'c:Continuous M':=hMc.comp hE'c
    have hM'E(z:ℂ):exp (M' z)=T' (exp z):=by dsimp [M',T'];rw [hME,hE'E]
    have hM'r(z:ℂ):(M' z).re=z.re:=by dsimp [M'];rw [hMr,hE'r]
    have hLow(z:ℂ)(hz:‖exp z‖≤a):M' z=z+(k (m+1):ℂ)*angularDeck:=by
      change M (E' z)=_
      rw [hMin (E' z) (by rw [hE'norm];exact hz.trans ((hab.trans hb).le))]
      dsimp [E',j];rw [hEL z hz];push_cast;ring
    have hHigh(z:ℂ)(hz:b≤‖exp z‖):M' z=M z:=by
      change M (E' z)=_
      have he:E' z=z:=by dsimp [E'];rw [hEU z hz];ring
      rw [he]
    refine ⟨T',β',hβ',hT'0,hT'n,M',hM'c,hM'E,hM'r,?_,fun z hz=>hLow z (hz.trans ha.le)⟩
    intro i hi
    by_cases hi':i≤m
    · obtain ⟨l,R,hl,hR',hCol⟩:=hCols i hi'
      have hrm:r m≤r i:=by
        rcases eq_or_lt_of_le hi' with he|he
        · rw [he]
        · exact (hDec _ _ he (by omega)).le
      refine ⟨max l b,R,max_lt hl (hb.trans_le hrm),hR',?_⟩
      intro z hz hzr
      rw [hHigh z ((le_max_right l b).trans hz.le)]
      exact hCol z ((le_max_left l b).trans_lt hz) hzr
    · have he:i=m+1:=by omega
      subst i
      exact ⟨r (m+1)-1,a,by linarith,ha,fun z _ hz=>hLow z hz.le⟩

end GeneralMultibrot.ActualAKLSRoundLogLevels
