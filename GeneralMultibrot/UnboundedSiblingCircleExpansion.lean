/- Strict expansion of the exact angular lift, including the
center t=0. It follows from the actual product's angular derivative. -/
module
public import GeneralMultibrot.UnboundedSiblingCircleLift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedSiblingCircleExpansion
open UnboundedSiblingCircleLift UnboundedComplexTransfer
open ActualDynamicalRayOrder UnboundedSiblingBlaschkeModel UnboundedSiblingBlaschkePolynomials
set_option maxHeartbeats 2500000

lemma phase_hasDerivAt (x:ℝ):
    HasDerivAt phaseAngle ((2*π:ℂ)*I*phaseAngle x) x:=by
  let a:ℂ:=(2*π:ℂ)*I
  have h:HasDerivAt (fun x:ℝ=>(x:ℂ)*a) a x:=by
    simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=x)).mul_const a
  have he: (fun x:ℝ=>Complex.exp ((x:ℂ)*a))=phaseAngle:=by
    funext t
    unfold phaseAngle a
    congr 1
    push_cast
    ring
  have hD:HasDerivAt (fun x:ℝ=>Complex.exp ((x:ℂ)*a)) (a*Complex.exp ((x:ℂ)*a)) x:=by
    simpa [Function.comp_def] using ((Complex.hasDerivAt_exp ((x:ℂ)*a)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x h
  rw [he] at hD
  have hEx:Complex.exp ((x:ℂ)*a)=phaseAngle x:=congrFun he x
  rw [hEx] at hD
  exact hD

lemma mobiusLift_differentiableAt {t:ℝ} (ht:0≤t) (ht1:t<1) (x:ℝ):
    DifferentiableAt ℝ (mobiusLift t) x:=by
  have hW:HasDerivAt (fun y:ℝ=>(1:ℂ)-(t:ℂ)*phaseAngle y)
    (-(t:ℂ)*((2*π:ℂ)*I*phaseAngle x)) x:=by
    simpa [neg_mul] using ((phase_hasDerivAt x).const_mul (t:ℂ)).const_sub (1:ℂ)
  have hLog:=((Complex.hasDerivAt_log (Or.inl (right_factor ht ht1 x))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x hW
  have hArg:=imCLM.hasFDerivAt.comp_hasDerivAt x hLog
  have hA:DifferentiableAt ℝ (fun y:ℝ=>(1-(t:ℂ)*phaseAngle y).arg) x:=by
    simpa only [Function.comp_def,imCLM_apply,Complex.log_im] using hArg.differentiableAt
  exact ((differentiableAt_id.add_const (1/2)).sub (hA.div_const π))

lemma liftReturn_differentiableAt {d:ℕ} (hd:0<d) (θ:ℝ) {t:ℝ} (ht:0≤t) (ht1:t<1) (x:ℝ):
    DifferentiableAt ℝ (liftReturn d θ t) x:=by
  have hD:=mobiusLift_differentiableAt ht ht1 x
  have hOut:=mobiusLift_differentiableAt (pow_nonneg ht _) (pow_lt_one₀ ht ht1 hd.ne') ((d:ℝ)*mobiusLift t x)
  exact (hOut.comp x (hD.const_mul (d:ℝ))).const_add θ

lemma liftReturn_zero (d:ℕ) (hd:0<d) (θ x:ℝ):
    liftReturn d θ 0 x=θ+(d:ℝ)*x+((d:ℝ)+1)/2:=by
  simp [liftReturn,mobiusLift,zero_pow hd.ne']
  ring

theorem liftReturn_deriv_gt {d:ℕ} (hd:2≤d) (θ:ℝ) {t:ℝ} (ht:0≤t) (ht1:t<1) (x:ℝ):
    1<deriv (liftReturn d θ t) x:=by
  rcases eq_or_lt_of_le ht with h0|ht0
  · subst t
    have he:liftReturn d θ 0=fun x=>θ+(d:ℝ)*x+((d:ℝ)+1)/2:=funext (liftReturn_zero d (by omega) θ)
    rw [he,show deriv (fun x:ℝ=>θ+(d:ℝ)*x+((d:ℝ)+1)/2) x=d by
      simpa using (((hasDerivAt_id x).const_mul (d:ℝ)).const_add θ |>.add_const (((d:ℝ)+1)/2)).deriv]
    exact_mod_cast (show 1<d by omega)
  let k:=d-1
  have hk:0<k:=by dsimp [k];omega
  have hDK:k+1=d:=by dsimp [k];omega
  obtain ⟨P,hPz,hPB⟩:=actual_product_model hk ht0 ht1 (norm_phaseAngle θ)
  rw [hDK] at hPB
  have hEq:∀ y,phaseAngle (liftReturn d θ t y)=P.B (phaseAngle y):=by
    intro y
    rw [liftReturn_phase θ ht ht1 (by omega),hPB _ (mem_closedBall_zero_iff.2 (norm_phaseAngle y).le)]
  let L:=liftReturn d θ t
  have hLD:=liftReturn_differentiableAt (by omega:0<d) θ ht ht1 x
  have hLeft:= (phase_hasDerivAt (L x)).scomp x hLD.hasDerivAt
  have hRight:=((P.B_angular (norm_phaseAngle x)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x (phase_hasDerivAt x)
  have hE:(phaseAngle ∘ L)=P.B ∘ phaseAngle:=funext hEq
  have hL':HasDerivAt (phaseAngle ∘ L) (((deriv L x:ℝ):ℂ)*((2*π:ℂ)*I*phaseAngle (L x))) x:=by
    simpa [Complex.real_smul] using hLeft
  have hR':HasDerivAt (P.B ∘ phaseAngle)
    ((P.B (phaseAngle x)/phaseAngle x)*(P.density (phaseAngle x):ℂ)*((2*π:ℂ)*I*phaseAngle x)) x:=by
    simpa [mul_assoc,mul_left_comm,mul_comm] using hRight
  rw [hE] at hL'
  have hD:=hL'.unique hR'
  have hz:phaseAngle x≠0:=norm_ne_zero_iff.1 (by rw [norm_phaseAngle];exact one_ne_zero)
  have hLz:phaseAngle (L x)≠0:=norm_ne_zero_iff.1 (by rw [norm_phaseAngle];exact one_ne_zero)
  have hπ:(2*π:ℂ)≠0:=mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  rw [←hEq x] at hD
  have hDen: ((deriv L x:ℝ):ℂ)*(2*π*I*phaseAngle (L x))=(P.density (phaseAngle x):ℂ)*(2*π*I*phaseAngle (L x)):=by
    convert hD using 1
    field_simp [hz]
    <;> ring
  have he:deriv L x=P.density (phaseAngle x):=by
    exact_mod_cast (mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hπ I_ne_zero) hLz) hDen)
  rw [show deriv (liftReturn d θ t) x=deriv L x from rfl,he]
  exact P.density_gt hk (norm_phaseAngle x)

theorem liftIter_deriv_gt {d:ℕ} (hd:2≤d) (θ:ℝ) {t:ℝ} (ht:0≤t) (ht1:t<1) {q:ℕ} (hq:0<q) (x:ℝ):
    1<deriv ((liftReturn d θ t)^[q]) x:=by
  let L:=liftReturn d θ t
  have hD:Differentiable ℝ L:=fun y=>liftReturn_differentiableAt (by omega) θ ht ht1 y
  induction q with
  | zero=>omega
  | succ n ih=>
    rw [iterate_succ',deriv_comp _ (hD _) ((hD.iterate n) _)]
    by_cases he:n=0
    · subst n;simpa using liftReturn_deriv_gt hd θ ht ht1 x
    · have ha:=liftReturn_deriv_gt hd θ ht ht1 ((L^[n]) x)
      have hb:=ih (Nat.pos_of_ne_zero he)
      exact ha.trans (lt_mul_of_one_lt_right (zero_lt_one.trans ha) hb)

theorem displacement_strictMono {d:ℕ} (hd:2≤d) (θ:ℝ) {t:ℝ} (ht:0≤t) (ht1:t<1) {q:ℕ} (hq:0<q):
    StrictMono (fun x=>((liftReturn d θ t)^[q]) x-x):=by
  let L:=liftReturn d θ t
  have hD:Differentiable ℝ L:=fun y=>liftReturn_differentiableAt (by omega) θ ht ht1 y
  apply strictMono_of_deriv_pos
  intro x
  have he:HasDerivAt (fun y:ℝ=>(L^[q]) y-y) (deriv (L^[q]) x-1) x:=
    ((hD.iterate q x).hasDerivAt.sub (hasDerivAt_id x))
  rw [he.deriv]
  exact sub_pos.2 (liftIter_deriv_gt hd θ ht ht1 hq x)

end GeneralMultibrot.UnboundedSiblingCircleExpansion
