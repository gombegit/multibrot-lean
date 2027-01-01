/- General-degree actual normalized-coordinate exponent adapter for
source §13.2 (Kurik Apache-2.0, pinned 1927e00ddc59). Fixed d changes
constants, not the 1/10 loop budget and 9/10 diameter exponent.
Ordinary far and previous-smaller cases retain actual copy geometry as
separate inputs, not arbitrary wake membership. -/
module
public import GeneralMultibrot.UnboundedActualRecordSplit
public import GeneralMultibrot.UnboundedOrdinaryPreimageCopyTransfer
public import GeneralMultibrot.UnboundedMarkedAttachmentOrdinary
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualOrdinaryExponent
open UnboundedQuantitative UnboundedMarkedMultiplierCover
open ActualDynamicalRayOrder ActualCoLandingPeriod ActualSibling21
set_option maxHeartbeats 3200000

/-- `L = log(10p)`. -/
noncomputable def Lp (p : ℝ) : ℝ := Real.log (10 * p)
/-- `B = exp √L`. -/
noncomputable def Bp (p : ℝ) : ℝ := Real.exp (Real.sqrt (Lp p))
/-- `B_δ = B + 1/δ`. -/
noncomputable def Bd (p δ : ℝ) : ℝ := Bp p + 1 / δ

lemma one_le_Bp (p : ℝ) : 1 ≤ Bp p := Real.one_le_exp (Real.sqrt_nonneg _)

/-- `B ≤ p^θ` for large `p` (Section 13.1: `log B / log p → 0`). -/
lemma Bp_le_rpow {θ : ℝ} (hθ : 0 < θ) {p : ℝ} (h10 : 10 ≤ p) (hpθ : Real.exp (2 / θ ^ 2) ≤ p) :
    Bp p ≤ p ^ θ := by
  have hp : 0 < p := by linarith
  set u := Real.log p
  have hu10 : Real.log 10 ≤ u := Real.log_le_log (by norm_num) h10
  have hu0 : 0 < u := lt_of_lt_of_le (Real.log_pos (by norm_num)) hu10
  have hL : Lp p ≤ 2 * u := by
    unfold Lp; rw [Real.log_mul (by norm_num) hp.ne']; linarith
  have hu2 : 2 / θ ^ 2 ≤ u := by
    rw [← Real.log_exp (2 / θ ^ 2)]; exact Real.log_le_log (Real.exp_pos _) hpθ
  have hsq : Real.sqrt (Lp p) ≤ θ * u := by
    rw [Real.sqrt_le_left (by positivity)]
    have : 2 ≤ θ ^ 2 * u := by
      have := mul_le_mul_of_nonneg_left hu2 (sq_nonneg θ)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    nlinarith
  unfold Bp
  rw [Real.rpow_def_of_pos hp, mul_comm]
  exact Real.exp_le_exp.2 hsq



/-- Every primitive multiplier-k attachment has normalized coordinate
at least 1/((d−1)k) from the designated root, without identifying the
other co-root branches. -/
theorem normalized_attachment_separation {d k:ℕ}(hd:2≤d)(hk:2≤k){ζ:ℂ}(hζ:‖ζ‖=1)
    (hPrim:IsPrimitiveRoot (ζ^(d-1)) k):1/(((d-1:ℕ):ℝ)*(k:ℝ))≤‖ζ-1‖:=by
  have hdR:1≤((d-1:ℕ):ℝ):=by exact_mod_cast (show 1≤d-1 by omega)
  have hkR:(2:ℝ)≤k:=by exact_mod_cast hk
  have hdk:0<((d-1:ℕ):ℝ)*(k:ℝ):=by positivity
  by_cases hNear:‖ζ-1‖≤1/2
  · obtain ⟨τ,hτ,hPow,hb⟩:=actual_signed_root_angle hd hζ hNear
    have hτ0:τ≠0:=by
      intro he
      have h1:ζ^(d-1)=1:=by rw [hPow,he];simp [phaseAngle]
      have h2:k∣1:=(hPrim.pow_eq_one_iff_dvd 1).1 (by rw [pow_one,h1])
      have:=Nat.le_of_dvd (by norm_num:0<1) h2
      omega
    have hM:phaseAngle ((k:ℝ)*τ)=phaseAngle 0:=by rw [phaseAngle_pow,←hPow,hPrim.pow_eq_one];simp [phaseAngle]
    obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 hM
    have hj0:j≠0:=by intro he;rw [he,Int.cast_zero,zero_add] at hj;exact (mul_ne_zero (by positivity) hτ0) hj
    have hAbs:1≤|(j:ℝ)|:=by exact_mod_cast (Int.one_le_abs hj0)
    have hkt:1≤(k:ℝ)*|τ|:=by calc
      1≤|(j:ℝ)|:=hAbs
      _=|(k:ℝ)*τ|:=by rw [hj,zero_add]
      _=(k:ℝ)*|τ|:=by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg k)]
    have h := mul_le_mul_of_nonneg_left hb (show 0≤(k:ℝ) by positivity)
    rw [div_le_iff₀ hdk]
    nlinarith
  · have hHalf:1/(((d-1:ℕ):ℝ)*(k:ℝ))≤1/2:=by
      apply one_div_le_one_div_of_le (by norm_num:0<(2:ℝ))
      nlinarith [mul_nonneg (show 0≤((d-1:ℕ):ℝ)-1 by linarith) (show 0≤(k:ℝ)-2 by linarith)]
    exact hHalf.trans (le_of_not_ge hNear)

/-- Primitive attachment separation from EVERY normalized co-root. -/
theorem normalized_attachment_all_root_separation {d k:ℕ}(hd:2≤d)(hk:2≤k){ζ:ℂ}(hζ:‖ζ‖=1)
    (hPrim:IsPrimitiveRoot (ζ^(d-1)) k):∀η:ℂ,η^(d-1)=1→1/(((d-1:ℕ):ℝ)*(k:ℝ))≤‖ζ-η‖:=by
  intro η hη
  have hηN:=Complex.norm_eq_one_of_pow_eq_one hη (show d-1≠0 by omega)
  have hη0:η≠0:=by intro h;rw [h,norm_zero] at hηN;norm_num at hηN
  have hN:‖ζ/η‖=1:=by rw [norm_div,hζ,hηN,div_one]
  have hP:IsPrimitiveRoot ((ζ/η)^(d-1)) k:=by rw [div_pow,hη,div_one];exact hPrim
  have h:=normalized_attachment_separation hd hk hN hP
  rw [show ζ/η-1=(ζ-η)/η by field_simp,norm_div,hηN,div_one] at h
  exact h

/-- Uniform metric comparison from a true analytic normalized multiplier
lift. The derivative bound remains valid near an inactive co-root. -/
theorem normalized_lift_displacement {d:ℕ}(hd:2≤d){ξ ζ:ℂ}(hξ:‖ξ‖=1){R:ℝ}(hR:0<R)(hR2:R≤1/2)
    {Z:ℂ→ℂ}(hZ:AnalyticOnNhd ℂ Z (ball ξ R))(hZ0:Z ξ=ζ)
    (hPow:∀w∈ball ξ R,(Z w)^(d-1)=w):
    ∀ w∈ball ξ R,‖Z w-ζ‖≤(2:ℝ)^((d-1)-1)*‖w-ξ‖:=by
  have hd1:0<d-1:=by omega
  have hD:∀w∈ball ξ R,‖deriv Z w‖≤(2:ℝ)^((d-1)-1):=by
    intro w hw
    have hZpw:‖Z w‖^(d-1)=‖w‖:=by rw [←norm_pow,hPow _ hw]
    have hw0:1/2<‖w‖:=by
      have he:=norm_sub_norm_le ξ w
      rw [hξ,norm_sub_rev] at he
      have hr:=mem_ball_iff_norm.1 hw
      linarith
    have hZW:1/2≤‖Z w‖:=by
      by_contra! h
      have he:‖Z w‖^(d-1)≤‖Z w‖:=by
        have hm:d-1=1+(d-2):=by omega
        rw [hm,pow_add,pow_one]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (by linarith))
      linarith
    have hEq:(fun u:ℂ=>(Z u)^(d-1))=ᶠ[𝓝 w] id:=by
      filter_upwards [isOpen_ball.mem_nhds hw] with u hu
      exact hPow u hu
    have he:HasDerivAt (fun u:ℂ=>(Z u)^(d-1)) (((d-1:ℕ):ℂ)*(Z w)^((d-1)-1)*deriv Z w) w:=
      (hZ w hw).differentiableAt.hasDerivAt.fun_pow _
    have he':((d-1:ℕ):ℂ)*(Z w)^((d-1)-1)*deriv Z w=1:=by rw [←he.deriv,hEq.deriv_eq,deriv_id]
    have hn:=congrArg norm he'
    rw [norm_mul,norm_mul,Complex.norm_natCast,norm_pow,norm_one] at hn
    have hdR:1≤((d-1:ℕ):ℝ):=by exact_mod_cast hd1
    have hPow':(1/2:ℝ)^((d-1)-1)≤‖Z w‖^((d-1)-1):=pow_le_pow_left₀ (by norm_num) hZW _
    have h1:((1/2:ℝ)^((d-1)-1))*‖deriv Z w‖≤1:=by
      calc (1/2:ℝ)^((d-1)-1)*‖deriv Z w‖≤‖Z w‖^((d-1)-1)*‖deriv Z w‖:=mul_le_mul_of_nonneg_right hPow' (norm_nonneg _)
        _≤((d-1:ℕ):ℝ)*(‖Z w‖^((d-1)-1)*‖deriv Z w‖):=le_mul_of_one_le_left (by positivity) hdR
        _=1:=by rw [←mul_assoc,hn]
    rw [div_pow,one_pow,one_div,mul_comm,←div_eq_mul_inv,div_le_iff₀ (by positivity)] at h1
    simpa using h1
  intro w hw
  let r:=‖w-ξ‖
  have hr:0≤r:=norm_nonneg _
  have hR':r<R:=mem_ball_iff_norm.1 hw
  have h:‖Z w-Z ξ‖≤(2:ℝ)^((d-1)-1)*‖w-ξ‖:=
    (convex_closedBall ξ r).norm_image_sub_le_of_norm_deriv_le
      (fun u hu=>(hZ u (closedBall_subset_ball hR' hu)).differentiableAt)
      (fun u hu=>hD u (closedBall_subset_ball hR' hu)) (mem_closedBall_self hr) (mem_closedBall_iff_norm.2 le_rfl)
  simpa [hZ0] using h

/-- Uniform explicit ordinary far/near-small exponent inputs for the two
actual loop length estimates of §13.2. The chart variable μ is compared
to ξ=ζ^(d−1), but the loop scale is evaluated at true normalized ζ,w.
The previous parameter also uses its original normalized sheet η. -/
theorem actual_ordinary_exponent_inputs {d:ℕ}(hd:2≤d){Cs Dlift Dstrip r₁:ℝ}
    (hCs:1≤Cs)(hLift:0≤Dlift)(hStrip:0<Dstrip)(hr₁:0<r₁):
    let b:=1/(10*Cs)
    let θ:=1/(30*Cs^2)
    ∃ Q₀:ℕ,∀ Q:ℕ,Q₀≤Q→1≤Q→
      ∀ ζ w μ:ℂ,‖ζ‖=1→‖μ-ζ^(d-1)‖≤(Q:ℝ)^(-(1/4:ℝ))/2→
      ‖w-ζ‖≤Dlift*‖μ-ζ^(d-1)‖→
      ((∀η:ℂ,η^(d-1)=1→(Q:ℝ)^(-b)≤‖ζ-η‖)→
        let δ:=(Q:ℝ)^(-b)
        1/(Q:ℝ)≤δ∧δ≤1∧(∀η:ℂ,η^(d-1)=1→δ≤‖ζ-η‖)∧(Bd Q δ)^Cs≤2^Cs*(Q:ℝ)^(1/10:ℝ)∧
        ‖w-ζ‖<((Bd Q δ)^Cs)⁻¹)∧
      (‖ζ-1‖<(Q:ℝ)^(-b)→∀k:ℕ,2≤k→(k:ℝ)≤(Q:ℝ)^θ→
        ∀η:ℂ,‖η‖=1→IsPrimitiveRoot (η^(d-1)) k→
        ‖μ-1‖<r₁∧
        ∀Z w':ℂ,‖Z‖≤Dstrip*‖μ-1‖→w'=η*Complex.exp (Z/(((d-1:ℕ):ℂ)*(k:ℂ)^2))→
        let δ:=1/(((d-1:ℕ):ℝ)*(k:ℝ))
        1/(Q:ℝ)≤δ∧δ≤1∧(∀u:ℂ,u^(d-1)=1→δ≤‖η-u‖)∧(Bd Q δ)^Cs≤(d:ℝ)^Cs*(Q:ℝ)^(1/(30*Cs))∧
        ‖w'-η‖<((Bd Q δ)^Cs)⁻¹):=by
  intro b θ
  have hb:0<b:=by dsimp [b];positivity
  have hθ:0<θ:=by dsimp [θ];positivity
  have hb1:b≤1/10:=by dsimp [b];rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith
  have hθb:θ≤b:=by dsimp [θ,b];rw [div_le_div_iff₀ (by positivity) (by positivity)];nlinarith
  have hθ1:θ<1:=by linarith
  have hbCs:b*Cs=1/10:=by dsimp [b];field_simp
  have hθCs:θ*Cs=1/(30*Cs):=by dsimp [θ];field_simp
  have hθCsb:1/(30*Cs)<b:=by dsimp [b];apply div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
  let D:=((d-1:ℕ):ℝ)*2^(d-1)+1
  have hD:0<D:=by dsimp [D];positivity
  let Kfar:=(2:ℝ)^Cs*Dlift/2
  let Knear:=(d:ℝ)^Cs*(2*Dstrip*D)
  obtain ⟨N₁,hN₁⟩:=eventual_rpow_strict_comparison (K:=Kfar) (α:=1/10) (β:=1/4) (by norm_num)
  obtain ⟨N₂,hN₂⟩:=eventual_rpow_strict_comparison (K:=Knear) (α:=1/(30*Cs)) (β:=b) hθCsb
  obtain ⟨N₃,hN₃⟩:=eventual_rpow_strict_comparison (K:=((d-1:ℕ):ℝ)) (α:=θ) (β:=1) hθ1
  obtain ⟨N₄,hN₄⟩:=eventual_rpow_strict_comparison (K:=D/r₁) (α:=0) (β:=b) hb
  obtain ⟨N₅,hN₅⟩:=eventual_rpow_strict_comparison (K:=Dstrip*D) (α:=0) (β:=b) hb
  let N₆:=max 10 ⌈Real.exp (2/θ^2)⌉₊
  let Q₀:=max N₁ (max N₂ (max N₃ (max N₄ (max N₅ N₆))))
  refine ⟨Q₀,?_⟩
  intro Q hQ hQ1 ζ w μ hζ hμ hw
  have hQ1R:1≤(Q:ℝ):=by exact_mod_cast hQ1
  have hQ0:0<(Q:ℝ):=by linarith
  have hQ₁:N₁≤Q:=(le_max_left _ _).trans hQ
  have hQ₂:N₂≤Q:=(le_max_left _ _).trans ((le_max_right _ _).trans hQ)
  have hQ₃:N₃≤Q:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ))
  have hQ₄:N₄≤Q:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ)))
  have hQ₅:N₅≤Q:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ))))
  have hQ₆:N₆≤Q:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hQ))))
  have hB:Bp Q≤(Q:ℝ)^θ:=Bp_le_rpow hθ (by exact_mod_cast (show 10≤Q from (le_max_left _ _).trans hQ₆))
    ((Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp (2/θ^2)⌉₊≤Q from (le_max_right _ _).trans hQ₆)))
  constructor
  · intro hFar δ
    have hδ0:0<δ:=by dsimp [δ];positivity
    have hδinv:δ⁻¹=(Q:ℝ)^b:=by dsimp [δ];rw [Real.rpow_neg hQ0.le,inv_inv]
    have hδ1:1/(Q:ℝ)≤δ:=by rw [one_div,←Real.rpow_neg_one];exact Real.rpow_le_rpow_of_exponent_le hQ1R (by linarith)
    have hδ2:δ≤1:=Real.rpow_le_one_of_one_le_of_nonpos hQ1R (by linarith)
    have hBD:Bd Q δ≤2*(Q:ℝ)^b:=by
      unfold Bd;rw [one_div,hδinv]
      have hh:=hB.trans (Real.rpow_le_rpow_of_exponent_le hQ1R hθb);linarith
    have hBd0:0<Bd Q δ:=by unfold Bd;have:=one_le_Bp (Q:ℝ);positivity
    have hLen:Bd Q δ ^ Cs≤2^Cs*(Q:ℝ)^(1/10:ℝ):=by
      calc Bd Q δ ^ Cs≤(2*(Q:ℝ)^b)^Cs:=Real.rpow_le_rpow hBd0.le hBD (by linarith)
        _=_:=by rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_mul hQ0.le,hbCs]
    have hSmall:‖w-ζ‖<((Bd Q δ)^Cs)⁻¹:=by
      have h1:‖w-ζ‖≤Dlift*((Q:ℝ)^(-(1/4:ℝ))/2):=hw.trans (mul_le_mul_of_nonneg_left hμ hLift)
      have h2:=hN₁ Q hQ₁
      have hE:((2:ℝ)^Cs*(Q:ℝ)^(1/10:ℝ))*(Dlift*((Q:ℝ)^(-(1/4:ℝ))/2))<1:=by
        have hh:=mul_lt_mul_of_pos_right h2 (Real.rpow_pos_of_pos hQ0 (1/10:ℝ))
        have ee:(Q:ℝ)^(-(1/10:ℝ))*(Q:ℝ)^(1/10:ℝ)=1:=by rw [←Real.rpow_add hQ0];norm_num
        rw [ee] at hh
        calc ((2:ℝ)^Cs*(Q:ℝ)^(1/10:ℝ))*(Dlift*((Q:ℝ)^(-(1/4:ℝ))/2))=(Kfar*(Q:ℝ)^(-(1/4:ℝ)))*(Q:ℝ)^(1/10:ℝ):=by dsimp [Kfar];ring
          _<1:=hh
      have h3 : (Bd Q δ)^Cs*‖w-ζ‖<1:=(mul_le_mul hLen h1 (norm_nonneg _) (by positivity)).trans_lt hE
      rw [←one_div,lt_div_iff₀ (show 0<(Bd Q δ)^Cs by positivity)]
      simpa [mul_comm] using h3
    exact ⟨hδ1,hδ2,hFar,hLen,hSmall⟩
  · intro hNear k hk hkθ η hη hPrim
    have hkR:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
    have hdk:0<((d-1:ℕ):ℝ):=by exact_mod_cast (show 0<d-1 by omega)
    have hPow:‖ζ^(d-1)-1‖≤(((d-1:ℕ):ℝ)*2^(d-1))*‖ζ-1‖:=by
      have h:=norm_pow_sub_pow_le_two (hζ.trans_le (by norm_num)) (by simp:‖(1:ℂ)‖≤2) (d-1)
      rwa [one_pow] at h
    have hμ1:‖μ-1‖≤D*(Q:ℝ)^(-b):=by
      have hT:=norm_add_le (μ-ζ^(d-1)) (ζ^(d-1)-1)
      rw [sub_add_sub_cancel] at hT
      have hP:(Q:ℝ)^(-(1/4:ℝ))≤(Q:ℝ)^(-b):=Real.rpow_le_rpow_of_exponent_le hQ1R (by linarith)
      have hZ:=mul_le_mul_of_nonneg_left hNear.le (show 0≤((d-1:ℕ):ℝ)*2^(d-1) by positivity)
      have h1:‖μ-ζ^(d-1)‖≤(Q:ℝ)^(-b):=by linarith [Real.rpow_nonneg hQ0.le (-(1/4:ℝ))]
      dsimp [D]
      nlinarith
    have hμsmall:‖μ-1‖<r₁:=by
      have h:=hN₄ Q hQ₄
      rw [neg_zero,Real.rpow_zero] at h
      have he:D*(Q:ℝ)^(-b)/r₁<1:=by convert h using 1 <;> ring
      rw [div_lt_iff₀ hr₁,one_mul] at he
      exact hμ1.trans_lt he
    refine ⟨hμsmall,?_⟩
    intro Z w' hZ hw' δ
    have hδ0:0<δ:=by dsimp [δ];positivity
    have hδdist:∀u:ℂ,u^(d-1)=1→δ≤‖η-u‖:=normalized_attachment_all_root_separation hd hk hη hPrim
    have hδone:δ≤1:=by dsimp [δ];rw [div_le_one (by positivity)];nlinarith [show 1≤((d-1:ℕ):ℝ) by exact_mod_cast (show 1≤d-1 by omega), show (2:ℝ)≤k by exact_mod_cast hk]
    have heDK:((d-1:ℕ):ℝ)*(k:ℝ)≤(Q:ℝ):=by
      have h:=hN₃ Q hQ₃
      rw [Real.rpow_neg_one,Real.rpow_neg hQ0.le,←div_eq_mul_inv] at h
      have he:((d-1:ℕ):ℝ)<((Q:ℝ)^θ)⁻¹*(Q:ℝ):=(div_lt_iff₀ hQ0).1 h
      have hF:=mul_lt_mul_of_pos_right he (Real.rpow_pos_of_pos hQ0 θ)
      rw [show ((Q:ℝ)^θ)⁻¹*(Q:ℝ)*(Q:ℝ)^θ=(Q:ℝ) by field_simp] at hF
      exact (mul_le_mul_of_nonneg_left hkθ hdk.le).trans hF.le
    have hδlo:1/(Q:ℝ)≤δ:=one_div_le_one_div_of_le (by positivity) heDK
    have hδinv:1/δ=((d-1:ℕ):ℝ)*(k:ℝ):=by change 1/(1/(((d-1:ℕ):ℝ)*(k:ℝ)))=_;rw [one_div_one_div]
    have hBD:Bd Q δ≤(d:ℝ)*(Q:ℝ)^θ:=by
      unfold Bd;rw [hδinv]
      have he:=mul_le_mul_of_nonneg_left hkθ hdk.le
      have hdcast:((d-1:ℕ):ℝ)+1=(d:ℝ):=by exact_mod_cast (show (d-1)+1=d by omega)
      nlinarith
    have hBd0:0<Bd Q δ:=by unfold Bd;have:=one_le_Bp (Q:ℝ);positivity
    have hLen:Bd Q δ ^ Cs≤(d:ℝ)^Cs*(Q:ℝ)^(1/(30*Cs)):=by
      calc Bd Q δ ^ Cs≤((d:ℝ)*(Q:ℝ)^θ)^Cs:=Real.rpow_le_rpow hBd0.le hBD (by linarith)
        _=_:=by rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_mul hQ0.le,hθCs]
    have hZB:‖Z‖≤Dstrip*D*(Q:ℝ)^(-b):=by nlinarith [mul_le_mul_of_nonneg_left hμ1 hStrip.le]
    have hArg:‖Z/(((d-1:ℕ):ℂ)*(k:ℂ)^2)‖≤‖Z‖:=by
      rw [norm_div,norm_mul,Complex.norm_natCast,norm_pow,Complex.norm_natCast]
      exact div_le_self (norm_nonneg _) (by nlinarith [show 1≤((d-1:ℕ):ℝ) by exact_mod_cast (show 1≤d-1 by omega),show (2:ℝ)≤k by exact_mod_cast hk])
    have hZSmall:‖Z‖≤1:=by have hh:=hN₅ Q hQ₅;rw [neg_zero,Real.rpow_zero] at hh;exact hZB.trans hh.le
    have hExp:=norm_exp_sub_one_le (hArg.trans hZSmall)
    have hW:‖w'-η‖≤2*Dstrip*D*(Q:ℝ)^(-b):=by
      rw [hw',←mul_sub_one,norm_mul,hη,one_mul]
      nlinarith [hExp,hArg,hZB]
    have hSmall:‖w'-η‖<((Bd Q δ)^Cs)⁻¹:=by
      have h2:=hN₂ Q hQ₂
      have hE:((d:ℝ)^Cs*(Q:ℝ)^(1/(30*Cs)))*(2*Dstrip*D*(Q:ℝ)^(-b))<1:=by
        have hh:=mul_lt_mul_of_pos_right h2 (Real.rpow_pos_of_pos hQ0 (1/(30*Cs)))
        have ee:(Q:ℝ)^(-(1/(30*Cs)))*(Q:ℝ)^(1/(30*Cs))=1:=by rw [←Real.rpow_add hQ0];simp
        rw [ee] at hh
        calc ((d:ℝ)^Cs*(Q:ℝ)^(1/(30*Cs)))*(2*Dstrip*D*(Q:ℝ)^(-b))=(Knear*(Q:ℝ)^(-b))*(Q:ℝ)^(1/(30*Cs)):=by dsimp [Knear];ring
          _<1:=hh
      have h3:(Bd Q δ)^Cs*‖w'-η‖<1:=(mul_le_mul hLen hW (norm_nonneg _) (by positivity)).trans_lt hE
      rw [←one_div,lt_div_iff₀ (show 0<(Bd Q δ)^Cs by positivity)]
      simpa [mul_comm] using h3
    exact ⟨hδlo,hδone,hδdist,hLen,hSmall⟩

end GeneralMultibrot.ActualOrdinaryExponent
