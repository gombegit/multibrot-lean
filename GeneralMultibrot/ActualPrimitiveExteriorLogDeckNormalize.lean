/- A continuous exterior log quotient of a local power centralizer
has a SINGLE deck carry. Remove that root-of-unity carry. The
result obeys exact multiplication by d, so its size near the
unit circle follows by the first positive exit into a fixed
compact annulus. No local connectivity or boundary landing. -/
module
public import GeneralMultibrot.ActualPrimitiveExteriorLogFromQC
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalWinding
namespace GeneralMultibrot.ActualPrimitiveExteriorLogDeckNormalize
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_exterior_log_deck_normalize
    {d:ℕ}(hd:2≤d){A L:ℂ→ℂ}
    (hL:ContinuousOn L {w:ℂ|1<‖w‖})
    (hLog:∀w,1<‖w‖→exp (L w)=A w/w)
    {t:ℝ}(ht:1<t)
    (hPow:∀w,1<‖w‖→‖w‖<t→A (w^d)=(A w)^d):
    ∃ζ:ℂ,ζ^(d-1)=1∧‖ζ‖=1∧∃M:ℂ→ℂ,
      ContinuousOn M {w:ℂ|1<‖w‖}∧
      (∀w,1<‖w‖→exp (M w)=ζ*A w/w)∧
      ∀w,1<‖w‖→‖w‖<t→M (w^d)=(d:ℂ)*M w:=by
  let U:={w:ℂ|1<‖w‖}
  let V:={w:ℂ|1<‖w‖∧‖w‖<t}
  let S:={z:ℂ|0<z.re∧z.re<Real.log t}
  have hSc:Convex ℝ S:=((convex_Ioi (0:ℝ)).inter (convex_Iio (Real.log t))).linear_preimage Complex.reLm
  have hVimg:exp '' S=V:=by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      change 1<‖exp z‖∧‖exp z‖<t
      rw[norm_exp,←Real.exp_log (zero_lt_one.trans ht)]
      exact ⟨Real.one_lt_exp_iff.mpr hz.1,Real.exp_lt_exp.mpr hz.2⟩
    · intro hw
      refine ⟨log w,?_,exp_log (norm_pos_iff.1 (zero_lt_one.trans hw.1))⟩
      change 0<(log w).re∧(log w).re<Real.log t
      rw[Complex.log_re]
      exact ⟨Real.log_pos hw.1,Real.log_lt_log (zero_lt_one.trans hw.1) hw.2⟩
  have hVc:IsPreconnected V:=hVimg ▸ hSc.isPreconnected.image exp continuous_exp.continuousOn
  let w₀:ℂ:=((1+t)/2:ℝ)
  have hw₀:w₀∈V:=by
    change 1<‖(((1+t)/2:ℝ):ℂ)‖∧‖(((1+t)/2:ℝ):ℂ)‖<t
    rw[Complex.norm_real,Real.norm_of_nonneg (by linarith)]
    exact ⟨by linarith,by linarith⟩
  have hPowMaps:MapsTo (fun w:ℂ=>w^d) V U:=by
    intro w hw
    change 1<‖w^d‖
    rw[norm_pow];exact one_lt_pow₀ hw.1 (by omega)
  have hLC:ContinuousOn (fun w:ℂ=>L (w^d)) V:=
    hL.comp (continuous_id.pow d).continuousOn hPowMaps
  have hDC:ContinuousOn (fun w:ℂ=>(d:ℂ)*L w) V:=(hL.mono (show V ⊆ U from fun _ hz=>hz.1)).const_mul _
  have hExp:∀w∈V,exp (L (w^d))=exp ((d:ℂ)*L w):=by
    intro w hw
    rw[hLog _ (hPowMaps hw),Complex.exp_natCast_mul,hLog _ hw.1,div_pow,hPow _ hw.1 hw.2]
  let K:=L (w₀^d)-(d:ℂ)*L w₀
  have hCarry:∀w∈V,L (w^d)-(d:ℂ)*L w=K:=by
    intro w hw
    have he:=log_unique hVc hLC hDC hExp hw₀ hw
    dsimp[K]
    linear_combination he
  have hK:exp K=1:=by
    dsimp[K];rw[exp_sub,hExp _ hw₀,div_self (exp_ne_zero _)]
  let D:ℂ:=(d-1:ℕ)
  have hD:D≠0:=by dsimp[D];exact_mod_cast (by omega:d-1≠0)
  have hDcast:D=(d:ℂ)-1:=by dsimp[D];rw[Nat.cast_sub (by omega:1≤d),Nat.cast_one]
  let ζ:=exp (K/D)
  have hζ:ζ^(d-1)=1:=by
    rw[show ζ=exp (K/D) from rfl,←exp_natCast_mul]
    change exp (D*(K/D))=1
    rw[show D*(K/D)=K by field_simp,hK]
  have hζn:‖ζ‖=1:=by
    have hh:=congrArg norm hζ
    rw[norm_pow,norm_one] at hh
    apply (pow_left_inj₀ (norm_nonneg ζ) zero_le_one (by omega:d-1≠0)).mp
    simpa using hh
  let M:ℂ→ℂ:=fun w=>L w+K/D
  refine ⟨ζ,hζ,hζn,M,hL.add_const _,?_,?_⟩
  · intro w hw
    dsimp[M,ζ]
    rw[exp_add,hLog w hw]
    ring
  · intro w hw hwt
    have he:=hCarry w ⟨hw,hwt⟩
    dsimp[M]
    have hKdiv:D*(K/D)=K:=by field_simp
    rw[hDcast] at hKdiv ⊢
    linear_combination he-hKdiv

theorem actual_zero_twist_log_first_exit_bound
    {d:ℕ}(hd:2≤d){M:ℂ→ℂ}
    (hM:ContinuousOn M {w:ℂ|1<‖w‖})
    {t:ℝ}(ht:1<t)(hPow:∀w,1<‖w‖→‖w‖<t→M (w^d)=(d:ℂ)*M w)
    {δ:ℝ}(hδ:1<δ)(hδt:δ<t):
    ∃C>0,∀w,1<‖w‖→‖w‖<δ→‖M w‖≤C*Real.log ‖w‖:=by
  let K:={w:ℂ|δ≤‖w‖∧‖w‖≤δ^d}
  have hK:IsCompact K:=by
    have he:K=closedBall (0:ℂ) (δ^d)∩{w:ℂ|δ≤‖w‖}:=by
      ext w;simp[K,mem_closedBall_zero_iff,and_comm]
    rw[he]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hMK:ContinuousOn M K:=hM.mono fun _ hz=>hδ.trans_le hz.1
  obtain ⟨B,hB⟩:=(hK.image_of_continuousOn hMK).isBounded.exists_norm_le
  let C:ℝ:=(max B 0+1)/Real.log δ
  have hlogδ:0<Real.log δ:=Real.log_pos hδ
  refine ⟨C,by dsimp[C];positivity,?_⟩
  intro w hw hwδ
  obtain ⟨m,hm⟩:=pow_unbounded_of_one_lt δ hw
  obtain ⟨k,hk⟩:=pow_unbounded_of_one_lt m (show 1<d by omega)
  have hExit:∃n:ℕ,δ≤‖w‖^(d^n):=⟨k,(hm.trans_le (pow_le_pow_right₀ hw.le hk.le)).le⟩
  let n:=Nat.find hExit
  have hn:δ≤‖w‖^(d^n):=Nat.find_spec hExit
  have hPrev(i:ℕ)(hi:i<n):‖w‖^(d^i)<δ:=lt_of_not_ge (Nat.find_min hExit hi)
  have hn0:n≠0:=by
    intro he
    rw[he,pow_zero,pow_one] at hn
    exact (not_le_of_gt hwδ) hn
  obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero hn0
  have hTop:‖w‖^(d^n)≤δ^d:=by
    rw[hj,pow_succ,pow_mul]
    exact (pow_lt_pow_left₀ (hPrev j (by omega)) (by positivity) (by omega:d≠0)).le
  have hNorm:‖w^(d^n)‖=‖w‖^(d^n):=norm_pow _ _
  have hW:w^(d^n)∈K:=by
    change δ≤‖w^(d^n)‖∧‖w^(d^n)‖≤δ^d
    rw[hNorm];exact ⟨hn,hTop⟩
  have hIter:∀i≤n,M (w^(d^i))=(d:ℂ)^i*M w:=by
    intro i hi
    induction i with
    | zero=>simp
    | succ i ih=>
      have hi':i<n:=by omega
      have hOut:1<‖w^(d^i)‖:=by rw[norm_pow];exact one_lt_pow₀ hw (pow_ne_zero _ (by omega:d≠0))
      have hBelow:‖w^(d^i)‖<t:=by rw[norm_pow];exact (hPrev i hi').trans hδt
      simp only[pow_succ,pow_mul]
      rw[hPow _ hOut hBelow,ih hi'.le]
      ring
  have hBound:‖M (w^(d^n))‖≤B:=hB _ (mem_image_of_mem M hW)
  rw[hIter n le_rfl,norm_mul,norm_pow,Complex.norm_natCast] at hBound
  have hLogs:Real.log δ≤(d:ℝ)^n*Real.log ‖w‖:=by
    have he:=Real.log_le_log (zero_lt_one.trans hδ) hn
    rwa[Real.log_pow,Nat.cast_pow] at he
  have hdpos:0<(d:ℝ)^n:=by positivity
  have hCuse:B≤(max B 0+1):=by linarith[le_max_left B 0]
  have he:(d:ℝ)^n*‖M w‖≤(d:ℝ)^n*(C*Real.log ‖w‖):=by
    calc
      (d:ℝ)^n*‖M w‖≤B:=hBound
      _≤max B 0+1:=hCuse
      _=C*Real.log δ:=by dsimp[C];field_simp
      _≤C*((d:ℝ)^n*Real.log ‖w‖):=mul_le_mul_of_nonneg_left hLogs (by dsimp[C];positivity)
      _=(d:ℝ)^n*(C*Real.log ‖w‖):=by ring
  exact le_of_mul_le_mul_left he hdpos

end GeneralMultibrot.ActualPrimitiveExteriorLogDeckNormalize
