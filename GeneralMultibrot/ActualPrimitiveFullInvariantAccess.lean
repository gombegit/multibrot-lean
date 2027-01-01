/- Full rather than subsequential invariant exterior approach:
the integer logarithmic deck is constant and exact scaling confines
every short logarithmic direction to a compact cone. This is the
external-marking data needed to distinguish d−1 root rotations. -/
module
public import GeneralMultibrot.InvariantAccessLogOrbit
public import GeneralMultibrot.InvariantAccessCone
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.BoundedLocalBranches
namespace GeneralMultibrot.ActualPrimitiveFullInvariantAccess
set_option maxHeartbeats 4000000

theorem invariant_exterior_full_log_cone {d:ℕ}(hd:2≤d){L r:ℝ}
    (hL:1<L)(hr:0<r){F:ℝ→ℂ}
    (hF:ContinuousOn F (Ioo 0 r))
    (hNorm:∀t∈Ioo 0 r,1<‖F t‖)
    (hEq:∀t∈Ioo 0 (r/L),F (L*t)=(F t)^d):
    ∃(u:ℂ)(W:ℝ→ℂ)(s C:ℝ),‖u‖=1∧u^d=u∧0<s∧s<r∧0<C∧
      ContinuousOn W (Ioo 0 r)∧
      (∀t∈Ioo 0 r,0<(W t).re∧F t=Complex.exp (W t)*u)∧
      Tendsto W (𝓝[>] (0:ℝ)) (𝓝 0)∧
      (∀t∈Ioo 0 s,‖W t‖≤C*(W t).re):=by
  have hL0 : 0<L := zero_lt_one.trans hL
  have hdR : (1:ℝ)<d := by exact_mod_cast (show 1<d by omega)
  have hdC : (d:ℂ)≠0 := Nat.cast_ne_zero.2 (by omega)
  have hSub : Ioo (0:ℝ) (r/L)⊆Ioo 0 r := fun t ht=>⟨ht.1,ht.2.trans (div_lt_self hr hL)⟩
  have hMap : MapsTo (fun t : ℝ=>L*t) (Ioo 0 (r/L)) (Ioo 0 r) := fun t ht=>
    ⟨mul_pos hL0 ht.1,by
      have h := (lt_div_iff₀ hL0).1 ht.2
      linarith only [mul_comm L t ▸ h]⟩
  have hconv : Convex ℝ (Ioo (0:ℝ) r) := convex_Ioo _ _
  have hsc : IsSimplyConnected (Ioo (0:ℝ) r) :=
    hconv.isSimplyConnected ⟨r/2,⟨half_pos hr,half_lt_self hr⟩⟩
  obtain ⟨l,hl,hExp⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_Ioo hF
    (by rintro ⟨t,ht,he⟩;have hn := hNorm t ht;rw [he,norm_zero] at hn;linarith)
  have hExp' (t : ℝ) (ht : t∈Ioo 0 r) : Complex.exp (l t)=F t := hExp ht
  let D := fun t : ℝ=>l (L*t)-(d:ℂ)*l t
  have hDc : ContinuousOn D (Ioo 0 (r/L)) :=
    (hl.comp (continuous_const.mul continuous_id).continuousOn hMap).sub
      (continuousOn_const.mul (hl.mono hSub))
  have hDE (t : ℝ) (ht : t∈Ioo 0 (r/L)) : Complex.exp (D t)=1 := by
    have ht' := hSub ht
    have hLt := hMap ht
    dsimp [D]
    rw [exp_sub,exp_nat_mul,hExp' _ ht',hExp' _ hLt,hEq t ht]
    exact div_self (pow_ne_zero _ (norm_ne_zero_iff.mp ((zero_lt_one.trans (hNorm t ht')).ne')))
  let s := r/(2*L)
  have hs : s∈Ioo (0:ℝ) (r/L) := by
    constructor
    · positivity
    · have he : s=(r/L)/2 := by dsimp [s];ring
      rw [he];exact half_lt_self (div_pos hr hL0)
  let k := D s/(1-(d:ℂ))
  have hDen : (1:ℂ)-(d:ℂ)≠0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh;linarith
  have hkD : (1-(d:ℂ))*k=D s := by
    dsimp [k];field_simp
  have hDconst (t : ℝ) (ht : t∈Ioo 0 (r/L)) : D t=D s :=
    exp_fiber_const isPreconnected_Ioo hDc hDE ht hs
  have hkRe : k.re=0 := by
    have hDRe := congrArg norm (hDE s hs)
    rw [norm_exp,norm_one] at hDRe
    have hD0 : (D s).re=0 := Real.exp_injective (by rw [hDRe,Real.exp_zero])
    have he := congrArg Complex.re hkD
    simp only [sub_re,one_re,natCast_re,mul_re,sub_im,one_im,natCast_im,sub_self,zero_mul,sub_zero] at he
    exact (mul_eq_zero.1 (he.trans hD0)).resolve_left (sub_ne_zero.mpr hdR.ne)
  let u := Complex.exp k
  have hu : ‖u‖=1 := by rw [norm_exp,hkRe,Real.exp_zero]
  have huP : u^d=u := by
    dsimp [u];rw [←exp_nat_mul,show (d:ℂ)*k=k-D s by rw [←hkD];ring,exp_sub,hDE s hs,div_one]
  let W := fun t : ℝ=>l t-k
  have hWstep (t : ℝ) (ht : t∈Ioo 0 (r/L)) : W (L*t)=(d:ℂ)*W t := by
    have he := hDconst t ht
    dsimp [D] at he
    dsimp [W]
    linear_combination he-hkD
  have hWexp (t : ℝ) (ht : t∈Ioo 0 r) : Complex.exp (W t)*u=F t := by
    dsimp [W,u];rw [←exp_add,sub_add_cancel,hExp' _ ht]
  have hWc:ContinuousOn W (Ioo 0 r):=hl.sub continuousOn_const
  have hPos(t:ℝ)(ht:t∈Ioo 0 r):0<(W t).re:=by
    have he:=congrArg norm (hExp ht)
    change ‖Complex.exp (l t)‖=‖F t‖ at he
    rw[norm_exp] at he
    have h:=Real.exp_lt_exp.mp (show Real.exp 0<Real.exp (l t).re by rw[Real.exp_zero,he];exact hNorm t ht)
    dsimp[W];rw[hkRe,sub_zero];exact h
  have hsR:s<r:=(hSub hs).2
  have hsL:0<s/L:=div_pos hs.1 hL0
  let I:=Icc (s/L) s
  have hI:I⊆Ioo 0 r:=fun t ht=>⟨hsL.trans_le ht.1,ht.2.trans_lt hsR⟩
  have hS:s∈I:=⟨(div_le_self hs.1.le hL.le),le_rfl⟩
  obtain ⟨m,hmI,hm⟩:=isCompact_Icc.exists_isMinOn ⟨s,hS⟩ (continuous_re.comp_continuousOn (hWc.mono hI))
  have hm0:0<(W m).re:=hPos m (hI hmI)
  obtain ⟨M,hM⟩:=(isCompact_Icc.image_of_continuousOn (hWc.mono hI)).isBounded.exists_norm_le
  have hM0:0<M:=(hPos s (hI hS)).trans_le ((re_le_norm _).trans (hM _ (mem_image_of_mem _ hS)))
  have hScale(t:ℝ)(ht:0<t)(n:ℕ)(htn:L^n*t≤s):
      W (L^n*t)=((d:ℂ)^n)*W t:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      have hh:L^n*t≤L^(n+1)*t:=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL.le (Nat.le_succ n)) ht.le
      have ht' :L^n*t∈Ioo 0 (r/L):=⟨by positivity,(hh.trans htn).trans_lt hs.2⟩
      rw[pow_succ,show L^n*L*t=L*(L^n*t) by ring,hWstep _ ht',ih (hh.trans htn),pow_succ]
      ring
  have hNear(t:ℝ)(ht:t∈Ioo 0 s):∃n:ℕ,
      L^n*t∈I∧W (L^n*t)=(d:ℂ)^n*W t∧L^n≤s/t∧s/t<L^(n+1):=by
    have hst : (1:ℝ)≤s/t := (le_div_iff₀ ht.1).2 (by simpa using ht.2.le)
    obtain ⟨n,hn,hn'⟩:=exists_nat_pow_near hst hL
    have hhi:L^n*t≤s:=(le_div_iff₀ ht.1).1 hn
    have hlo:s/L≤L^n*t:=(div_le_iff₀ hL0).2 (by
      have h: s<L^(n+1)*t:=(div_lt_iff₀ ht.1).1 hn'
      rw[pow_succ] at h
      linarith only [h.le,show L^n*L*t=L^n*t*L by ring])
    exact ⟨n,⟨hlo,hhi⟩,hScale t ht.1 n hhi,hn,hn'⟩
  have hRatio(t:ℝ)(ht:t∈Ioo 0 s):‖W t‖≤(M/(W m).re)*(W t).re:=by
    obtain ⟨n,hnI,hnEq,_,_⟩:=hNear t ht
    have hN:=hM (W (L^n*t)) (mem_image_of_mem _ hnI)
    rw[hnEq,norm_mul,norm_pow,Complex.norm_natCast] at hN
    have hR: (W m).re≤(W (L^n*t)).re:=hm hnI
    rw[hnEq] at hR
    rw[←Complex.ofReal_natCast,←Complex.ofReal_pow,Complex.re_ofReal_mul] at hR
    have hDn:0<(d:ℝ)^n:=by positivity
    have he:‖W t‖*(W m).re≤M*(W t).re:=le_of_mul_le_mul_left (by
      calc
        (d:ℝ)^n*(‖W t‖*(W m).re)=((d:ℝ)^n*‖W t‖)*(W m).re:=by ring
        _≤M*(W m).re:=mul_le_mul_of_nonneg_right hN hm0.le
        _≤M*((d:ℝ)^n*(W t).re):=mul_le_mul_of_nonneg_left hR hM0.le
        _=(d:ℝ)^n*(M*(W t).re):=by ring) hDn
    calc
      ‖W t‖=(‖W t‖*(W m).re)/(W m).re:=by field_simp
      _≤(M*(W t).re)/(W m).re:=(div_le_div_iff_of_pos_right hm0).2 he
      _=(M/(W m).re)*(W t).re:=by ring
  have hLim:Tendsto W (𝓝[>] (0:ℝ)) (𝓝 0):=by
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨N,hN⟩:=pow_unbounded_of_one_lt (M/ε) hdR
    let δ:=s/L^N
    have hδ:0<δ:=by dsimp[δ];positivity
    filter_upwards[Ioo_mem_nhdsGT hδ] with t ht
    have htS:t∈Ioo 0 s:=⟨ht.1,ht.2.trans_le (div_le_self hs.1.le (one_le_pow₀ hL.le))⟩
    obtain ⟨n,hnI,hnEq,hn,hn'⟩:=hNear t htS
    have hNt:L^N<s/t:=(lt_div_iff₀ ht.1).2 (by
      have h: t*L^N<s:=(lt_div_iff₀ (pow_pos hL0 _)).1 ht.2
      simpa only[mul_comm] using h)
    have hNn:N≤n:=by
      by_contra! h
      have he:L^(n+1)≤L^N:=pow_le_pow_right₀ hL.le (by omega)
      linarith
    have hDn:(d:ℝ)^N≤(d:ℝ)^n:=pow_le_pow_right₀ hdR.le hNn
    have hBound:=hM (W (L^n*t)) (mem_image_of_mem _ hnI)
    rw[hnEq,norm_mul,norm_pow,Complex.norm_natCast] at hBound
    rw[dist_zero_right]
    by_contra! h
    have hMlt:M<(d:ℝ)^N*ε:=by
      have h1: M<(d:ℝ)^N*ε:=(div_lt_iff₀ hε).1 hN
      exact h1
    exact (not_lt_of_ge hBound) (hMlt.trans_le (mul_le_mul hDn h hε.le (by positivity)))
  refine ⟨u,W,s,M/(W m).re,hu,huP,hs.1,hsR,div_pos hM0 hm0,hWc,?_,hLim,hRatio⟩
  exact fun t ht=>⟨hPos t ht,(hWexp t ht).symm⟩

end GeneralMultibrot.ActualPrimitiveFullInvariantAccess
