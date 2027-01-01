/-
Private GeneralMultibrot research development.
Exact logarithmic orbit of a continuous invariant exterior approach;
the integer deck is constant on the parameter interval. No circular
prime-end limit or choice of a global principal logarithm is assumed.
-/
module
public import GeneralMultibrot.BoundedLocalBranches
public import GeneralMultibrot.TauCeti.Analysis.Convex.SimplyConnected
public import GeneralMultibrot.RepellingAccessAngular
public import GeneralMultibrot.TauCeti.Analysis.Complex.ContinuousLog.Path

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.BoundedLocalBranches
namespace GeneralMultibrot.InvariantAccessLogOrbit
set_option maxHeartbeats 1800000

/-- Normal form of the exact logarithmic orbit on one geometric
sequence. Both the normalized direction w and the fixed unit phase
u are produced from the starting invariant continuous curve. -/
theorem invariant_exterior_log_orbit {d : ℕ} (hd : 2≤d) {L r : ℝ}
    (hL : 1<L) (hr : 0<r) {F : ℝ→ℂ}
    (hF : ContinuousOn F (Ioo 0 r))
    (hNorm : ∀ t∈Ioo 0 r,1<‖F t‖)
    (hEq : ∀ t∈Ioo 0 (r/L),F (L*t)=(F t)^d) :
    ∃ (u w : ℂ) (s : ℝ),‖u‖=1 ∧ u^d=u ∧ 0<w.re ∧ 0<s ∧
      ∀ n : ℕ,F (s/L^n)=Complex.exp ((((1/(d:ℝ))^n:ℝ):ℂ)*w)*u := by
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
  have hWRe : 0<(W s).re := by
    have he := congrArg norm (hExp (hSub hs))
    change ‖Complex.exp (l s)‖=‖F s‖ at he
    rw [norm_exp] at he
    have hlRe := Real.exp_lt_exp.mp (show Real.exp 0<Real.exp ((l s).re) by rw [Real.exp_zero,he];exact hNorm s (hSub hs))
    dsimp [W];rw [hkRe,sub_zero];exact hlRe
  have hseq (n : ℕ) : s/L^n∈Ioo 0 (r/L) := by
    have hLn : 1≤L^n := one_le_pow₀ hL.le
    constructor
    · positivity
    · exact (div_le_self hs.1.le hLn).trans_lt hs.2
  have hScale (n : ℕ) : W (s/L^n)=(((1/(d:ℝ))^n:ℝ):ℂ)*W s := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he := hWstep (s/L^(n+1)) (hseq (n+1))
      have hT : L*(s/L^(n+1))=s/L^n := by rw [pow_succ];field_simp
      rw [hT,ih] at he
      push_cast
      apply mul_left_cancel₀ hdC
      rw [←he]
      push_cast
      rw [pow_succ]
      field_simp [hdC] <;> ring
  refine ⟨u,W s,s,hu,huP,hWRe,hs.1,?_⟩
  intro n
  rw [←hScale n,hWexp _ (hSub (hseq n))]

end GeneralMultibrot.InvariantAccessLogOrbit
