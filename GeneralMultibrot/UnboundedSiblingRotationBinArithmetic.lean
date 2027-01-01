/- Classification of the positive one-step rotation in one
actual fixed-angle bin of degree-d circle multiplication. -/
module
public import GeneralMultibrot.ActualCoLandingPeriod
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedSiblingRotationBinArithmetic
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
set_option maxHeartbeats 2000000

/-- Sorted q-orbit in a single fixed-angle bin with positive cyclic
shift exactly one. No arbitrary orbit of degree d is assumed to
have this form; both bin and permutation conditions are explicit. -/
theorem positive_rotation_single_bin {d q:ℕ} (hd:2≤d) (hq:2≤q) (j:ℕ) (hj:j<d-1)
    (θ:ℕ→ℝ)
    (hBin:∀ i<q,θ i∈Ioo ((j:ℝ)/((d:ℝ)-1)) (((j:ℝ)+1)/((d:ℝ)-1)))
    (hInc:∀ i, i+1<q→θ i<θ (i+1))
    (hTurn:∀ i<q,phaseAngle ((d:ℝ)*θ i)=phaseAngle (θ ((i+1)%q))) :
    ∀ i<q,θ i=(j:ℝ)/((d:ℝ)-1)+(d:ℝ)^i/((d:ℝ)^q-1) := by
  let a:ℝ:=(j:ℝ)/((d:ℝ)-1)
  let y:ℕ→ℝ:=fun i=>θ i-a
  have hdR:(1:ℝ)<d:=by exact_mod_cast (show 1<d by omega)
  have hd2:(2:ℝ)≤d:=by exact_mod_cast hd
  have hd1:0<(d:ℝ)-1:=sub_pos.2 hdR
  have hd0:0<(d:ℝ):=zero_lt_one.trans hdR
  have haFix:(d:ℝ)*a=a+j:=by dsimp [a];field_simp;ring
  have hY (i:ℕ) (hi:i<q):0<y i ∧ y i<1/((d:ℝ)-1):=by
    have h:=hBin i hi
    have hl:0<θ i-a:=sub_pos.2 h.1
    refine ⟨hl,?_⟩
    dsimp [y]
    have he:((j:ℝ)+1)/((d:ℝ)-1)=a+1/((d:ℝ)-1):=by unfold a;ring
    rw [he] at h
    linarith [h.2]
  have hWrap (i:ℕ) (hi:i<q):∃ k:ℤ,(d:ℝ)*y i=y ((i+1)%q)+k:=by
    obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 (hTurn i hi)
    refine ⟨k-(j:ℤ),?_⟩
    dsimp [y]
    push_cast
    linarith [haFix,hk]
  have hStep (i:ℕ) (hi:i+1<q):y (i+1)=d*y i:=by
    obtain ⟨k,hk⟩:=hWrap i (by omega)
    rw [Nat.mod_eq_of_lt hi] at hk
    have hI:=hInc i hi
    have hYi:=hY i (by omega)
    have hYj:=hY (i+1) hi
    have hYinc:y i<y (i+1):=by dsimp [y];linarith
    have hLow:(-1:ℝ)<k:=by
      have hDY:0<(d:ℝ)*y i:=mul_pos hd0 hYi.1
      have hY1:y (i+1)<1:=hYj.2.trans_le ((div_le_one hd1).2 (by linarith))
      linarith
    have hHigh:(k:ℝ)<1:=by
      have hDY:(d:ℝ)*y i-1<y i:=by
        have h:= (lt_div_iff₀ hd1).1 hYi.2
        linarith
      linarith
    have hL':(-1:ℤ)<k:=by exact_mod_cast hLow
    have hH':k<1:=by exact_mod_cast hHigh
    have hk0:k=0:=by omega
    rw [hk0,Int.cast_zero,add_zero] at hk
    exact hk.symm
  have hGeom(i:ℕ)(hi:i<q):y i=(d:ℝ)^i*y 0:=by
    induction i with
    | zero=>simp
    | succ i ih=>rw [hStep i hi,ih (by omega),pow_succ];ring
  obtain ⟨k,hk⟩:=hWrap (q-1) (by omega)
  rw [show q-1+1=q by omega,Nat.mod_self] at hk
  have hLast:=hY (q-1) (by omega)
  have hFirst:=hY 0 (by omega)
  have hLastGt:y 0<y (q-1):=by rw [hGeom (q-1) (by omega)];exact lt_mul_of_one_lt_left hFirst.1 (one_lt_pow₀ hdR (show q-1 ≠ 0 by omega))
  have hk0:(0:ℝ)<k:=by
    have hDY:y (q-1)<(d:ℝ)*y (q-1):=lt_mul_of_one_lt_left hLast.1 hdR
    linarith
  have hk2:(k:ℝ)<2:=by
    have h1:(d:ℝ)*y (q-1)<2:=by
      calc _<(d:ℝ)*(1/((d:ℝ)-1)):=mul_lt_mul_of_pos_left hLast.2 hd0
           _≤2:=by rw [mul_one_div];exact (div_le_iff₀ hd1).2 (by linarith [hd2])
    linarith
  have hk0':(0:ℤ)<k:=by exact_mod_cast hk0
  have hk2':k<2:=by exact_mod_cast hk2
  have hk1:k=1:=by omega
  rw [hk1,Int.cast_one,hGeom (q-1) (by omega)] at hk
  have he:(d:ℝ)*((d:ℝ)^(q-1)*y 0)=(d:ℝ)^q*y 0:=by calc
    _=(d:ℝ)^(q-1+1)*y 0:=by rw [pow_succ];ring
    _=_:=by rw [show q-1+1=q by omega]
  rw [he] at hk
  have hP:0<(d:ℝ)^q-1:=sub_pos.2 (one_lt_pow₀ hdR (by omega))
  have hY0:y 0=1/((d:ℝ)^q-1):=(eq_div_iff hP.ne').2 (by linarith)
  intro i hi
  have h:=hGeom i hi
  rw [hY0] at h
  dsimp [y,a] at h
  rw [mul_one_div] at h
  linarith

end GeneralMultibrot.UnboundedSiblingRotationBinArithmetic
