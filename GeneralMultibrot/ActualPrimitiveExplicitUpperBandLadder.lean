/- A finite ascending band ladder from any given small output to
ANY prescribed larger output T below the available actual Green height.
Each step increases output by at most 3/2 (valid for every d≥2),
moves both upper cutoff endpoints upward, and retains exact overlap
max(c_j,c_{j+1})/d<e_j. The lower cutoff may be shared from the
original small projection. SOURCE ONLY. -/
module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public meta import Lean.Elab.Tactic.NormCast
@[expose] public section
noncomputable section
open Set
namespace GeneralMultibrot.ActualPrimitiveExplicitUpperBandLadder
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem actual_explicit_upper_band_ladder
    {d:ℕ}(hd:2≤d){a e₀ h₀ b₀ c₀ T ξ:ℝ}
    (he₀:0<e₀)(heh:e₀<h₀)(hhb:h₀<b₀)(hbc:b₀<c₀)
    (hcξ:c₀<ξ)(hce:c₀/(d:ℝ)<e₀)(ha:a<c₀/(d:ℝ))
    (heT:e₀<T)(hTξ:T<ξ):
    ∃N:ℕ,∃e h b c:ℕ→ℝ,
      e 0=e₀∧h 0=h₀∧b 0=b₀∧c 0=c₀∧e N=T∧
      (∀j≤N,0<e j∧e j<h j∧h j<b j∧b j<c j∧c j<ξ∧a<c j/(d:ℝ)∧c j/(d:ℝ)<e j)∧
      ∀j<N,e j<e (j+1)∧b j<b (j+1)∧c j<c (j+1)∧
        max (c j) (c (j+1))/(d:ℝ)<e j∧e j<min (b j) (b (j+1)):=by
  let k:ℝ:=3/2
  have hk:1<k:=by norm_num[k]
  have hk0:0<k:=zero_lt_one.trans hk
  have hdR:2≤(d:ℝ):=by exact_mod_cast hd
  have hd0:0<(d:ℝ):=by linarith
  have hkd:k<(d:ℝ):=by dsimp[k];linarith
  obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt (T/e₀) hk
  have hExists:∃n:ℕ,T≤k^n*e₀:=⟨n,((div_lt_iff₀ he₀).1 hn).le⟩
  let N:=Nat.find hExists
  have hN:T≤k^N*e₀:=Nat.find_spec hExists
  let e(j:ℕ):ℝ:=min T (k^j*e₀)
  have hE0:e 0=e₀:=by simp[e,min_eq_right heT.le]
  have hEN:e N=T:=min_eq_left hN
  have hEP(j:ℕ):0<e j:=lt_min (he₀.trans heT) (mul_pos (pow_pos hk0 _) he₀)
  have hEξ(j:ℕ):e j<ξ:=(min_le_left _ _).trans_lt hTξ
  have hMono(j:ℕ):e j≤e (j+1):=by
    apply min_le_min_left
    rw[pow_succ]
    have hP:0<k^j*e₀:=mul_pos (pow_pos hk0 _) he₀
    calc k^j*e₀≤(k^j*e₀)*k:=le_mul_of_one_le_right hP.le hk.le
      _=k^j*k*e₀:=by ring
  have hStep(j:ℕ):e (j+1)≤k*e j:=by
    by_cases hj:T≤k^j*e₀
    · rw[show e j=T from min_eq_left hj]
      exact (min_le_left _ _).trans (le_mul_of_one_le_left (he₀.trans heT).le hk.le)
    · rw[show e j=k^j*e₀ from min_eq_right (le_of_not_ge hj)]
      exact (min_le_right _ _).trans_eq (by rw[pow_succ];ring)
  have hStrict(j:ℕ)(hj:j<N):e j<e (j+1):=by
    have hPre:k^j*e₀<T:=lt_of_not_ge (Nat.find_min hExists hj)
    rw[show e j=k^j*e₀ from min_eq_right hPre.le]
    apply lt_min hPre
    rw[pow_succ]
    have hp:0<k^j*e₀:=mul_pos (pow_pos hk0 _) he₀
    calc k^j*e₀<(k^j*e₀)*k:=lt_mul_of_one_lt_right hp hk
      _=k^j*k*e₀:=by ring
  let upper(j:ℕ):ℝ:=min ξ ((d:ℝ)*e j)
  have hUpper(j:ℕ):e (j+1)<upper j:=lt_min (hEξ (j+1))
    ((hStep j).trans_lt (mul_lt_mul_of_pos_right hkd (hEP j)))
  let bands:ℕ→ℝ×ℝ×ℝ:=Nat.rec (h₀,b₀,c₀) (fun j prev=>
    let h':ℝ:=(e (j+1)+upper j)/2
    let b':ℝ:=(max h' prev.2.2+upper j)/2
    let c':ℝ:=(b'+upper j)/2
    (h',b',c'))
  let h(j:ℕ):ℝ:=(bands j).1
  let b(j:ℕ):ℝ:=(bands j).2.1
  let c(j:ℕ):ℝ:=(bands j).2.2
  have hBuild(j:ℕ)(hcj:c j<ξ)(hcd:c j<(d:ℝ)*e j):
      e (j+1)<h (j+1)∧h (j+1)<b (j+1)∧b (j+1)<c (j+1)∧
      c j<b (j+1)∧c (j+1)<upper j:=by
    have hcU:c j<upper j:=lt_min hcj hcd
    have hH:e (j+1)<h (j+1):=by
      change e (j+1)<(e (j+1)+upper j)/2
      linarith[hUpper j]
    have hHU:h (j+1)<upper j:=by
      change (e (j+1)+upper j)/2<upper j
      linarith[hUpper j]
    have hMax:max (h (j+1)) (c j)<upper j:=max_lt hHU hcU
    have hB:b (j+1)=(max (h (j+1)) (c j)+upper j)/2:=rfl
    have hC:c (j+1)=(b (j+1)+upper j)/2:=rfl
    have hbMax:max (h (j+1)) (c j)<b (j+1):=by rw[hB];linarith
    have hbU:b (j+1)<upper j:=by rw[hB];linarith
    exact ⟨hH,(le_max_left _ _).trans_lt hbMax,by rw[hC];linarith,
      (le_max_right _ _).trans_lt hbMax,by rw[hC];linarith⟩
  have hAll(j:ℕ):e j<h j∧h j<b j∧b j<c j∧c j<ξ∧c j<(d:ℝ)*e j∧c₀≤c j:=by
    induction j with
    |zero=>
      exact ⟨by change e 0<h₀;rw[hE0];exact heh,hhb,hbc,hcξ,
        by change c₀<(d:ℝ)*e 0;rw[hE0];exact (div_lt_iff₀' hd0).1 hce,le_rfl⟩
    |succ j ih=>
      obtain ⟨hH,hB,hC,hGrow,hUp⟩:=hBuild j ih.2.2.2.1 ih.2.2.2.2.1
      have hcξ':c (j+1)<ξ:=hUp.trans_le (min_le_left _ _)
      have hcd':c (j+1)<(d:ℝ)*e (j+1):=(hUp.trans_le (min_le_right _ _)).trans_le
        (mul_le_mul_of_nonneg_left (hMono j) hd0.le)
      exact ⟨hH,hB,hC,hcξ',hcd',ih.2.2.2.2.2.trans (hGrow.trans hC).le⟩
  refine ⟨N,e,h,b,c,hE0,rfl,rfl,rfl,hEN,?_,?_⟩
  · intro j hj
    obtain ⟨hH,hB,hC,hCξ,hCd,hC0⟩:=hAll j
    exact ⟨hEP j,hH,hB,hC,hCξ,ha.trans_le (div_le_div_of_nonneg_right hC0 hd0.le),
      (div_lt_iff₀' hd0).2 hCd⟩
  · intro j hj
    obtain ⟨hH,hB,hC,hGrow,hUp⟩:=hBuild j (hAll j).2.2.2.1 (hAll j).2.2.2.2.1
    have hCd:c (j+1)<(d:ℝ)*e j:=hUp.trans_le (min_le_right _ _)
    have hCd₀:c j<(d:ℝ)*e j:=(hAll j).2.2.2.2.1
    exact ⟨hStrict j hj,((hAll j).2.2.1).trans hGrow,hGrow.trans hC,
      (div_lt_iff₀' hd0).2 (max_lt hCd₀ hCd),
      lt_min ((hAll j).1.trans (hAll j).2.1) ((hStrict j hj).trans (hH.trans hB))⟩
end GeneralMultibrot.ActualPrimitiveExplicitUpperBandLadder
