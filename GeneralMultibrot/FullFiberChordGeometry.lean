/-
Elementary disk chord separation with endpoints in the genuine
dense root-of-unity directions. This is the disk geometry for
ordinary interior-component separation lines.
-/
module
public import GeneralMultibrot.ActualCoLandingPeriod
public import Mathlib.Analysis.Convex.StrictConvexSpace

@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open scoped ComplexConjugate
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCoLandingPeriod

namespace GeneralMultibrot.FullFiberChordGeometry
set_option maxHeartbeats 3000000

/-- Signed real-linear side coordinate of an oriented physical chord. -/
def chordSide (u v w : ℂ) : ℝ := (conj (v-u)*(w-u)).im

theorem chordSide_continuous (u v : ℂ) : Continuous (chordSide u v) := by
  unfold chordSide
  fun_prop

private theorem unit_rotation_chordSide {e : ℂ} (he : ‖e‖=1)
    (u v w : ℂ) : chordSide (e*u) (e*v) (e*w)=chordSide u v w := by
  have he1 : conj e*e=1 := by
    rw [mul_comm,Complex.mul_conj',he]
    simp
  unfold chordSide
  rw [←mul_sub,←mul_sub,map_mul]
  congr 1
  calc
    conj e*conj (v-u)*(e*(w-u))=(conj e*e)*(conj (v-u)*(w-u)) := by ring
    _=conj (v-u)*(w-u) := by rw [he1,one_mul]

/-- Two distinct points of the closed disk are strictly on opposite
sides of some straight boundary-to-boundary chord. -/
theorem exists_chord_strict_opposite {x y : ℂ}
    (hx : x∈closedBall 0 1) (hy : y∈closedBall 0 1) (hne : x≠y) :
    ∃ u v : ℂ, ‖u‖=1 ∧ ‖v‖=1 ∧
      chordSide u v x<0 ∧ 0<chordSide u v y := by
  let D := y-x
  have hD : D≠0 := sub_ne_zero.2 hne.symm
  let e : ℂ := D/(‖D‖:ℝ)
  have hDN : 0<‖D‖ := norm_pos_iff.2 hD
  have he : ‖e‖=1 := by
    dsimp [e]
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hDN.le,div_self hDN.ne']
  have he1 : conj e*e=1 := by
    rw [mul_comm,Complex.mul_conj',he]
    simp
  have hDrep : e*(‖D‖:ℝ)=D :=
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hDN.ne')
  let x' := conj e*x
  let y' := conj e*y
  have hx' : ‖x'‖≤1 := by
    simpa [x',norm_mul,he] using mem_closedBall_zero_iff.1 hx
  have hy' : ‖y'‖≤1 := by
    simpa [y',norm_mul,he] using mem_closedBall_zero_iff.1 hy
  have hDiff : y'-x'=(‖D‖:ℝ) := by
    calc
      y'-x'=conj e*D := by simp only [y',x',D,mul_sub]
      _=conj e*(e*(‖D‖:ℝ)) := congrArg (fun w : ℂ => conj e*w) hDrep.symm
      _=(‖D‖:ℝ) := by rw [←mul_assoc,he1,one_mul]
  have hRe : x'.re<y'.re := by
    have h := congrArg Complex.re hDiff
    simp only [Complex.sub_re,Complex.ofReal_re] at h
    linarith
  have hxR : -1≤x'.re := by
    have h := abs_le.1 (abs_re_le_norm x')
    linarith
  have hyR : y'.re≤1 := (re_le_norm y').trans hy'
  let m := (x'.re+y'.re)/2
  have hm0 : -1<m := by dsimp [m];linarith
  have hm1 : m<1 := by dsimp [m];linarith
  let k := Real.sqrt (1-m^2)
  have hk0 : 0<k := Real.sqrt_pos.2 (by nlinarith)
  have hk : k^2=1-m^2 := Real.sq_sqrt (by nlinarith)
  let u₀ : ℂ := ⟨m,k⟩
  let v₀ : ℂ := ⟨m,-k⟩
  have hu₀ : ‖u₀‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
    rw [←normSq_eq_norm_sq]
    change m*m+k*k=1^2
    nlinarith [hk]
  have hv₀ : ‖v₀‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
    rw [←normSq_eq_norm_sq]
    change m*m+(-k)*(-k)=1^2
    nlinarith [hk]
  have hSide (w : ℂ) : chordSide u₀ v₀ w=2*k*(w.re-m) := by
    simp only [chordSide,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Complex.sub_re,Complex.sub_im,u₀,v₀]
    ring
  have hxS : chordSide u₀ v₀ x'<0 := by
    rw [hSide]
    apply mul_neg_of_pos_of_neg (by positivity)
    dsimp [m]
    linarith
  have hyS : 0<chordSide u₀ v₀ y' := by
    rw [hSide]
    apply mul_pos (by positivity)
    dsimp [m]
    linarith
  have hxE : e*x'=x := by
    dsimp [x']
    rw [←mul_assoc,mul_comm e (conj e),he1,one_mul]
  have hyE : e*y'=y := by
    dsimp [y']
    rw [←mul_assoc,mul_comm e (conj e),he1,one_mul]
  refine ⟨e*u₀,e*v₀,by simp [norm_mul,he,hu₀],by simp [norm_mul,he,hv₀],?_,?_⟩
  · rw [←hxE,unit_rotation_chordSide he]
    exact hxS
  · rw [←hyE,unit_rotation_chordSide he]
    exact hyS

/-- Elementary d-adic phase density. This is the same phase
approximation used in the actual closed-multiplier-boundary proof. -/
private lemma dense_phase_roots_in_interval {d:ℕ}(hd:2≤d)
    {P Q:ℝ}(hPQ:P<Q):∃m:ℕ,∃s∈Ioo P Q,(phaseAngle s)^(d^m)=1:=by
  have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  obtain ⟨m,hm⟩:=((tendsto_pow_atTop_atTop_of_one_lt hdR).eventually_gt_atTop (1/(Q-P))).exists
  let D:ℝ:=(d:ℝ)^m
  have hD:0<D:=by dsimp[D];positivity
  have hGap:1<D*(Q-P):=by
    rw[←div_lt_iff₀ (sub_pos.mpr hPQ)]
    simpa[D] using hm
  let j:ℤ:=⌊D*P⌋+1
  let s:ℝ:=(j:ℝ)/D
  have hA:D*P<(j:ℝ):=by dsimp[j];push_cast;exact Int.lt_floor_add_one _
  have hB:(j:ℝ)≤D*P+1:=by
    dsimp[j];push_cast
    linarith[Int.floor_le (D*P)]
  have hs:s∈Ioo P Q:=by
    constructor
    · exact (lt_div_iff₀ hD).2 (by linarith)
    · exact (div_lt_iff₀ hD).2 (by nlinarith)
  refine ⟨m,s,hs,?_⟩
  rw[←phaseAngle_pow]
  have he:(d:ℝ)^m*s=(j:ℝ):=by
    change D*((j:ℝ)/D)=_
    field_simp [hD.ne']
  rw[show ((d^m:ℕ):ℝ)*s=(j:ℝ) by push_cast;exact he]
  rw [show (j:ℝ)=0+(j:ℝ) by simp,phaseAngle_add_int]
  simp [phaseAngle]

/-- Every neighborhood of a unit direction contains an actual
d-adic root of unity. -/
theorem exists_dadic_phase_in_nhds {d : ℕ} (hd : 2≤d)
    {u : ℂ} (hu : ‖u‖=1) {O : Set ℂ} (hO : O∈𝓝 u) :
    ∃ v∈O,‖v‖=1 ∧ ∃ m:ℕ,v^(d^m)=1 := by
  obtain ⟨θ,hθ⟩ := exists_real_angle hu
  have hPhase : Continuous phaseAngle := by unfold phaseAngle;fun_prop
  have h : phaseAngle ⁻¹' O∈𝓝 θ := (hPhase.continuousAt (x:=θ)).preimage_mem_nhds
    (hθ.symm ▸ hO)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.1 h
  obtain ⟨m,s,hs,hroot⟩ := dense_phase_roots_in_interval hd
    (P:=θ-ε) (Q:=θ+ε) (by linarith)
  have hsB : s∈ball θ ε := by rw [mem_ball,Real.dist_eq,abs_lt];constructor <;> linarith [hs.1,hs.2]
  exact ⟨phaseAngle s,hsub hsB,norm_phaseAngle s,m,hroot⟩

/-- The separating straight chord may have both endpoint directions
d-adic, because strict signs are stable under perturbation. -/
theorem exists_dadic_chord_strict_opposite {d : ℕ} (hd : 2≤d)
    {x y : ℂ} (hx : x∈closedBall 0 1) (hy : y∈closedBall 0 1) (hne : x≠y) :
    ∃ u v : ℂ, ‖u‖=1 ∧ ‖v‖=1 ∧
      (∃ m:ℕ,u^(d^m)=1) ∧ (∃ n:ℕ,v^(d^n)=1) ∧
      chordSide u v x<0 ∧ 0<chordSide u v y := by
  obtain ⟨u,v,hu,hv,hxS,hyS⟩ := exists_chord_strict_opposite hx hy hne
  have hCu (w : ℂ) : Continuous (fun a=>chordSide a v w) := by unfold chordSide;fun_prop
  have hCv (a w : ℂ) : Continuous (fun b=>chordSide a b w) := by unfold chordSide;fun_prop
  let O : Set ℂ := {a | chordSide a v x<0 ∧ 0<chordSide a v y}
  have hO : O∈𝓝 u := ((isOpen_lt (hCu x) continuous_const).inter
    (isOpen_lt continuous_const (hCu y))).mem_nhds ⟨hxS,hyS⟩
  obtain ⟨u',hu'O,hu',hm⟩ := exists_dadic_phase_in_nhds hd hu hO
  let P : Set ℂ := {b | chordSide u' b x<0 ∧ 0<chordSide u' b y}
  have hP : P∈𝓝 v := ((isOpen_lt (hCv u' x) continuous_const).inter
    (isOpen_lt continuous_const (hCv u' y))).mem_nhds hu'O
  obtain ⟨v',hv'P,hv',hn⟩ := exists_dadic_phase_in_nhds hd hv hP
  exact ⟨u',v',hu',hv',hm,hn,hv'P.1,hv'P.2⟩

/-- The side coordinate vanishes precisely on the straight chord
inside the unit disk. Strict convexity excludes extending beyond
either unit endpoint while staying in the disk. -/
theorem chordSide_zero_iff_segment {u v w : ℂ}
    (hu : ‖u‖=1) (hv : ‖v‖=1) (hne : u≠v)
    (hw : w∈closedBall 0 1) :
    chordSide u v w=0 ↔ w∈segment ℝ u v := by
  have hD : v-u≠0 := sub_ne_zero.2 hne.symm
  have hDpos : 0<‖v-u‖ := norm_pos_iff.2 hD
  have huB : u∈closedBall 0 1 := mem_closedBall_zero_iff.2 hu.le
  have hvB : v∈closedBall 0 1 := mem_closedBall_zero_iff.2 hv.le
  constructor
  · intro hZero
    let q : ℂ := (w-u)/(v-u)
    let t := q.re
    have hMul : (v-u)*q=w-u := by
      dsimp [q]
      rw [mul_comm,div_mul_cancel₀ _ hD]
    have hVal : chordSide u v w=‖v-u‖^2*q.im := by
      unfold chordSide
      rw [←hMul,←mul_assoc,mul_comm (conj (v-u)) (v-u),Complex.mul_conj',←Complex.ofReal_pow]
      simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,add_zero]
    rw [hVal,mul_eq_zero] at hZero
    have hqi : q.im=0 := hZero.resolve_left (pow_ne_zero _ hDpos.ne')
    have hq : (t:ℂ)=q := Complex.ext (by simp [t]) (by simp [hqi])
    have hParam : w=(1-t)•u+t•v := by
      rw [←hq] at hMul
      simp only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
      linear_combination -hMul
    have ht0 : 0≤t := by
      by_contra! ht
      have hwv : w≠v := by
        intro he
        have h' : q=1 := by dsimp [q];rw [he,div_self hD]
        have ht' : t=1 := by simp [t,h']
        linarith
      have hpos : 0<1-t := by linarith
      have hCoeff : 1/(1-t)+(-t)/(1-t)=1 := by field_simp <;> ring
      have hIn := combo_mem_ball_of_ne hw hvB hwv (div_pos one_pos hpos)
        (div_pos (neg_pos.2 ht) hpos) hCoeff
      have he : (1/(1-t):ℝ)•w+((-t)/(1-t):ℝ)•v=u := by
        rw [hParam,smul_add,smul_smul,smul_smul,add_assoc,←add_smul]
        have h1 : 1/(1-t)*(1-t)=1 := by field_simp
        have h2 : 1/(1-t)*t+(-t)/(1-t)=0 := by ring
        rw [h1,h2,one_smul,zero_smul,add_zero]
      rw [he,mem_ball_zero_iff,hu] at hIn
      exact (lt_irrefl _) hIn
    have ht1 : t≤1 := by
      by_contra! ht
      have hwu : w≠u := by
        intro he
        have h' : q=0 := by dsimp [q];rw [he,sub_self,zero_div]
        have ht' : t=0 := by simp [t,h']
        linarith
      have hpos : 0<t := by linarith
      have hCoeff : (t-1)/t+1/t=1 := by field_simp <;> ring
      have hIn := combo_mem_ball_of_ne huB hw hwu.symm
        (div_pos (sub_pos.2 ht) hpos) (div_pos one_pos hpos) hCoeff
      have he : ((t-1)/t:ℝ)•u+(1/t:ℝ)•w=v := by
        rw [hParam,smul_add,smul_smul,smul_smul,←add_assoc,←add_smul]
        have h1 : (t-1)/t+1/t*(1-t)=0 := by field_simp <;> ring
        have h2 : 1/t*t=1 := by field_simp
        rw [h1,h2,zero_smul,one_smul,zero_add]
      rw [he,mem_ball_zero_iff,hv] at hIn
      exact (lt_irrefl _) hIn
    rw [segment_eq_image]
    exact ⟨t,⟨ht0,ht1⟩,hParam.symm⟩
  · rw [segment_eq_image]
    rintro ⟨t,ht,rfl⟩
    have he : (1-t)•u+t•v-u=(t:ℂ)*(v-u) := by simp [Complex.real_smul];ring
    unfold chordSide
    rw [he,←mul_assoc,mul_comm (conj (v-u)) (t:ℂ),mul_assoc,
      mul_comm (conj (v-u)) (v-u),Complex.mul_conj',←Complex.ofReal_pow]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,add_zero]

end GeneralMultibrot.FullFiberChordGeometry
