/-
Actual preimage density of polynomial-like little cycles in every
unicritical degree. The quantitative first-exit argument is a
degree-general transfer of pinned Kurik PbG.not_to/dense_pre.
-/
module

public import GeneralMultibrot.LittleCycleNoLimit
public import GeneralMultibrot.LittleReturnGeometry
public import GeneralMultibrot.LittleCycleEstimates

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.LittleCycleNoLimit
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.LittleCycleEstimates
open GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.RigidityNoWandering

namespace GeneralMultibrot.LittleCycleDensity

/-- An orbit of a global filled-set disk avoiding the little cycle
    cannot converge to that cycle: first exit from the genuine marked
    return domain, local proper lifting, omitted-point estimate, and
    finite critical-free back lifting contradict relative shadowing. -/
theorem not_to_littleCycle {d n : ℕ} (hd : 2 ≤ d) (hn : 0 < n) {c z : ℂ}
    (L : LittleReturn d c n) (h0 : (0 : ℂ) ∈ littleFill L)
    (h0i : ∀ i, 0 < i → i < n → ∀ u ∈ littleFill L, (criticalIter d c)^[i] u ≠ 0)
    {r : ℝ} (hr : 0 < r) (hf : ball z r ⊆ filledJuliaSet d c)
    (hav : ∀ k, ∀ w ∈ ball z r, (criticalIter d c)^[k] w ∉ littleCycle L) :
    ¬ Tendsto (fun k => infDist ((criticalIter d c)^[k] z) (littleCycle L)) atTop (nhds 0) := by
  intro hto
  let f := criticalIter d c
  let F := f^[n]
  let K := littleFill L
  let B := littleCycle L
  have hKc : IsCompact K := littleFill_isCompact L
  have hBc : IsCompact B := littleCycle_compact L
  have hBn : B.Nonempty := ⟨0,mem_littleCycle.2 ⟨0,hn,0,h0,rfl⟩⟩
  have hpost : ∀ i, 1 ≤ i → criticalOrbit d c i ∈ B := by
    intro i hi
    exact mem_littleCycle.2 ⟨i%n,Nat.mod_lt _ hn,
      ((criticalIter d c)^[n])^[i/n] 0,
      by intro j; rw [← iterate_add_apply]; exact h0 _,
      by rw [← iterate_mul,← iterate_add_apply,Nat.mod_add_div]; rfl⟩
  obtain ⟨κ,hκ,hsh⟩ := shadow hd hBn hBc.isClosed hpost hr hf hav
  let R := 2+‖c‖
  have hR : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg c]
  have hRz : ∀ j, ‖f^[j] z‖ ≤ R := fun j =>
    (iterate_filled_norm_bound d hd (hf (mem_ball_self hr)) j).trans (by dsimp [R]; linarith)
  have hRb : ∀ b ∈ B, ‖b‖ ≤ R := fun b hb =>
    (filledJuliaSet_subset_closedBall hd c (littleCycle_subset_filled hn L hb) |>
      mem_closedBall_zero_iff.1).trans (by dsimp [R]; linarith)
  -- All nonzero phases are uniformly separated from the critical point.
  obtain ⟨κ1,hκ1,hκ1le,hlow⟩ : ∃ κ1 : ℝ, 0 < κ1 ∧ κ1 ≤ 1 ∧
      ∀ i, 0 < i → i < n → ∀ u ∈ K, 2*κ1 ≤ ‖f^[i] u‖ := by
    let B' : Set ℂ := ⋃ i ∈ Finset.Ioo 0 n, f^[i] '' K
    have hB'c : IsCompact B' :=
      Finset.isCompact_biUnion _ (fun i _ => hKc.image (return_continuous d c i))
    have hB'0 : (0 : ℂ) ∉ B' := by
      intro h
      obtain ⟨i,hi,u,hu,e⟩ := mem_iUnion₂.1 h
      rw [Finset.mem_Ioo] at hi
      exact h0i i hi.1 hi.2 u hu e
    obtain ⟨η,hη,hsub⟩ := Metric.isOpen_iff.1 hB'c.isClosed.isOpen_compl 0 hB'0
    refine ⟨min 1 (η/2),by positivity,min_le_left _ _,?_⟩
    intro i hi hin u hu
    by_contra! h
    apply hsub (mem_ball_zero_iff.2 (h.trans_le ?_)) (mem_iUnion₂.2 ⟨i,Finset.mem_Ioo.2 ⟨hi,hin⟩,u,hu,rfl⟩)
    linarith [min_le_right 1 (η/2)]
  let ell := κ1^(d-1)/6
  have hell : 0 < ell := by dsimp [ell]; positivity
  have hell1 : ell ≤ 1 := by
    dsimp [ell]
    have hh := pow_le_one₀ hκ1.le hκ1le (n := d-1)
    linarith
  let U₁ := L.U ∩ F ⁻¹' L.U
  have hU₁o : IsOpen U₁ := L.Uopen.inter (L.Uopen.preimage (return_continuous d c n))
  have hKU₁ : K ⊆ U₁ := fun u hu => ⟨hu 0,hu 1⟩
  obtain ⟨η,hη,hη1,hη2⟩ : ∃ η : ℝ, 0 < η ∧
      (∀ a ∈ K, ball a η ⊆ U₁) ∧ ∀ a ∈ L.U, ball a η ⊆ L.V := by
    obtain ⟨η1,h1,h2⟩ := hKc.exists_thickening_subset_open hU₁o hKU₁
    obtain ⟨η2,h3,h4⟩ := L.compactClosure.exists_thickening_subset_open L.Vopen L.closureIn
    exact ⟨min η1 η2,lt_min h1 h3,
      fun a ha => ((ball_subset_ball (min_le_left _ _)).trans (ball_subset_thickening ha _)).trans h2,
      fun a ha => ((ball_subset_ball (min_le_right _ _)).trans (ball_subset_thickening (subset_closure ha) _)).trans h4⟩
  let A := ((d:ℝ)*R^(d-1))^n
  have hbase : 1 ≤ (d:ℝ)*R^(d-1) := by
    have hdR : (2:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [one_le_pow₀ hR (n := d-1)]
  have hA1 : 1 ≤ A := one_le_pow₀ hbase
  have hA0 : 0 < A := by linarith
  obtain ⟨ε,hε,hε1,hε2,hε3,hε4⟩ : ∃ ε : ℝ, 0 < ε ∧
      A*ε ≤ κ1 ∧ A*ε < η ∧ ε ≤ η/16 ∧ 16*(ε/η)*A ≤ κ*ell^n := by
    let e := min (min (κ1/A) (η/(16*A))) (κ*ell^n*η/(16*A))
    have he : 0 < e := by dsimp [e]; positivity
    refine ⟨e,he,?_,?_,?_,?_⟩
    · calc
        A*e ≤ A*(κ1/A) := mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) hA0.le
        _ = κ1 := by field_simp
    · calc
        A*e ≤ A*(η/(16*A)) := mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) hA0.le
        _ = η/16 := by field_simp
        _ < η := by linarith
    · refine ((min_le_left _ _).trans (min_le_right _ _)).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<16)]
      nlinarith
    · have he' : e ≤ κ*ell^n*η/(16*A) := min_le_right _ _
      calc 16*(e/η)*A ≤ 16*((κ*ell^n*η/(16*A))/η)*A := by gcongr
           _ = κ*ell^n := by field_simp
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hto.eventually (gt_mem_nhds hε))
  let x := f^[k] z
  have horb : ∀ j, f^[j] x = f^[j+k] z := fun j => by rw [iterate_add_apply]
  have hxR : ∀ j, ‖f^[j] x‖ ≤ R := fun j => by rw [horb]; exact hRz _
  have hxB : ∀ j, f^[j] x ∉ B := fun j => by rw [horb]; exact hav _ z (mem_ball_self hr)
  have hxε : ∀ j, infDist (f^[j] x) B < ε := fun j => by rw [horb]; exact hk _ (by omega)
  obtain ⟨b,hb,hbd⟩ := hBc.exists_infDist_eq_dist hBn x
  have hbR : ∀ j, ‖f^[j] b‖ ≤ R := fun j => hRb _ (littleCycle_forward hn L hb j)
  rw [dist_eq_norm] at hbd
  have hδ : ‖x-b‖ < ε := by rw [← hbd]; exact hxε 0
  -- The nearest phase returns to the first little set through a noncritical prefix.
  obtain ⟨N,hNn,hbN,hNl⟩ : ∃ N ≤ n, f^[N] b ∈ K ∧
      ∀ j < N, 2*κ1 ≤ ‖f^[j] b‖ := by
    obtain ⟨i,hi,u,hu,rfl⟩ := mem_littleCycle.1 hb
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact ⟨0,hn.le,hu,fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · refine ⟨n-i,Nat.sub_le _ _,?_,fun j hj => ?_⟩
      · rw [← iterate_add_apply,Nat.sub_add_cancel hi.le]
        exact littleFill_return_invariant L hu
      · rw [← iterate_add_apply]
        exact hlow _ (by omega) (by omega) u hu
  have hlip : ∀ j ≤ n, ‖f^[j] x-f^[j] b‖ ≤ A*‖x-b‖ := fun j hj =>
    (iter_lip hd c hR hxR hbR j).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hbase hj) (norm_nonneg _))
  have hAε : A*‖x-b‖ ≤ A*ε := mul_le_mul_of_nonneg_left hδ.le hA0.le
  have hxl : ∀ j < N, κ1 ≤ ‖f^[j] x‖ := fun j hj => by
    have h1 := hNl j hj
    have h2 := (hlip j (hj.le.trans hNn)).trans (hAε.trans hε1)
    have h3 := norm_sub_norm_le (f^[j] b) (f^[j] x)
    rw [norm_sub_rev] at h3
    linarith
  let x' := f^[N] x
  let b' := f^[N] b
  have hx'U : x' ∈ U₁ := hη1 b' hbN (by rw [mem_ball,dist_eq_norm]; exact (hlip N hNn).trans_lt (hAε.trans_lt hε2))
  have hit : ∀ j, F^[j] x' = f^[n*j+N] x := fun j => by dsimp [F,x']; rw [← iterate_mul,iterate_add_apply]
  have hx'K : ∀ j, F^[j] x' ∉ K := fun j h => hxB (n*j+N) (by
    rw [← hit]
    exact mem_littleCycle.2 ⟨0,hn,_,h,rfl⟩)
  -- First exit from the genuine return domain and the bounded first image outside it.
  classical
  have hex : ∃ j, F^[j] x' ∉ U₁ := by
    by_contra! h
    exact hx'K 0 (fun j => (h j).1)
  let J := Nat.find hex
  have hJ1 := Nat.find_spec hex
  have hJ2 : ∀ j < J, F^[j] x' ∈ U₁ := fun j hj => not_not.1 (Nat.find_min hex hj)
  let X := F^[J] x'
  have hXU : X ∈ L.U := by
    rcases Nat.eq_zero_or_pos J with h | h
    · change F^[J] x' ∉ U₁ at hJ1
      rw [h] at hJ1
      exact absurd hx'U hJ1
    · have h2 := (hJ2 (J-1) (by omega)).2
      change F (F^[J-1] x') ∈ L.U at h2
      rwa [← iterate_succ_apply' F,show (J-1).succ = J by omega] at h2
  have hηC : (η:ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  have hkb : ∀ t ∈ ball (0:ℂ) 1, X+η*t ∈ ball X η := fun t ht => by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg hη.le]
    exact mul_lt_of_lt_one_right hη (mem_ball_zero_iff.1 ht)
  obtain ⟨G,g1,g2,g3,g4⟩ := lift_return_iterate L h0 (k := fun t => X+η*t)
    (by fun_prop)
    (fun t ht => ⟨hη2 X hXU (hkb t ht),fun h => hJ1 (hη1 _ h (by rw [mem_ball_comm]; exact hkb t ht))⟩)
    J x' (fun j hj => (hJ2 j hj).1) (by simp [X,F,f])
  have hGi : InjOn G (ball 0 1) := fun s hs t ht e => by
    have h1 := g3 s hs
    rw [e,g3 t ht] at h1
    exact (mul_left_cancel₀ hηC (add_left_cancel h1)).symm
  -- A point of the little cycle near the first exit, and a lifted near point.
  obtain ⟨p,hp,hpd⟩ := hBc.exists_infDist_eq_dist hBn X
  have hpX : ‖p-X‖ < ε := by rw [← dist_eq_norm,dist_comm,← hpd,show X = f^[n*J+N] x from hit J]; exact hxε _
  let t := (p-X)/(η:ℂ)
  have htn : ‖t‖ ≤ ε/η := by
    rw [show t = _ from rfl,norm_div,Complex.norm_real,Real.norm_of_nonneg hη.le]
    exact div_le_div_of_nonneg_right hpX.le hη.le
  have hεη : ε/η ≤ 1/16 := by rw [div_le_iff₀ hη]; linarith
  have ht1 : t ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.2 (by linarith)
  have hGt : F^[J] (G t) = p := by rw [g3 t ht1]; dsimp [t]; field_simp; ring
  have hGomit : ∀ s ∈ ball (0:ℂ) 1, G s ≠ b' := fun s hs he => (g2 hs).2 (he.symm ▸ hbN)
  have hGmotion := omitted_relative_motion g1 hGi hGomit (htn.trans hεη)
  rw [g4] at hGmotion
  have hGclose : ‖G t-x'‖ ≤ 16*(ε/η)*‖x'-b'‖ := by
    calc ‖G t-x'‖ ≤ 16*‖x'-b'‖*‖t‖ := hGmotion
         _ ≤ 16*‖x'-b'‖*(ε/η) := mul_le_mul_of_nonneg_left htn (by positivity)
         _ = _ := by ring
  -- Back through the finite noncritical prefix; its explicit degree factor is ell.
  obtain ⟨w,w1,w2⟩ := back_near hd c hκ1 (G t) N x hxl
  refine hsh k (n*J+N) w ?_ ?_
  · have h1 : ‖w-x‖*ell^n ≤ κ*‖x-b‖*ell^n := by
      calc ‖w-x‖*ell^n ≤ ‖w-x‖*ell^N :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hell.le hell1 hNn) (norm_nonneg _)
           _ ≤ 16*(ε/η)*‖x'-b'‖ := w2.trans hGclose
           _ ≤ 16*(ε/η)*(A*‖x-b‖) := mul_le_mul_of_nonneg_left (hlip N hNn) (by positivity)
           _ = (16*(ε/η)*A)*‖x-b‖ := by ring
           _ ≤ κ*ell^n*‖x-b‖ := mul_le_mul_of_nonneg_right hε4 (norm_nonneg _)
           _ = _ := by ring
    rw [show f^[k] z = x from rfl,hbd]
    exact le_of_mul_le_mul_right h1 (by positivity)
  · rw [iterate_add_apply,w1,iterate_mul]
    rwa [hGt]

/-- Genuine density of preimages of a marked compact little cycle in the
    entire filled Julia set, not merely the Julia boundary. The actual
    noncritical phases and complement connectedness are geometric
    hypotheses of the marked polynomial-like little cycle. -/
theorem dense_preimages_littleCycle {d n : ℕ} (hd : 2 ≤ d) (hn : 0 < n) {c : ℂ}
    (L : LittleReturn d c n) (h0 : (0 : ℂ) ∈ littleFill L)
    (h0i : ∀ i, 0 < i → i < n → ∀ u ∈ littleFill L, (criticalIter d c)^[i] u ≠ 0)
    (hconn : IsPreconnected (littleCycle L)ᶜ)
    {O : Set ℂ} (hO : IsOpen O) (hOne : O.Nonempty) (hOK : O ⊆ filledJuliaSet d c) :
    ∃ w ∈ O, ∃ k, (criticalIter d c)^[k] w ∈ littleCycle L := by
  by_contra! hav
  obtain ⟨z,hz⟩ := hOne
  obtain ⟨r,hr,hrO⟩ := Metric.isOpen_iff.1 hO z hz
  have hf := hrO.trans hOK
  have hav' : ∀ k, ∀ w ∈ ball z r, (criticalIter d c)^[k] w ∉ littleCycle L :=
    fun k w hw => hav w (hrO hw) k
  apply not_to_littleCycle hd hn L h0 h0i hr hf hav'
  by_contra hto
  rw [Metric.tendsto_atTop] at hto
  push Not at hto
  obtain ⟨ε,hε,h1⟩ := hto
  let R := 1+‖c‖
  let B := littleCycle L
  have hR := iterate_filled_norm_bound d hd (hf (mem_ball_self hr))
  have hC : IsCompact (closedBall (0:ℂ) R ∩ {x | ε ≤ infDist x B}) :=
    (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const (continuous_infDist_pt _))
  obtain ⟨x,hx,hcl⟩ := hC.exists_mapClusterPt_of_frequently (l := atTop)
      (f := fun k => (criticalIter d c)^[k] z) (by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k,hk,h2⟩ := h1 N
    rw [dist_zero_right,Real.norm_of_nonneg infDist_nonneg] at h2
    exact ⟨k,hk,mem_closedBall_zero_iff.2 (hR k),h2⟩)
  have hpost : ∀ i, 1 ≤ i → criticalOrbit d c i ∈ littleCycle L := by
    intro i hi
    exact littleCycle_forward hn L (mem_littleCycle.2 ⟨0,hn,0,h0,rfl⟩) i
  refine no_limit_outside_postcritical hd (littleCycle_compact L) hconn hpost hr hf ?_ hcl
  intro hxB
  have h2 : ε ≤ infDist x B := hx.2
  rw [infDist_zero_of_mem hxB] at h2
  linarith

/-- Actual inverse images of the filled-set interior are invariant under
    every iterate, not merely under the critical orbit. -/
theorem iterate_interior_iff {d : ℕ} (hd : 2 ≤ d) (c : ℂ) (n : ℕ) (z : ℂ) :
    (criticalIter d c)^[n] z ∈ interior (filledJuliaSet d c) ↔
      z ∈ interior (filledJuliaSet d c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    change (criticalIter d c)^[n] z ∈ (criticalIter d c) ⁻¹' interior (filledJuliaSet d c) ↔ _
    rw [preimage_interior_filled hd c,ih]

/-- A true deep marked sequence of arbitrarily high little-return periods.
    These are explicit geometric conditions on actual restrictions of the
    original polynomial, not an assumption of no interior, density or
    rigidity. -/
def DeepLittleReturns (d : ℕ) (c : ℂ) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, 0 < n ∧ ∃ L : LittleReturn d c n,
    (0 : ℂ) ∈ littleFill L ∧
    (∀ i, 0 < i → i < n → ∀ u ∈ littleFill L, (criticalIter d c)^[i] u ≠ 0) ∧
    IsPreconnected (littleCycle L)ᶜ ∧
    (∀ i j : ℕ, i < n → j < n → i ≠ j →
      (((criticalIter d c)^[i] '' littleFill L) ∩
        ((criticalIter d c)^[j] '' littleFill L)).Finite)

/-- For true deep marked little returns, the actual filled Julia set has
    empty interior in every degree. Proof: actual boundary no-wandering,
    actual little-cycle density and actual Fatou capture force a nonempty
    open Fatou component into two distinct little phases of arbitrarily
    high period, contradicting finite intersection. -/
theorem deep_little_returns_no_interior {d : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (hc : c ∈ frontier (multibrotSet d)) (hDeep : DeepLittleReturns d c) :
    interior (filledJuliaSet d c) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨i,j,hij,hEq⟩ := actual_fatou_component_eventually_periodic hd hc hz
  let f := criticalIter d c
  let W := fatouComponent d c (f^[i] z)
  have hi : f^[i] z ∈ interior (filledJuliaSet d c) := iterate_interior_filled hd hz i
  obtain ⟨n,hnN,hn,L,h0,h0i,hconn,hMeet⟩ := hDeep (j+1)
  have hWopen : IsOpen W := fatouComponent_isOpen d c _
  have hWne : W.Nonempty := ⟨f^[i] z,mem_connectedComponentIn hi⟩
  have hWK : W ⊆ filledJuliaSet d c := (connectedComponentIn_subset _ _).trans interior_subset
  obtain ⟨w,hw,k,hkw⟩ := dense_preimages_littleCycle hd hn L h0 h0i hconn hWopen hWne hWK
  obtain ⟨a,ha,u,hu,e⟩ := mem_littleCycle.1 hkw
  have huint : u ∈ interior (filledJuliaSet d c) := (iterate_interior_iff hd c a u).1
    (by rw [e]; exact iterate_interior_filled hd (connectedComponentIn_subset _ _ hw) k)
  have hki : f^[k] (f^[i] z) ∈ interior (filledJuliaSet d c) := iterate_interior_filled hd hi k
  have e1 : f^[k] '' W = f^[a] '' fatouComponent d c u := by
    rw [iterate_image_fatouComponent hd hi k,iterate_image_fatouComponent hd huint a,e]
    have hm : f^[k] w ∈ fatouComponent d c (f^[k] (f^[i] z)) := by
      rw [← iterate_image_fatouComponent hd hi k]
      exact mem_image_of_mem _ hw
    exact connectedComponentIn_eq hm
  let p := j-i
  have hWper : f^[p] '' W = W := by
    rw [iterate_image_fatouComponent hd hi p,← iterate_add_apply]
    change fatouComponent d c (f^[p+i] z) = _
    rw [show p+i = j by dsimp [p]; omega]
    exact hEq.symm
  have e2 : f^[p] '' (f^[k] '' W) = f^[k] '' W := by
    rw [← image_comp,← iterate_add,add_comm,iterate_add,image_comp,hWper]
  have hsub1 : f^[k] '' W ⊆ f^[a] '' littleFill L := by
    rw [e1]
    exact image_mono (fatouComponent_subset_littleFill hd L hu huint)
  have hsub2 : f^[k] '' W ⊆ f^[(p+a)%n] '' littleFill L := by
    rw [← e2]
    rintro y ⟨u',hu',rfl⟩
    obtain ⟨v,hv,rfl⟩ := hsub1 hu'
    rw [← iterate_add_apply]
    exact littleCycle_residue hn L hv (p+a)
  have hneq : a ≠ (p+a)%n := by
    intro he
    have hM : 0+a ≡ p+a [MOD n] := by
      change (0+a)%n = (p+a)%n
      rw [zero_add,Nat.mod_eq_of_lt ha,← he]
    have hdvd := Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_right_cancel' a hM).symm
    have hle := Nat.le_of_dvd (by dsimp [p]; omega : 0 < p) hdvd
    dsimp [p] at hle
    omega
  have hFin := hMeet a ((p+a)%n) ha (Nat.mod_lt _ hn) hneq
  have hsubset : f^[k] '' W ⊆ (f^[a] '' littleFill L) ∩ (f^[(p+a)%n] '' littleFill L) :=
    fun v hv => ⟨hsub1 hv,hsub2 hv⟩
  have hkopen : IsOpen (f^[k] '' W) := by
    rw [iterate_image_fatouComponent hd hi k]
    exact fatouComponent_isOpen d c _
  have hkne : (f^[k] '' W).Nonempty := hWne.image _
  obtain ⟨v,hv⟩ := hkne
  exact (infinite_of_mem_nhds _ (hkopen.mem_nhds hv)) (hFin.subset hsubset)

/-- The deep geometric PL census discharges the empty-interior premise of
    actual exterior comparison rigidity. All analytic components of this
    theorem are kernel-checked. What remains geometric is the existence
    and marking of the actual little returns and uniform finite QC
    comparison maps. -/
theorem deep_boundary_rigidity_from_comparisons {d : ℕ} (hd : 2 ≤ d)
    {c c' : ℂ} (hc : c ∈ frontier (multibrotSet d)) (hc' : c' ∈ multibrotSet d)
    (hDeep : DeepLittleReturns d c)
    {A : ℕ → ℂ → ℂ} {τ : ℕ → ℝ} {K : ℝ}
    (hQC : ∀ n, NoWanderingDomains.IsQCGeometric (A n) K)
    (hcut : ∀ n z, τ n < greenPotential d c z →
      A n z = GeneralMultibrot.ActualDynamicalBoettcher.globalChi d hd c'
        (GeneralMultibrot.ActualDynamicalBoettcher.globalPhi d hd c z))
    (hτ : Tendsto τ atTop (nhds 0)) : c = c' := by
  obtain ⟨hi,hh,hn,hcB⟩ := GeneralMultibrot.RigidityExteriorNormalization.actual_exterior_conjugacy
    d hd ((isClosed_multibrotSet d).frontier_subset hc) hc'
  exact GeneralMultibrot.RigidityCompactness.boundary_rigidity_from_finite_comparisons
    d hd hc (deep_little_returns_no_interior hd hc hDeep) hQC hi hh hn hcB hcut hτ

end GeneralMultibrot.LittleCycleDensity
