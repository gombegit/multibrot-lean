/- Actual based inverse configuration for the arbitrary-degree
moving satellite. Every complementary inverse is constructed from
genuine polynomial roots and universal covers; no symbolic branch. -/
module
public import GeneralMultibrot.UnboundedMotionLiftCompare
public import GeneralMultibrot.UnboundedActualBufferedInverse
public import GeneralMultibrot.UnboundedMovingDiskCalc
public import GeneralMultibrot.UnboundedCenterGeometry
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedMotionLiftCompare
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedPunctureCharts
open GeneralMultibrot.UnboundedActualTailRootHolo GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.UnboundedMotionDisplaceAux
namespace GeneralMultibrot.UnboundedMovingActualConf
set_option maxHeartbeats 2800000

structure InvLift (d:ℕ)(c:ℂ)(P Q:ℂ→ℂ)(m:ℕ)(r:ℝ)(I:ℂ→ℂ):Prop where
  diff:DifferentiableOn ℂ I (ball 0 r)
  maps:MapsTo I (ball 0 r) (ball 0 1)
  zero:I 0=0
  eq:∀u∈ball (0:ℂ) r,(criticalIter d c)^[m] (Q (I u))=P u

lemma InvLift.mono {d m:ℕ}{c:ℂ}{P Q I:ℂ→ℂ}{r s:ℝ}(h:InvLift d c P Q m r I)(hs:s≤r):InvLift d c P Q m s I:=
  ⟨h.diff.mono (ball_subset_ball hs),h.maps.mono_left (ball_subset_ball hs),h.zero,fun u hu=>h.eq u (ball_subset_ball hs hu)⟩

/-- Actual configuration with all buffered critical prefix avoidance
specified at every periodic based vertex. -/
structure Conf (d k nm:ℕ)(c:ℂ)(W:Set ℂ)(a:ℤ→ℂ)(π:ℤ→ℂ→ℂ)(ε:ℝ):Prop where
  deg_pos:0<d
  two_le:2≤k
  nm_pos:0<nm
  W_open:IsOpen Wᶜ
  a_dyn:∀i,criticalIter d c (a i)=a (i+1)
  W_dyn:∀z∈W,criticalIter d c z∈W
  π_per:∀i,π (i+nm)=π i
  based:∀i,Based Wᶜ (a i) (π i)
  ε_pos:0<ε
  ε_le:ε≤1/32
  avoid:∀i,∀u∈ball (0:ℂ) (1-ε),∀ (l:ℕ),1≤l → l≤k*nm → π i u≠criticalOrbit d c l

namespace Conf
variable {d k nm:ℕ}{c:ℂ}{W:Set ℂ}{a:ℤ→ℂ}{π:ℤ→ℂ→ℂ}{ε:ℝ}
    (T:Conf d k nm c W a π ε)
include T

lemma n_pos:0<k*nm:=Nat.mul_pos (by have :=T.two_le;omega) T.nm_pos
lemma a_iter (i:ℤ)(j:ℕ):(criticalIter d c)^[j] (a i)=a (i+j):=by
  induction j with
  |zero=>simp
  |succ j ih=>rw [iterate_succ_apply',ih,T.a_dyn];push_cast;rw [add_assoc]
lemma W_iter {z:ℂ}(hz:z∈W)(j:ℕ):(criticalIter d c)^[j] z∈W:=
  (show MapsTo (criticalIter d c) W W from fun z hz=>T.W_dyn z hz).iterate j hz
lemma π_congr {i j:ℤ}(h:(nm:ℤ)∣j-i):π j=π i:=by
  obtain ⟨m,hm⟩:=h
  have key:∀(m i:ℤ),π (i+m*nm)=π i:=by
    intro m
    induction m using Int.induction_on with
    |zero=>simp
    |succ m ih=>intro i;rw [←ih i,←T.π_per (i+m*nm)];ring_nf
    |pred m ih=>intro i;rw [←ih i,←T.π_per (i+(-(m:ℤ)-1)*nm)];ring_nf
  rw [show j=i+m*nm by rw [mul_comm];omega,key]
lemma sub_D:ball (0:ℂ) (1-ε)⊆ball 0 1:=ball_subset_ball (by linarith [T.ε_pos])

theorem exists_inv (i:ℤ){j:ℕ}(hj:j≤k*nm):∃I,InvLift d c (π i) (π (i-j)) j (1-ε) I:=by
  have hρ:0<1-ε:=by linarith [T.ε_le]
  have hTarget:∀u∈ball (0:ℂ) (1-ε),π i u∉criticalValueSet d c j:=by
    intro u hu
    exact not_mem_criticalValueSet_iff.2 fun l hl hlj=>T.avoid i u hu l hl (hlj.trans hj)
  have hBase:(criticalIter d c)^[j] (π (i-j) 0)=π i 0:=by
    rw [(T.based _).zero,(T.based i).zero,T.a_iter,sub_add_cancel]
  obtain ⟨R,hRd,hR0,hRe⟩:=actual_holomorphic_iterate_root_convex T.deg_pos j isOpen_ball
    (convex_ball _ _) (differentiableOn_const c) ((T.based i).univ.diff.mono T.sub_D)
    hTarget (mem_ball_self hρ) hBase
  have hRm:MapsTo R (ball 0 (1-ε)) Wᶜ:=by
    intro u hu hRW
    have hh:π i u∈W:=(hRe u hu) ▸ T.W_iter hRW j
    exact (T.based i).univ.maps (T.sub_D hu) hh
  let B:=(T.based (i-j)).univ
  obtain ⟨J,hJc,hJm,hJe,hJ0⟩:=B.lift_convex T.W_open isOpen_ball (convex_ball _ _) hRd hRm
    (mem_ball_self hρ) (by simp:‖(0:ℂ)‖<1) hR0.symm
  have hJmap:MapsTo J (ball 0 (1-ε)) (ball 0 1):=fun u hu=>mem_ball_zero_iff.2 (hJm u hu)
  have hJd:DifferentiableOn ℂ J (ball 0 (1-ε)):=
    differentiableOn_of_lift isOpen_ball hRd hJc hJe
      (fun u hu=>⟨_,B.deriv_ne _ (hJmap hu),(B.diff.analyticAt (isOpen_ball.mem_nhds (hJmap hu))).hasStrictDerivAt⟩)
  exact ⟨J,⟨hJd,hJmap,hJ0,fun u hu=>by rw [hJe u hu,hRe u hu]⟩⟩

theorem inv_uniq {i i':ℤ}{j:ℕ}(hj:j≤k*nm){r:ℝ}(hr:r≤1-ε){I I':ℂ→ℂ}
    (h:InvLift d c (π i) (π i') j r I)(h':InvLift d c (π i) (π i') j r I'):EqOn I I' (ball 0 r):=by
  rcases le_or_gt r 0 with h0|h0
  · rw [ball_eq_empty.2 h0];exact fun x hx=>hx.elim
  let B:=(T.based i').univ
  have hS:IsPreconnected (ball (0:ℂ) r):=(convex_ball _ _).isPreconnected
  have hP1:=B.diff.continuousOn.comp h.diff.continuousOn h.maps
  have hP2:=B.diff.continuousOn.comp h'.diff.continuousOn h'.maps
  have hEq:=moving_iterate_roots_eqOn T.deg_pos j (c:=fun _=>c) (g:=π i) hS continuousOn_const
    hP1 hP2 h.eq h'.eq (fun u hu=>not_mem_criticalValueSet_iff.2 fun l hl hlj=>
      T.avoid i u (ball_subset_ball hr hu) l hl (hlj.trans hj))
    (mem_ball_self h0) (by rw [Function.comp_apply,Function.comp_apply,h.zero,h'.zero])
  exact lift_eq hS h.diff.continuousOn h'.diff.continuousOn
    (fun u hu=>B.inj_near (mem_ball_zero_iff.1 (h.maps hu))) hEq
    (mem_ball_self h0) (by rw [h.zero,h'.zero])

omit T in
lemma comp {π₁ π₂ π₃ I I':ℂ→ℂ}{j j':ℕ}{r r':ℝ}
    (h:InvLift d c π₁ π₂ j r I)(h':InvLift d c π₂ π₃ j' r' I')
    (hm:MapsTo I (ball 0 r) (ball 0 r')):InvLift d c π₁ π₃ (j+j') r (fun u=>I' (I u)) :=
  ⟨h'.diff.comp h.diff hm,fun u hu=>h'.maps (hm hu),by rw [h.zero,h'.zero],
    fun u hu=>by rw [iterate_add_apply,h'.eq _ (hm hu),h.eq u hu]⟩
omit T in
lemma inv_zero (P:ℂ→ℂ){r:ℝ}(hr:r≤1):InvLift d c P P 0 r id:=
  ⟨differentiableOn_id,fun u hu=>ball_subset_ball hr hu,rfl,fun _ _=>rfl⟩

lemma inv_le {π₁ π₂ I:ℂ→ℂ}{j:ℕ}(h:InvLift d c π₁ π₂ j (1-ε) I){u:ℂ}(hu:u∈ball (0:ℂ) (1-ε)):
    ‖I u‖≤(1+2*ε)*‖u‖:=GeneralMultibrot.UnboundedTransport122Inverse.truncated_inverse_norm T.ε_pos T.ε_le h.diff h.maps h.zero hu

lemma inv_deriv {i i':ℤ}{j:ℕ}{I:ℂ→ℂ}(h:InvLift d c (π i) (π i') j (1-ε) I)(hii:π i'=π i):
    deriv I 0=(deriv (criticalIter d c)^[j] (a i'))⁻¹:=by
  let B:=T.based i'
  have h0:(0:ℂ)∈ball (0:ℂ) (1-ε):=mem_ball_self (by linarith [T.ε_le])
  have hB0:HasDerivAt (π i') (deriv (π i') 0) 0:=(B.diff.differentiableAt (isOpen_ball.mem_nhds zero_D)).hasDerivAt
  have e1:HasDerivAt I (deriv I 0) 0:=(h.diff.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have e2:HasDerivAt (π i') (deriv (π i') 0) (I 0):=by rw [h.zero];exact hB0
  have e3:HasDerivAt (criticalIter d c)^[j] (deriv (criticalIter d c)^[j] (a i')) (π i' (I 0)):=by
    rw [h.zero,B.zero];exact (differentiable_iterate d c j _).hasDerivAt
  have e4:HasDerivAt (π i') (deriv (criticalIter d c)^[j] (a i')*(deriv (π i') 0*deriv I 0)) 0:=by
    refine (e3.comp 0 (e2.comp 0 e1)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds h0] with u hu
    have he:=h.eq u hu
    rw [hii] at he ⊢
    exact he.symm
  have e5:=e4.unique hB0
  have e6:=B.univ.deriv_ne 0 zero_D
  have e7:deriv (criticalIter d c)^[j] (a i')*deriv I 0=1:=by
    apply mul_right_cancel₀ e6;linear_combination e5
  exact eq_inv_of_mul_eq_one_right e7

/-- **Lemma 6.6 applies** at every vertex -/
lemma data {A Cξ L : ℝ} {ζ : ℂ} (hA : 1 ≤ A) (hε : ε = A / k) (hL : Real.log (10 * k) ≤ L) (hζ : IsPrimitiveRoot ζ k)
    (hm : ∀ i, ‖(deriv (criticalIter d c)^[nm] (a i))⁻¹ - ζ‖ ≤ Cξ / k ^ 2) (i : ℤ) {I : ℂ → ℂ}
    (hI : InvLift d c (π i) (π i) (k * nm) (1 - ε) I) (hn : ∀ u ∈ ball (0 : ℂ) (1 - ε), ‖I u - u‖ ≤ ε) :
    ∃ J : ℕ → ℂ → ℂ, GeneralMultibrot.UnboundedMovingDiskCalc.Data k A Cξ L ζ J ∧ (∀ m ≤ k, InvLift d c (π i) (π i) (m * nm) (1 - ε) (J m)) ∧
      ∀ u ∈ ball (0 : ℂ) (1 - ε), J k u = I u := by
  have h1 := T.ε_pos; have h2 := T.ε_le
  have hex : ∀ m : ℕ, ∃ J, m ≤ k → (InvLift d c (π i) (π i) (m * nm) (1 - ε) J ∧ (m = 0 → J = id)) := fun m => by
    by_cases hmk : m ≤ k
    · rcases Nat.eq_zero_or_pos m with rfl | hm0
      · exact ⟨id, fun _ => ⟨by rw [zero_mul]; exact inv_zero _ (by linarith), fun _ => rfl⟩⟩
      · obtain ⟨J, hJ⟩ := T.exists_inv i (j := m * nm) (Nat.mul_le_mul_right _ hmk)
        rw [T.π_congr (j := i - (m * nm : ℕ)) (i := i) ⟨-m, by push_cast; ring⟩] at hJ
        exact ⟨J, fun _ => ⟨hJ, fun h => by omega⟩⟩
    · exact ⟨id, fun h => absurd h hmk⟩
  choose J hJ using hex
  have hJI := T.inv_uniq le_rfl le_rfl (hJ k le_rfl).1 hI
  have hd := T.inv_deriv (hJ 1 (by have := T.two_le; omega)).1 rfl
  rw [one_mul] at hd
  refine ⟨J, ⟨T.two_le, hA, hε ▸ h2, hL, hζ, fun u => by rw [(hJ 0 (Nat.zero_le _)).2 rfl]; rfl, fun m hm => hε ▸ (hJ m hm).1.diff,
    fun m hm => hε ▸ (hJ m hm).1.maps, fun m hm => (hJ m hm).1.zero, fun m m' hmm => ?_, fun u hu => ?_, ?_⟩,
    fun m hm => (hJ m hm).1, hJI⟩
  · have a1 := (hJ m (by omega)).1
    have a2 := (hJ m' (by omega)).1
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 - ε) := mem_ball_self (by linarith)
    have hc : ContinuousAt (J m') 0 := a2.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds h0)
    have h3 := hc.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [a2.zero]; exact h0))
    obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.1 h3
    have a3 := comp (a2.mono (min_le_right ρ (1 - ε))) a1 fun u hu => hρs (ball_subset_ball (min_le_left _ _) hu)
    rw [show m' * nm + m * nm = (m + m') * nm by ring] at a3
    filter_upwards [ball_mem_nhds (0 : ℂ) (lt_min hρ (by linarith : 0 < 1 - ε))] with u hu
    exact T.inv_uniq (Nat.mul_le_mul_right _ hmm) (min_le_right _ _) a3 ((hJ _ hmm).1.mono (min_le_right _ _)) hu
  · rw [← hε] at hu ⊢; rw [hJI hu]; exact hn u hu
  · rw [hd]; exact hm i


/-- the inverse lift `I = I_n` is close to the identity, the last clause in the definition of a scale -/
def Near (d k nm : ℕ) (c : ℂ) (π : ℤ → ℂ → ℂ) (ε : ℝ) : Prop := ∀ i, ∃ I, InvLift d c (π i) (π i) (k * nm) (1 - ε) I ∧
  ∀ u ∈ ball (0 : ℂ) (1 - ε), ‖I u - u‖ ≤ ε

omit T in
/-- **The net**, proof of [Jas26b, Lemma 7.2]: the images of one point of a circle `|u| = 1 - b` under the inverse lifts `I_j`,
`0 ≤ j < n`, come within distance `1` of every point of these circles at all vertices. The constants depend only on `Cξ`. -/
theorem net {Cξ : ℝ} (hC : 1 ≤ Cξ) : ∃ c₀ K : ℝ, 0 < c₀ ∧ 1 ≤ K ∧ ∀ (d k nm : ℕ) (c : ℂ) (W : Set ℂ) (a : ℤ → ℂ)
    (π : ℤ → ℂ → ℂ) (ε A L : ℝ) (ζ : ℂ), Conf d k nm c W a π ε → 1 ≤ A → ε = A / k → Real.log (10 * k) ≤ L →
    IsPrimitiveRoot ζ k → (∀ i, ‖(deriv (criticalIter d c)^[nm] (a i))⁻¹ - ζ‖ ≤ Cξ / k ^ 2) → Near d k nm c π ε → ε * L ≤ c₀ →
    ∀ b : ℝ, K * (ε * L) ≤ b → b ≤ 1 / 2 → ∀ (i i' : ℤ) (u w : ℂ), ‖u‖ = 1 - b → ‖w‖ = 1 - b →
      ∃ j < k * nm, (nm : ℤ) ∣ i' - (i - j) ∧ ∀ I, InvLift d c (π i) (π (i - j)) j (1 - ε) I → dD (I u) w ≤ 1 := by
  obtain ⟨c₆, C₆, hc₆, -, hC₆, H⟩ := GeneralMultibrot.UnboundedMovingDiskCalc.lemma_6_6 hC
  refine ⟨c₆, 4 * (C₆ + 16), hc₆, by linarith, ?_⟩
  intro d k nm c W a π ε A L ζ T hA hεA hL hζ hm hnear hεL b hb hb2 i i' u w hu hw
  have h1 := T.ε_pos; have h2 := T.ε_le
  have hpi := Real.pi_lt_d2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by have := T.two_le; omega : 0 < k)
  have hkε : 1 / (k : ℝ) ≤ ε := by rw [hεA]; gcongr
  -- the order that reaches the vertex `i'`
  have hnm : (0 : ℤ) < nm := by exact_mod_cast T.nm_pos
  obtain ⟨a₀, ha₀⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (i - i') hnm.ne')
  have ha₀' : a₀ < nm := by have := Int.emod_lt_of_pos (i - i') hnm; rw [ha₀] at this; exact_mod_cast this
  have ha₀d : (nm : ℤ) ∣ i' - (i - a₀) := by
    have h3 := Int.emod_add_mul_ediv (i - i') nm
    exact ⟨-((i - i') / nm), by rw [← ha₀]; linear_combination h3⟩
  have hkpos : 0 < k := by have := T.two_le; omega
  have ha₀n : a₀ ≤ k * nm := ha₀'.le.trans (Nat.le_mul_of_pos_left _ hkpos)
  obtain ⟨Ia, hIa⟩ := T.exists_inv i ha₀n
  obtain ⟨Ib, hIb⟩ := T.exists_inv (i - a₀) (j := k * nm - a₀) (by omega)
  obtain ⟨In, hIn, hInn⟩ := hnear i
  obtain ⟨I₁, hI₁, hI₁n⟩ := hnear (i - a₀)
  obtain ⟨J, D, hJ, hJk⟩ := T.data hA hεA hL hζ hm (i - a₀) hI₁ hI₁n
  have hL1 := D.one_le_L
  have hε1 : ε ≤ ε * L := le_mul_of_one_le_right h1.le hL1
  have hbε : (C₆ + 16) * (ε * L) ≤ b / 4 := by linarith
  have hC6ε : 0 < C₆ * (ε * L) := by positivity
  have hb16 : 16 * ε ≤ b / 4 := by nlinarith
  have hsub : ball (0 : ℂ) (1 - 4 * ε) ⊆ ball 0 (1 - ε) := ball_subset_ball (by linarith)
  have hu4 : u ∈ ball (0 : ℂ) (1 - 4 * ε) := by rw [mem_ball_zero_iff, hu]; linarith
  have hIam : MapsTo Ia (ball 0 (1 - 4 * ε)) (ball 0 (1 - ε)) := fun v hv => by
    have h3 := T.inv_le hIa (hsub hv)
    rw [mem_ball_zero_iff] at hv ⊢
    nlinarith [norm_nonneg v]
  -- the modulus of `Ia u`
  set v := Ia u with hv
  have hv1 : ‖v‖ ≤ 1 - b + 2 * ε := by
    have h3 := T.inv_le hIa (hsub hu4); rw [hu] at h3; rw [hv]; nlinarith
  have hv2 : 1 - b - 3 * ε ≤ ‖v‖ := by
    have e1 : π (i - a₀ - (k * nm - a₀ : ℕ)) = π i := T.π_congr ⟨-k, by push_cast [ha₀n]; ring⟩
    have e2 := comp (hIa.mono (by linarith : 1 - 4 * ε ≤ 1 - ε)) hIb hIam
    rw [e1, show a₀ + (k * nm - a₀) = k * nm by omega] at e2
    have e3 : Ib v = In u := T.inv_uniq le_rfl (by linarith) e2 (hIn.mono (by linarith)) hu4
    have e4 := T.inv_le hIb (hIam hu4)
    rw [← hv, e3] at e4
    have e5 := hInn u (hsub hu4)
    have e6 := norm_sub_norm_le u (In u)
    rw [norm_sub_rev, hu] at e6
    by_contra! hcon
    nlinarith [norm_nonneg v]
  -- the rotation
  have hb1 : (0 : ℝ) < 1 - b := by linarith
  set w₀ : ℂ := ((‖v‖ / (1 - b) : ℝ) : ℂ) * w with hw₀
  have hw₀n : ‖w₀‖ = ‖v‖ := by
    rw [hw₀, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), hw, div_mul_cancel₀ _ hb1.ne']
  have hww : ‖w - w₀‖ ≤ 3 * ε := by
    have e1 : w - w₀ = ((1 - ‖v‖ / (1 - b) : ℝ) : ℂ) * w := by rw [hw₀]; push_cast; ring
    have e2 : (1 - ‖v‖ / (1 - b)) * (1 - b) = 1 - b - ‖v‖ := by rw [sub_mul, div_mul_cancel₀ _ hb1.ne']; ring
    have e3 : |1 - b| = 1 - b := abs_of_pos hb1
    rw [e1, norm_mul, norm_real, hw, Real.norm_eq_abs, ← e3, ← abs_mul, e3, e2, abs_le]
    constructor <;> linarith
  obtain ⟨m₀, hm₀⟩ := GeneralMultibrot.UnboundedMovingDiskCalc.Data.exists_root T.two_le hζ hw₀n (by linarith)
  set m := m₀ % k with hmdef
  have hmk : m < k := Nat.mod_lt _ hkpos
  have hζm : ζ ^ m₀ = ζ ^ m := by
    conv_lhs => rw [← Nat.mod_add_div m₀ k, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  rw [hζm] at hm₀
  have hrot := (H k A L ζ J D (by rw [← hεA]; exact hεL) v (by rw [← hεA]; linarith)).1 m hmk.le
  rw [← hεA] at hrot
  refine ⟨a₀ + m * nm, ?_, ?_, fun I hI => ?_⟩
  · calc a₀ + m * nm < nm + m * nm := by omega
      _ = (m + 1) * nm := by ring
      _ ≤ k * nm := Nat.mul_le_mul_right _ hmk
  · obtain ⟨q, hq⟩ := ha₀d
    exact ⟨q + m, by push_cast; linear_combination hq⟩
  · have hjn : a₀ + m * nm ≤ k * nm := by
      calc a₀ + m * nm ≤ nm + m * nm := by omega
        _ = (m + 1) * nm := by ring
        _ ≤ k * nm := Nat.mul_le_mul_right _ hmk
    have e1 : π (i - (a₀ + m * nm : ℕ)) = π (i - a₀) := T.π_congr ⟨-m, by push_cast; ring⟩
    rw [e1] at hI
    have e2 := comp (hIa.mono (by linarith : 1 - 4 * ε ≤ 1 - ε)) (hJ m hmk.le) hIam
    have e3 : I u = J m v := T.inv_uniq hjn (by linarith) (hI.mono (by linarith)) e2 hu4
    have hdist : ‖J m v - w‖ ≤ 1 / 4 * (1 - ‖w‖) := by
      have e4 : J m v - w = (J m v - ζ ^ m * v) - (w₀ - ζ ^ m * v) - (w - w₀) := by ring
      have e5 : 2 * Real.pi / k ≤ 7 * ε := by
        rw [← mul_one_div]; nlinarith [Real.pi_pos]
      rw [e4, hw]
      calc _ ≤ ‖J m v - ζ ^ m * v‖ + ‖w₀ - ζ ^ m * v‖ + ‖w - w₀‖ :=
            (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
        _ ≤ C₆ * (ε * L) + 7 * ε + 3 * ε := by linarith
        _ ≤ _ := by nlinarith
    rw [e3]
    have hJD := (hJ m hmk.le).maps (hIam hu4)
    exact dD_of_near (mem_D.1 hJD) (by rw [hw]; linarith) le_rfl hdist


end Conf
end GeneralMultibrot.UnboundedMovingActualConf
