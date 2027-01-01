/-
General-degree local inverse normal-family propagation, giving the
no-limit-outside-postcritical-set step of the pinned PbG argument.
It avoids a universal uniformization of the complement: nonconstant
inverse limits propagate through intersecting ordinary disks.
-/
module

public import GeneralMultibrot.LittleCycleDynamics

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.RayNormalFamily
open GeneralMultibrot.LittleCycleDynamics

namespace GeneralMultibrot.LittleCycleNoLimit

/-- Actual inverse branch anchored at any point in an open convex
    critical-value-avoiding set. -/
theorem inverse_on_convex {d : ℕ} (hd : 2 ≤ d) (c : ℂ) (n : ℕ)
    {U : Set ℂ} (hU : IsOpen U) (hconv : Convex ℝ U)
    {a z : ℂ} (ha : a ∈ U)
    (hroot : (criticalIter d c)^[n] z = a)
    (havoid : U ⊆ (criticalValueSet d c n)ᶜ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧
      (∀ w ∈ U, (criticalIter d c)^[n] (G w) = w) ∧ G a = z := by
  let p : ℝ × ℂ → ℂ := fun x => (1-x.1) • a + x.1 • x.2
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hpm : MapsTo p (Icc 0 1 ×ˢ U) U := by
    rintro ⟨t,w⟩ ⟨ht,hw⟩
    exact hconv ha hw (by linarith [ht.2]) ht.1 (by ring)
  obtain ⟨L,hLc,hL,hL0⟩ := lift_moving_parameter_iterate (by omega : 0 < d) n
    (A := U) (c := fun _ => c) continuousOn_const hp.continuousOn
    (fun x hx => havoid (hpm hx))
    (r₀ := fun _ => z) continuousOn_const (fun w hw => by simpa [p] using hroot)
  let G : ℂ → ℂ := fun w => L (1,w)
  have hGc : ContinuousOn G U :=
    hLc.comp (continuous_const.prodMk continuous_id).continuousOn (fun w hw => ⟨by simp,hw⟩)
  have hG : ∀ w ∈ U, (criticalIter d c)^[n] (G w) = w := by
    intro w hw
    simpa [G,p] using hL (1,w) ⟨by simp,hw⟩
  have hGa : G a = z := by
    have huniq := moving_iterate_roots_eqOn (by omega : 0 < d) n
      (convex_Icc (0:ℝ) 1).isPreconnected
      (c := fun _ => c) (g := fun _ => a) (r := fun t => L (t,a)) (r' := fun _ => z)
      continuousOn_const
      (hLc.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht,ha⟩))
      continuousOn_const
      (fun t ht => by
        have he := hL (t,a) ⟨ht,ha⟩
        change _ = (1-t) • a+t • a at he
        simpa only [← add_smul,sub_add_cancel,one_smul] using he)
      (fun _ _ => hroot) (fun _ _ => havoid ha)
      (y := 0) (by simp) (hL0 a ha)
    exact huniq (show (1:ℝ) ∈ Icc 0 1 by simp)
  refine ⟨G,?_,hG,hGa⟩
  intro w hw
  have hdiff := iterate_holo d c n (G w)
  have hne := iterate_deriv_ne_zero hd c n (z := G w) (by rw [hG w hw]; exact havoid hw)
  exact (HasDerivAt.of_local_left_inverse (hGc.continuousAt (hU.mem_nhds hw))
    hdiff.hasDerivAt hne (by filter_upwards [hU.mem_nhds hw] using hG)).differentiableAt.differentiableWithinAt

def NonconstantOn (g : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ¬ ∃ a : ℂ, EqOn g (fun _ => a) U

theorem nonconstant_restrict {g : ℂ → ℂ} {U V : Set ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hg : DifferentiableOn ℂ g U)
    (hnc : NonconstantOn g U) (hV : IsOpen V) (hne : V.Nonempty) (hsub : V ⊆ U) :
    NonconstantOn g V := by
  rintro ⟨a,ha⟩
  obtain ⟨z,hz⟩ := hne
  apply hnc
  exact ⟨a,(hg.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const hUc (hsub hz) (Filter.eventually_of_mem (hV.mem_nhds hz) ha)⟩

/-- Any sequence of actual inverse branches on a fixed disk has a
    holomorphic local-uniform limit along any ultrafilter, by the uniform
    escape-radius bound on every preimage. -/
theorem inverse_montel {d : ℕ} (hd : 2 ≤ d) (c a : ℂ) {r : ℝ} (hr : 0 < r)
    {𝒰 : Ultrafilter ℕ} {G : ℕ → ℂ → ℂ}
    (hG : ∀ᶠ n in 𝒰, DifferentiableOn ℂ (G n) (ball a r) ∧
      ∀ w ∈ ball a r, (criticalIter d c)^[n] (G n w) = w) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball a r) ∧ TendstoLocallyUniformlyOn G g 𝒰 (ball a r) := by
  let R := max (2+‖c‖) (‖a‖+r)
  have hbd : ∀ᶠ n in 𝒰, ∀ w ∈ ball a r, ‖G n w‖ ≤ R := by
    filter_upwards [hG] with n hn w hw
    refine backward_bound hd (le_max_left _ _) (N := n) ?_
    rw [hn.2 w hw]
    have hw' : ‖w-a‖ < r := by rwa [mem_ball,dist_eq_norm] at hw
    calc
      ‖w‖ = ‖(w-a)+a‖ := by congr 1; ring
      _ ≤ ‖w-a‖+‖a‖ := norm_add_le _ _
      _ ≤ ‖a‖+r := by linarith
      _ ≤ R := le_max_right _ _
  refine montel (𝒰 := 𝒰) isOpen_ball (fun w hw => ?_)
  obtain ⟨s,hs,hsub⟩ := Metric.isOpen_iff.mp isOpen_ball w hw
  refine ⟨s,hs,R,?_⟩
  filter_upwards [hG,hbd] with n hn hbn
  exact ⟨hn.1.mono hsub,fun u hu => hbn u (hsub hu)⟩

/-- A nonconstant normal inverse limit exists on an ordinary disk at a
    cluster point outside the compact postcritical set. The actual
    derivative bound on the original filled disk excludes a constant
    limit. -/
theorem inverse_limit_at_cluster {d : ℕ} (hd : 2 ≤ d) {c z x : ℂ}
    {B : Set ℂ} (hB : IsClosed B)
    (h0 : ∀ i, 1 ≤ i → criticalOrbit d c i ∈ B)
    {r : ℝ} (hr : 0 < r) (hf : ball z r ⊆ filledJuliaSet d c)
    (hx : x ∉ B)
    (hcl : MapClusterPt x atTop (fun n : ℕ => (criticalIter d c)^[n] z)) :
    ∃ (𝒰 : Ultrafilter ℕ), (↑𝒰 : Filter ℕ) ≤ atTop ∧
      ∃ s > 0, ball x s ⊆ Bᶜ ∧ ∃ (G : ℕ → ℂ → ℂ) (g : ℂ → ℂ),
        (∀ᶠ n in 𝒰, DifferentiableOn ℂ (G n) (ball x s) ∧
          ∀ w ∈ ball x s, (criticalIter d c)^[n] (G n w) = w) ∧
        DifferentiableOn ℂ g (ball x s) ∧
        TendstoLocallyUniformlyOn G g 𝒰 (ball x s) ∧ NonconstantOn g (ball x s) := by
  classical
  obtain ⟨𝒰,hU,hUx⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  obtain ⟨s,hs,hsub⟩ := Metric.isOpen_iff.mp hB.isOpen_compl x hx
  let xN := fun n : ℕ => (criticalIter d c)^[n] z
  have hevent : ∀ᶠ n in 𝒰, xN n ∈ ball x s := hUx.eventually (ball_mem_nhds x hs)
  have havoid : ∀ n, ball x s ⊆ (criticalValueSet d c n)ᶜ := by
    intro n w hw
    rw [mem_compl_iff,not_mem_criticalValueSet_iff]
    intro j hj hjn he
    exact hsub hw (he.symm ▸ h0 j (by omega))
  have hbr : ∀ n : ℕ, ∃ G : ℂ → ℂ, xN n ∈ ball x s →
      DifferentiableOn ℂ G (ball x s) ∧
      (∀ w ∈ ball x s, (criticalIter d c)^[n] (G w) = w) ∧ G (xN n) = z := by
    intro n
    by_cases hn : xN n ∈ ball x s
    · obtain ⟨G,hG,hG1,hG2⟩ := inverse_on_convex hd c n isOpen_ball (convex_ball _ _) hn rfl (havoid n)
      exact ⟨G,fun _ => ⟨hG,hG1,hG2⟩⟩
    · exact ⟨0,fun h => False.elim (hn h)⟩
  choose G hG using hbr
  have hGe : ∀ᶠ n in 𝒰, DifferentiableOn ℂ (G n) (ball x s) ∧
      (∀ w ∈ ball x s, (criticalIter d c)^[n] (G n w) = w) ∧ G n (xN n) = z :=
    hevent.mono (fun n hn => hG n hn)
  obtain ⟨g,hg,hgl⟩ := inverse_montel hd c x hs (hGe.mono fun n hn => ⟨hn.1,hn.2.1⟩)
  have hD : ∀ n : ℕ, ‖deriv ((criticalIter d c)^[n]) z‖ ≤ (1+‖c‖)/(r/2) := by
    intro n
    apply norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr) (iterate_holo d c n).diffContOnCl
    intro w hw
    exact iterate_filled_norm_bound d hd (hf (sphere_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hr)) hw)) n
  have hDg : deriv g x ≠ 0 := by
    have ht : Tendsto (fun n => deriv (G n) (xN n)) 𝒰 (nhds (deriv g x)) :=
      (hgl.deriv (hGe.mono fun n hn => hn.1) isOpen_ball).tendsto_comp
        ((hg.deriv isOpen_ball).continuousOn x (mem_ball_self hs)) (mem_ball_self hs)
        (tendsto_nhdsWithin_iff.2 ⟨hUx,hevent⟩)
    have hL : 1 ≤ ((1+‖c‖)/(r/2))*‖deriv g x‖ := by
      refine le_of_tendsto_of_tendsto (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) 𝒰 (nhds 1)) (ht.norm.const_mul ((1+‖c‖)/(r/2))) ?_
      filter_upwards [hGe,hevent] with n hn hn'
      have hD1 := ((hn.1.differentiableAt (isOpen_ball.mem_nhds hn')).hasDerivAt)
      have hD2 : HasDerivAt ((criticalIter d c)^[n]) (deriv ((criticalIter d c)^[n]) z) (G n (xN n)) := by
        rw [hn.2.2]
        exact (iterate_holo d c n z).hasDerivAt
      have hcomp := hD2.comp (xN n) hD1
      have heq := hcomp.unique ((hasDerivAt_id (xN n)).congr_of_eventuallyEq
        (by filter_upwards [isOpen_ball.mem_nhds hn'] with w hw using hn.2.1 w hw))
      have heq' := congrArg norm heq
      rw [norm_mul,norm_one] at heq'
      exact heq'.symm.le.trans (mul_le_mul_of_nonneg_right (hD n) (norm_nonneg _))
    intro hz0
    rw [hz0,norm_zero,mul_zero] at hL
    norm_num at hL
  have hnc : NonconstantOn g (ball x s) := by
    rintro ⟨a,ha⟩
    have he : g =ᶠ[nhds x] (fun _ : ℂ => a) := eventually_of_mem (ball_mem_nhds x hs) ha
    exact hDg (by rw [he.deriv_eq]; simp)
  exact ⟨𝒰,hU,s,hs,hsub,G,g,hGe.mono (fun n hn => ⟨hn.1,hn.2.1⟩),hg,hgl,hnc⟩

/-- A nonconstant local normal inverse limit across a connected critical
    value complement extends to a neighborhood of every point, via
    overlapping disks. This replaces a universal disk uniformization. -/
theorem inverse_limit_propagates {d : ℕ} (hd : 2 ≤ d) (c : ℂ) {B : Set ℂ}
    (hB : IsClosed B) (hBc : IsPreconnected Bᶜ)
    (h0 : ∀ i, 1 ≤ i → criticalOrbit d c i ∈ B)
    (𝒰 : Ultrafilter ℕ)
    {x : ℂ} (hx : x ∉ B) {s : ℝ} (hs : 0 < s) (hsub : ball x s ⊆ Bᶜ)
    {G : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hG : ∀ᶠ n in 𝒰, DifferentiableOn ℂ (G n) (ball x s) ∧
      ∀ w ∈ ball x s, (criticalIter d c)^[n] (G n w) = w)
    (hg : DifferentiableOn ℂ g (ball x s)) (hgl : TendstoLocallyUniformlyOn G g 𝒰 (ball x s))
    (hnc : NonconstantOn g (ball x s)) :
    ∀ y ∉ B, ∃ t > 0, ball y t ⊆ Bᶜ ∧ ∃ (H : ℕ → ℂ → ℂ) (h : ℂ → ℂ),
      (∀ᶠ n in 𝒰, DifferentiableOn ℂ (H n) (ball y t) ∧
        ∀ w ∈ ball y t, (criticalIter d c)^[n] (H n w) = w) ∧
      DifferentiableOn ℂ h (ball y t) ∧ TendstoLocallyUniformlyOn H h 𝒰 (ball y t) ∧
      NonconstantOn h (ball y t) := by
  classical
  let Good : Set ℂ := {y | ∃ t > 0, ball y t ⊆ Bᶜ ∧ ∃ (H : ℕ → ℂ → ℂ) (h : ℂ → ℂ),
    (∀ᶠ n in 𝒰, DifferentiableOn ℂ (H n) (ball y t) ∧
      ∀ w ∈ ball y t, (criticalIter d c)^[n] (H n w) = w) ∧
    DifferentiableOn ℂ h (ball y t) ∧ TendstoLocallyUniformlyOn H h 𝒰 (ball y t) ∧
    NonconstantOn h (ball y t)}
  have hxG : x ∈ Good := ⟨s,hs,hsub,G,g,hG,hg,hgl,hnc⟩
  have hGo : IsOpen Good := by
    refine Metric.isOpen_iff.2 (fun y hy => ?_)
    obtain ⟨t,ht,htsub,H,h,hH,hh,hhl,hnch⟩ := hy
    refine ⟨t,ht,?_⟩
    intro w hw
    obtain ⟨u,hu,husub⟩ := Metric.isOpen_iff.mp isOpen_ball w hw
    exact ⟨u,hu,husub.trans htsub,H,h,hH.mono (fun n hn => ⟨hn.1.mono husub,fun a ha => hn.2 a (husub ha)⟩),
      hh.mono husub,hhl.mono husub,nonconstant_restrict isOpen_ball (convex_ball _ _).isPreconnected hh hnch isOpen_ball
        ⟨w,mem_ball_self hu⟩ husub⟩
  have hclosure : closure Good ∩ Bᶜ ⊆ Good := by
    rintro y ⟨hy,hyB⟩
    obtain ⟨t,ht,htsub⟩ := Metric.isOpen_iff.mp hB.isOpen_compl y hyB
    obtain ⟨q,hqt,hqG⟩ := mem_closure_iff_nhds.mp hy (ball y t) (ball_mem_nhds y ht)
    obtain ⟨u,hu,husub,H,h,hH,hh,hhl,hnch⟩ := hqG
    have havoid : ∀ n, ball y t ⊆ (criticalValueSet d c n)ᶜ := by
      intro n w hw
      rw [mem_compl_iff,not_mem_criticalValueSet_iff]
      intro j hj hjn he
      exact htsub hw (he.symm ▸ h0 j (by omega))
    have hbr : ∀ n : ℕ, ∃ J : ℂ → ℂ,
        ((criticalIter d c)^[n] (H n q) = q) →
        DifferentiableOn ℂ J (ball y t) ∧
        (∀ w ∈ ball y t, (criticalIter d c)^[n] (J w) = w) ∧ J q = H n q := by
      intro n
      by_cases hen : (criticalIter d c)^[n] (H n q) = q
      · obtain ⟨J,hJ,hJ1,hJ2⟩ := inverse_on_convex hd c n isOpen_ball (convex_ball _ _) hqt hen (havoid n)
        exact ⟨J,fun _ => ⟨hJ,hJ1,hJ2⟩⟩
      · exact ⟨0,fun h => False.elim (hen h)⟩
    choose J hJ using hbr
    have hJe : ∀ᶠ n in 𝒰, DifferentiableOn ℂ (J n) (ball y t) ∧
        (∀ w ∈ ball y t, (criticalIter d c)^[n] (J n w) = w) ∧ J n q = H n q :=
      hH.mono (fun n hn => hJ n (hn.2 q (mem_ball_self hu)))
    obtain ⟨j,hj,hjl⟩ := inverse_montel hd c y ht (hJe.mono fun n hn => ⟨hn.1,hn.2.1⟩)
    obtain ⟨v,hv,hvsub⟩ := Metric.isOpen_iff.mp (isOpen_ball.inter isOpen_ball)
      q ⟨hqt,mem_ball_self hu⟩
    have hsub1 := hvsub.trans inter_subset_left
    have hsub2 := hvsub.trans inter_subset_right
    have heq : ∀ᶠ n in 𝒰, EqOn (J n) (H n) (ball q v) := by
      filter_upwards [hJe,hH] with n hn hm
      exact moving_iterate_roots_eqOn (by omega : 0 < d) n (convex_ball _ _).isPreconnected
        (c := fun _ => c) (g := id) continuousOn_const
        (hn.1.continuousOn.mono hsub1) (hm.1.continuousOn.mono hsub2)
        (fun w hw => hn.2.1 w (hsub1 hw)) (fun w hw => hm.2 w (hsub2 hw))
        (fun w hw => havoid n (hsub1 hw)) (mem_ball_self hv) hn.2.2
    have hEq : EqOn j h (ball q v) := by
      intro w hw
      exact tendsto_nhds_unique_of_eventuallyEq
        (hjl.tendsto_at (hsub1 hw)) (hhl.tendsto_at (hsub2 hw)) (heq.mono (fun n hn => hn hw))
    have hncj : NonconstantOn j (ball y t) := by
      rintro ⟨a,ha⟩
      have hnc' := nonconstant_restrict isOpen_ball (convex_ball _ _).isPreconnected hh hnch isOpen_ball
        ⟨q,mem_ball_self hv⟩ hsub2
      exact hnc' ⟨a,fun w hw => (hEq hw).symm.trans (ha (hsub1 hw))⟩
    exact ⟨t,ht,htsub,J,j,hJe.mono (fun n hn => ⟨hn.1,hn.2.1⟩),hj,hjl,hncj⟩
  exact fun y hy => hBc.subset_of_closure_inter_subset hGo ⟨x,hx,hxG⟩ hclosure hy

/-- No local inverse family can have a nonconstant normal limit on a disk
    centered sufficiently far outside the escape radius. Overlap of two
    actual inverse levels would force a far point to return inward. -/
theorem impossible_far_inverse_limit {d : ℕ} (hd : 2 ≤ d) (c q : ℂ)
    (hq : 2*(3+‖c‖) < ‖q‖) (𝒰 : Ultrafilter ℕ) (hU : (↑𝒰 : Filter ℕ) ≤ atTop)
    {s : ℝ} (hs : 0 < s) {G : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hG : ∀ᶠ n in 𝒰, DifferentiableOn ℂ (G n) (ball q s) ∧
      ∀ w ∈ ball q s, (criticalIter d c)^[n] (G n w) = w)
    (hg : DifferentiableOn ℂ g (ball q s)) (hgl : TendstoLocallyUniformlyOn G g 𝒰 (ball q s))
    (hnc : NonconstantOn g (ball q s)) : False := by
  let t := min s (‖q‖/4)
  have hqp : 0 < ‖q‖ := by linarith [norm_nonneg c]
  have ht : 0 < t := by dsimp [t]; positivity
  have hsub : ball q t ⊆ ball q s := ball_subset_ball (min_le_left _ _)
  have hfar : ∀ w ∈ ball q t, ‖q‖/2 < ‖w‖ := by
    intro w hw
    rw [mem_ball,dist_eq_norm] at hw
    have h1 := norm_sub_le q w
    have h2 := norm_add_le (q-w) w
    rw [sub_add_cancel] at h2
    rw [norm_sub_rev] at hw
    dsimp [t] at hw
    linarith [min_le_right s (‖q‖/4)]
  have hnc' := nonconstant_restrict isOpen_ball (convex_ball _ _).isPreconnected hg hnc isOpen_ball
    ⟨q,mem_ball_self ht⟩ hsub
  obtain ⟨k,hk,a,ha,he⟩ : ∃ k : ℕ,
      (DifferentiableOn ℂ (G k) (ball q s) ∧ ∀ w ∈ ball q s, (criticalIter d c)^[k] (G k w) = w) ∧
      ∃ a ∈ ball q t, G k a = g q := by
    by_contra! h
    have h' : ∀ᶠ k in 𝒰, DifferentiableOn ℂ (G k) (ball q s) ∧
        ∀ a ∈ ball q t, G k a ≠ g q := hG.mono (fun k hk => ⟨hk.1,h k hk⟩)
    rcases hurwitz_ne isOpen_ball (convex_ball q t).isPreconnected (hgl.mono hsub) (hg.mono hsub)
        (a := fun _ : ℕ => g q) tendsto_const_nhds
        (fun w hw => by
          obtain ⟨v,hv,hvs⟩ := Metric.isOpen_iff.mp isOpen_ball w hw
          exact ⟨v,hv,h'.mono fun k hk => ⟨hk.1.mono (hvs.trans hsub),fun a ha => hk.2 a (hvs ha)⟩⟩)
      with hne | hcst
    · exact hne q (mem_ball_self ht) rfl
    · exact hnc' ⟨g q,hcst⟩
  have hOp : IsOpen (G k '' ball q t) := by
    rcases ((hk.1.mono hsub).analyticOnNhd isOpen_ball).is_constant_or_isOpen
      (convex_ball q t).isPreconnected with h | ho
    · obtain ⟨a,ha⟩ := h
      exfalso
      have h1 : Set.Subsingleton (ball q t) := by
        intro u hu v hv
        rw [← hk.2 u (hsub hu),← hk.2 v (hsub hv),ha u hu,ha v hv]
      exact (infinite_of_mem_nhds _ (ball_mem_nhds q ht)) h1.finite
    · exact ho _ subset_rfl isOpen_ball
  have hmem : g q ∈ G k '' ball q t := ⟨a,ha,he⟩
  have hHit : ∀ᶠ i in 𝒰, G i q ∈ G k '' ball q t :=
    (hgl.tendsto_at (mem_ball_self hs)).eventually (hOp.mem_nhds hmem)
  obtain ⟨i,hi,hiG,hki⟩ := (hHit.and (hG.and (hU (eventually_gt_atTop k)))).exists
  obtain ⟨w,hw,hwEq⟩ := hi
  have heq : (criticalIter d c)^[i-k] w = q := by
    rw [← hk.2 w (hsub hw),← iterate_add_apply,Nat.sub_add_cancel hki.le,hwEq]
    exact hiG.2 q (mem_ball_self hs)
  have hwfar := hfar w hw
  have hR : ‖c‖ ≤ ‖w‖ := by linarith [norm_nonneg c]
  have hw3 : 2+1 ≤ ‖w‖ := by linarith [norm_nonneg c]
  have hh := escape hd (r := 2) (by norm_num) hR hw3 (i-k)
  rw [heq] at hh
  have h2 : (2:ℝ) ≤ 2^(i-k) := by
    calc
      2 = (2:ℝ)^1 := by simp
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hh' := (mul_le_mul_of_nonneg_right h2 (norm_nonneg w)).trans hh
  linarith

/-- Actual orbit of a disk in the filled set has no limit point outside
    a compact full postcritical set B. All-degree version of PbG.no_limit;
    nonconstant inverse limit propagation uses ordinary disks only. -/
theorem no_limit_outside_postcritical {d : ℕ} (hd : 2 ≤ d) {c z x : ℂ}
    {B : Set ℂ} (hBc : IsCompact B) (hBconn : IsPreconnected Bᶜ)
    (h0 : ∀ i, 1 ≤ i → criticalOrbit d c i ∈ B)
    {r : ℝ} (hr : 0 < r) (hf : ball z r ⊆ filledJuliaSet d c)
    (hx : x ∉ B) :
    ¬ MapClusterPt x atTop (fun n : ℕ => (criticalIter d c)^[n] z) := by
  intro hcl
  obtain ⟨𝒰,hU,s,hs,hsub,G,g,hG,hg,hgl,hnc⟩ := inverse_limit_at_cluster hd hBc.isClosed h0 hr hf hx hcl
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.1 hBc.isBounded
  let Q : ℝ := max (2*(3+‖c‖)) R+1
  have hQ : 0 < Q := by dsimp [Q]; linarith [le_max_left (2*(3+‖c‖)) R,norm_nonneg c]
  let q : ℂ := (Q:ℂ)
  have hqnorm : ‖q‖ = Q := by change ‖(Q:ℂ)‖ = _; rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hQ]
  have hq : q ∉ B := by
    intro h
    have hh := hR q h
    rw [hqnorm] at hh
    dsimp [Q] at hh
    linarith [le_max_right (2*(3+‖c‖)) R]
  have hqfar : 2*(3+‖c‖) < ‖q‖ := by
    rw [hqnorm]
    dsimp [Q]
    linarith [le_max_left (2*(3+‖c‖)) R]
  obtain ⟨t,ht,htsub,H,h,hH,hh,hhl,hnch⟩ :=
    inverse_limit_propagates hd c hBc.isClosed hBconn h0 𝒰 hx hs hsub hG hg hgl hnc q hq
  exact impossible_far_inverse_limit hd c q hqfar 𝒰 hU ht hH hh hhl hnch

end GeneralMultibrot.LittleCycleNoLimit
