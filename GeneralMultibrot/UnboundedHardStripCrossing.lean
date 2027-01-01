/-
Private GeneralMultibrot research development.
The hard root-near copy crossing step in the genuine reciprocal-log
strip. Existence of the actual sibling-ray crosscut is kept explicit;
no path connectivity of a little copy is used.
-/
module
public import GeneralMultibrot.UnboundedSiblingTLocalization
public import GeneralMultibrot.UnboundedClampedCopy

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedHardStripCrossing
open UnboundedParameterChart UnboundedClampedCopy GeneralMultibrot.WholeCopy
set_option maxHeartbeats 1400000

/-- Strip-spanning crosscut separates any preconnected subset of
the strip which avoids it. Horizontal clamping cannot create a
spurious intersection because the crosscut stays strictly between
the two vertical rectangle sides. -/
theorem strip_crosscut_obstruction {a b lo hi : ℝ} (hab : a<b) (hH : lo≤hi)
    {K S : Set ℂ}
    (hK : IsPreconnected K) (hKstrip : ∀ z∈K,lo≤z.im ∧ z.im≤hi)
    (hS : ∀ z∈S,a<z.re ∧ z.re<b ∧ lo≤z.im ∧ z.im≤hi)
    {x y : ℂ} (hx : x.im=lo) (hy : y.im=hi) (hxy : JoinedIn S x y)
    (hDis : Disjoint K S) (hRight : ∃ z∈K,b≤z.re) :
    ∀ z∈K,a<z.re := by
  intro z hz
  by_contra! hLeft
  let f := PlaneCrossing.clamp a b lo hi
  let K' := f '' K
  have hK' : IsPreconnected K' := hK.image f (PlaneCrossing.continuous_clamp _ _ _ _).continuousOn
  have hR : K'⊆Icc a b ×ℂ Icc lo hi := by
    rintro _ ⟨w,hw,rfl⟩
    exact PlaneCrossing.clamp_mem hab.le hH w
  have hSR : S⊆Icc a b ×ℂ Icc lo hi := fun w hw=>⟨⟨(hS w hw).1.le,(hS w hw).2.1.le⟩,(hS w hw).2.2⟩
  have hleft : ∃ w∈K',w.re=a := by
    refine ⟨f z,mem_image_of_mem f hz,?_⟩
    change max a (min b z.re)=a
    rw [min_eq_right (hLeft.trans hab.le),max_eq_left hLeft]
  obtain ⟨w,hw,hwR⟩ := hRight
  have hright : ∃ v∈K',v.re=b := by
    refine ⟨f w,mem_image_of_mem f hw,?_⟩
    change max a (min b w.re)=b
    rw [min_eq_left hwR,max_eq_right hab.le]
  obtain ⟨v,hv,hvS⟩ := PlaneCrossing.crossing hK' hR hleft hright hSR hx hy hxy
  obtain ⟨u,hu,huv⟩ := hv
  have hfu : f u∈S := huv.symm ▸ hvS
  have hur : a≤u.re ∧ u.re≤b := by
    constructor
    · by_contra! hl
      have he : (f u).re=a := by
        change max a (min b u.re)=a
        rw [min_eq_right (hl.le.trans hab.le),max_eq_left hl.le]
      exact (not_lt_of_ge he.le) (hS _ hfu).1
    · by_contra! hr
      have he : (f u).re=b := by
        change max a (min b u.re)=b
        rw [min_eq_left hr.le,max_eq_right hab.le]
      exact (not_lt_of_ge he.ge) (hS _ hfu).2.1
  have huRect : u∈Icc a b ×ℂ Icc lo hi := ⟨hur,hKstrip u hu⟩
  have hfu' : f u=u := PlaneCrossing.clamp_of_mem huRect
  exact Set.disjoint_left.1 hDis hu (hfu' ▸ hfu)

/-- Exact reciprocal change of coordinate, with the nonzero
hypothesis retained. -/
theorem T_twice {w : ℂ} (hw : w≠0) : T (T w)=w := by
  unfold T
  have hN : (2*(Real.pi:ℂ)*Complex.I)≠0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  field_simp

theorem T_norm {w : ℂ} : ‖T w‖=2*Real.pi/‖w‖ := by
  unfold T
  rw [norm_div,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,norm_I,mul_one]

/-- Principal log is analytic throughout the fixed closed half disk
about one; it is nonzero there except at the marked root. -/
theorem log_regular_about_one {ρ : ℝ} (hρ : ρ≤1/2) {w : ℂ}
    (hw : w∈closedBall (1:ℂ) ρ) :
    w∈Complex.slitPlane ∧ w≠0 ∧ (w≠1→Complex.log w≠0) := by
  have h : ‖w-1‖≤1/2 := (mem_closedBall_iff_norm.1 hw).trans hρ
  have hh := Complex.abs_re_le_norm (w-1)
  rw [Complex.sub_re,Complex.one_re] at hh
  have hwRe : 0<w.re := by linarith [neg_le_abs (w.re-1)]
  have hw0 : w≠0 := fun he=>by rw [he,Complex.zero_re] at hwRe;exact (lt_irrefl _) hwRe
  refine ⟨Or.inl hwRe,hw0,?_⟩
  intro hw1 he
  exact hw1 (by rw [← Complex.exp_log hw0,he,Complex.exp_zero])

/-- Hard-range no-crossing, followed by actual whole-copy boundary
bumping. The only new geometric input is a genuine strip-spanning
crosscut S whose physical image avoids the target copy N. In a
regular marked-root chart this forces all of N in an O(1/a) true
multiplier disk at the MARKED parent root, although the root
parameter itself is not in N. -/
theorem whole_copy_shrink_from_hard_strip {N : Set ℂ}
    (hN : IsCompact N) (hConn : IsPreconnected N)
    {P : ℂ→ℂ} {R r ρ D : ℝ} (hR : 0<R) (hr : 0<r) (hrR : r<R)
    (hρ : 0<ρ) (hρr : ρ<r) (hρhalf : ρ≤1/2) (hD : 0≤D)
    (hP : DifferentiableOn ℂ P (ball (1:ℂ) R))
    (hInj : InjOn P (ball (1:ℂ) R))
    (hDer : ∀ w∈closedBall (1:ℂ) ρ,‖deriv P w‖≤D)
    (hNoRoot : P 1∉N)
    {ξ : ℂ} (hξ : ξ∈closedBall (1:ℂ) ρ) (hAttach : P ξ∈N)
    {a b H : ℝ} (ha : 2*Real.pi≤a) (hab : a<b) (hH : 0≤H)
    (hSmall : 4*Real.pi/a<ρ)
    (hRight : b≤(T (Complex.log ξ)).re)
    (hStrip : ∀ w∈closedBall (1:ℂ) ρ,P w∈N→
        0≤(T (Complex.log w)).im ∧ (T (Complex.log w)).im≤H)
    {S : Set ℂ}
    (hS : ∀ z∈S,a<z.re ∧ z.re<b ∧ -1≤z.im ∧ z.im≤H+1)
    {x y : ℂ} (hx : x.im= -1) (hy : y.im=H+1) (hxy : JoinedIn S x y)
    (hAvoid : ∀ z∈S,P (Complex.exp (T z))∉N) :
    N⊆P '' closedBall (1:ℂ) (4*Real.pi/a) ∧
      N⊆closedBall (P 1) (D*(4*Real.pi/a)) ∧
      ∀ x∈N,∀ y∈N,‖x-y‖≤2*D*(4*Real.pi/a) := by
  classical
  have haP : 0<a := (show 0<2*Real.pi by positivity).trans_le ha
  let U := ball (1:ℂ) R
  let L := connectedComponentIn (N∩P '' closedBall (1:ℂ) ρ) (P ξ)
  have hLsub := connectedComponentIn_subset (N∩P '' closedBall (1:ℂ) ρ) (P ξ)
  have hLP : P ξ∈L := mem_connectedComponentIn ⟨hAttach,⟨ξ,hξ,rfl⟩⟩
  let J := invFunOn P U
  have hJleft : LeftInvOn J P U := hInj.leftInvOn_invFunOn
  have hJU : DifferentiableOn ℂ J (P '' U) := DifferentiableOn.invFunOn hP isOpen_ball hInj
  have hρU : closedBall (1:ℂ) ρ⊆U := closedBall_subset_ball (hρr.trans hrR)
  have hJData : ∀ c∈L,J c∈closedBall (1:ℂ) ρ ∧ P (J c)=c ∧ J c≠1 := by
    intro c hc
    have hcn := (hLsub hc).1
    obtain ⟨w,hw,rfl⟩ := (hLsub hc).2
    rw [hJleft (hρU hw)]
    exact ⟨hw,rfl,fun he=>hNoRoot (he ▸ hcn)⟩
  have hJCont : ContinuousOn J L := hJU.continuousOn.mono
    (hLsub.trans (inter_subset_right.trans (image_mono hρU)))
  let f := T ∘ Complex.log ∘ J
  have hf : ContinuousOn f L := by
    intro c hc
    have hJ := hJData c hc
    have hlog := log_regular_about_one hρhalf hJ.1
    have hL : ContinuousAt Complex.log (J c) := (Complex.hasDerivAt_log hlog.1).continuousAt
    have hT : ContinuousAt T (Complex.log (J c)) :=
      continuousAt_const.div continuousAt_id (hlog.2.2 hJ.2.2)
    change ContinuousWithinAt (T ∘ (Complex.log ∘ J)) L c
    have hLJ : ContinuousWithinAt (Complex.log ∘ J) L c := hL.comp_continuousWithinAt (hJCont c hc)
    exact ContinuousAt.comp_continuousWithinAt (f:=Complex.log ∘ J) hT hLJ
  let K := f '' L
  have hK : IsPreconnected K := isPreconnected_connectedComponentIn.image f hf
  have hKstrip : ∀ z∈K,0≤z.im ∧ z.im≤H := by
    rintro _ ⟨c,hc,rfl⟩
    have hJ := hJData c hc
    exact hStrip (J c) hJ.1 (hJ.2.1.symm ▸ (hLsub hc).1)
  have hKS : Disjoint K S := by
    apply Set.disjoint_left.2
    rintro z ⟨c,hc,rfl⟩ hs
    have hcN := (hLsub hc).1
    have hJ := hJData c hc
    have hlog := log_regular_about_one hρhalf hJ.1
    have he : Complex.exp (T (f c))=J c := by
      change Complex.exp (T (T (Complex.log (J c))))=J c
      rw [T_twice (hlog.2.2 hJ.2.2),Complex.exp_log hlog.2.1]
    exact hAvoid (f c) hs (by rw [he,hJ.2.1];exact hcN)
  have hRight' : ∃ z∈K,b≤z.re := by
    refine ⟨f (P ξ),mem_image_of_mem f hLP,?_⟩
    change b≤(T (Complex.log (J (P ξ)))).re
    rw [hJleft (hρU hξ)]
    exact hRight
  have hKstrip' : ∀ z∈K,(-1:ℝ)≤z.im ∧ z.im≤H+1 := fun z hz=>⟨by linarith [(hKstrip z hz).1],by linarith [(hKstrip z hz).2]⟩
  have hSep := strip_crosscut_obstruction hab (by linarith : (-1:ℝ)≤H+1) hK hKstrip' hS hx hy hxy hKS hRight'
  have hImprove : ∀ c∈L,‖J c-1‖≤4*Real.pi/a := by
    intro c hc
    have hJ := hJData c hc
    have hlog := log_regular_about_one hρhalf hJ.1
    have hWne := hlog.2.2 hJ.2.2
    have hWn := norm_pos_iff.2 hWne
    have hre := hSep (f c) (mem_image_of_mem f hc)
    have hTnorm : a<‖T (Complex.log (J c))‖ := by
      change a<(T (Complex.log (J c))).re at hre
      exact hre.trans_le (Complex.re_le_norm _)
    rw [T_norm] at hTnorm
    have hWsmall : ‖Complex.log (J c)‖<2*Real.pi/a := (lt_div_iff₀ haP).2
      (by nlinarith only [(lt_div_iff₀ hWn).1 hTnorm])
    have hW1 : ‖Complex.log (J c)‖≤1 := hWsmall.le.trans ((div_le_iff₀ haP).2 (by linarith))
    have he := Complex.norm_exp_sub_one_le hW1
    rw [Complex.exp_log hlog.2.1] at he
    exact he.trans ((mul_le_mul_of_nonneg_left hWsmall.le (by norm_num)).trans_eq (by ring))
  obtain ⟨u,hu,hu0,huSub,huEval⟩ := exists_clamped_inverse_radius hr hrR hP hInj
  have hKsub : {c∈N|u c≤ρ}=N∩P '' closedBall (1:ℂ) ρ := by rw [← huSub ρ hρ.le hρr];rfl
  have hNo : ∀ c∈connectedComponentIn {c∈N|u c≤ρ} (P ξ),u c≠ρ := by
    intro c hc
    rw [hKsub] at hc
    change c∈L at hc
    have hJ := hJData c hc
    rw [← hJ.2.1,huEval (J c) (closedBall_subset_closedBall hρr.le hJ.1)]
    exact ((hImprove c hc).trans_lt hSmall).ne
  have hAttachR : u (P ξ)≤ρ := by
    rw [huEval ξ (closedBall_subset_closedBall hρr.le hξ)]
    exact mem_closedBall_iff_norm.1 hξ
  obtain ⟨hAll,hEq⟩ := lt_of_component hN hConn hu.continuousOn hAttach hAttachR hNo
  have hAllL : L=N := by dsimp [L];rw [← hKsub,hEq]
  have hAllμ : N⊆P '' closedBall (1:ℂ) (4*Real.pi/a) := by
    intro c hc
    have hcL := hAllL.symm ▸ hc
    exact ⟨J c,mem_closedBall_iff_norm.2 (hImprove c hcL),(hJData c hcL).2.1⟩
  have hDist : N⊆closedBall (P 1) (D*(4*Real.pi/a)) := by
    intro c hc
    obtain ⟨w,hw,rfl⟩ := hAllμ hc
    have hwρ := closedBall_subset_closedBall hSmall.le hw
    have hDiff : ∀ w∈closedBall (1:ℂ) ρ,DifferentiableAt ℂ P w :=
      fun w hw=>(hP w (hρU hw)).differentiableAt (isOpen_ball.mem_nhds (hρU hw))
    have h := (convex_closedBall (1:ℂ) ρ).norm_image_sub_le_of_norm_deriv_le hDiff hDer
      (mem_closedBall_self hρ.le) hwρ
    exact mem_closedBall_iff_norm.2 (h.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hw) hD))
  refine ⟨hAllμ,hDist,?_⟩
  intro c hc e he
  have h := norm_sub_le (c-P 1) (e-P 1)
  rw [sub_sub_sub_cancel_right] at h
  nlinarith [mem_closedBall_iff_norm.1 (hDist hc),mem_closedBall_iff_norm.1 (hDist he)]

end GeneralMultibrot.UnboundedHardStripCrossing
