/- Select actual moving source embeddings in the same fixed target and
preserve the original raw-filled sets exactly. The shrinking error
sequence is chosen before the fixed-root sewn family is applied. -/
module
public import GeneralMultibrot.ActualGRLocalControlledReturn
public import GeneralMultibrot.ActualPrimitiveRawFillUpper
public import GeneralMultibrot.ActualPrimitiveMovingSourceCommonRoom
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped BigOperators
open GeneralMultibrot GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualGRMovingEmbedding
open GeneralMultibrot.ActualGRFixedChartMotion GeneralMultibrot.ActualGRMovingPhysicalReturn
open GeneralMultibrot.ActualGRLocalControlledReturn
namespace GeneralMultibrot.ActualPrimitiveMovingPhysicalSubsequence
set_option maxHeartbeats 3600000

theorem actual_choose_subseq_eventual_rows {P:ℕ→ℕ→Prop}(hP:∀n,∀ᶠ j in atTop,P n j):
    ∃φ:ℕ→ℕ,StrictMono φ∧∀n,P n (φ n):=by
  choose N hN using fun n=>eventually_atTop.1 (hP n)
  let φ:=fun n=>n+∑ i∈Finset.range (n+1),N i
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ (fun n => by
    dsimp [φ]
    conv_rhs => rw [Finset.sum_range_succ]
    omega)
  refine ⟨φ,hφ,?_⟩
  intro n
  have hSum:N n≤∑ i∈Finset.range (n+1),N i:=
    Finset.single_le_sum (fun i _=>Nat.zero_le (N i)) (Finset.mem_range.2 (by omega))
  exact hN n (φ n) (hSum.trans (Nat.le_add_left _ _))

/-- The exact shrunken reference return and exact nearby physical
returns can be selected on one subsequence with shrinking C¹ error,
preserving each original littleFill and the common reference chart. -/
theorem actual_moving_physical_return_subseq {d p:ℕ}(hd:2≤d)(hp:0<p)
    {c:ℕ→ℂ}{c₀:ℂ}(hc:Tendsto c atTop (𝓝 c₀))
    (R:∀j,MarkedReturnData d p (c j))(R₀:MarkedReturnData d p c₀)
    (D₁:DiskCoordinates R₀.L.U 0)(D₂:DiskCoordinates R₀.L.V (orbitPoint d c₀ 0 p))
    {ω:ℂ}(hω:‖ω‖=1)
    (hPow:∀w∈ball (0:ℂ) 1,D₂.ψ (orbitPoint d c₀ (D₁.φ w) p)=ω*w^d)
    {s r r₁ ρ₀ ρ ε:ℝ}(hs:s∈Ioo (0:ℝ) 1)(hr:1<r)(hsr:s*r<1)
    (hr₁:r₁∈Ioo (1:ℝ) r)(hρ:ρ₀<ρ)(hρ0:0<ρ)(hρs:ρ<s^d)(hε:0<ε)
    (hBound:∀z∈closure R₀.L.U,‖D₂.ψ z‖≤ρ₀)
    (hNear:∀ᶠ j in atTop,littleFill (R j).L⊆R₀.L.U):
    let m₀:=fun w=>D₂.ψ (D₁.φ ((s:ℂ)*w))
    ∃φ:ℕ→ℕ,∃hf:∀j,orbitPoint d (c (φ j)) 0 p∈R₀.L.V,
      ∃m:ℕ→ℂ→ℂ,∃R':∀j,MarkedReturnData d p (c (φ j)),
        StrictMono φ∧
        (∀j,littleFill (R' j).L=littleFill (R (φ j)).L)∧
        (∀j,(R' j).L.U=((recenterDiskCoordinates D₂ (hf j)).φ∘m j) ''ball 0 1)∧
        (∀j,(R' j).L.V=(recenterDiskCoordinates D₂ (hf j)).φ ''ball 0 (s^d))∧
        (∀j,DifferentiableOn ℂ (m j) (ball 0 r))∧
        (∀j,InjOn (m j) (ball 0 r))∧
        (∀j,MapsTo (m j) (ball 0 r) (ball 0 ρ))∧
        (∀j,(recenterDiskCoordinates D₂ (hf j)).φ (m j 0)=0)∧
        (∀j w,w∈closedBall (0:ℂ) 1 → orbitPoint d (c (φ j)) ((recenterDiskCoordinates D₂ (hf j)).φ (m j w)) p=
          (recenterDiskCoordinates D₂ (hf j)).φ (ω*((s:ℂ)*w)^d))∧
        (∀j w,w∈closedBall (0:ℂ) r₁→‖m j w-m₀ w‖≤ε/((j:ℝ)+1)∧
          ‖deriv (m j) w-deriv m₀ w‖≤ε/((j:ℝ)+1))∧
        TendstoUniformlyOn m m₀ atTop (closedBall (0:ℂ) r₁):=by
  dsimp only
  let e:=fun j:ℕ=>ε/((j:ℝ)+1)
  have he(j:ℕ):0<e j:=by dsimp[e];positivity
  let P:=fun n j:ℕ=>∃ hf:orbitPoint d (c j) 0 p∈R₀.L.V,
    let D:=recenterDiskCoordinates D₂ hf
    ∃ m:ℂ→ℂ,
      DifferentiableOn ℂ m (ball (0:ℂ) r)∧InjOn m (ball (0:ℂ) r)∧
      MapsTo m (ball (0:ℂ) r) (ball 0 ρ)∧D.φ (m 0)=0∧
      (∀w∈closedBall (0:ℂ) 1,orbitPoint d (c j) (D.φ (m w)) p=D.φ (ω*((s:ℂ)*w)^d))∧
      (∀w∈ball (0:ℂ) 1,∀i:ℕ,0 < i → i<p → orbitPoint d (c j) (D.φ (m w)) i≠0)∧
      (∀w∈closedBall (0:ℂ) r₁,‖m w-D₂.ψ (D₁.φ ((s:ℂ)*w))‖≤e n∧
        ‖deriv m w-deriv (fun z=>D₂.ψ (D₁.φ ((s:ℂ)*z))) w‖≤e n)∧
      littleFill (R j).L⊆D.φ ''ball 0 (s^d)
  have hNorm:=actual_recentered_source_norm_uniform R₀ D₂ hρ hBound
  have hP(n:ℕ):∀ᶠ j in atTop,P n j:=by
    have hMove:=actual_uniform_moving_source_embedding hd hp R₀ D₁ D₂ hω hPow hs hr hsr hr₁ hρ hρs (he n) hBound
    filter_upwards[hc.eventually hMove,hNear,hc.eventually hNorm] with j hj hK hN
    obtain ⟨hf,m,hm,hmi,hmap,hm0,hPower,hSkip,hClose⟩:=hj
    let D:=recenterDiskCoordinates D₂ hf
    have hOldV:littleFill (R j).L⊆D.φ ''ball 0 (s^d):=by
      intro z hz
      have hzU:=hK hz
      have hzV:=R₀.L.closureIn (subset_closure hzU)
      exact ⟨D.ψ z,mem_ball_zero_iff.2 ((hN z (subset_closure hzU)).trans hρs),D.left z hzV⟩
    exact ⟨hf,m,hm,hmi,hmap,hm0,hPower,hSkip,hClose,hOldV⟩
  obtain ⟨φ,hφ,hGood⟩:=actual_choose_subseq_eventual_rows hP
  choose hf m hm hmi hmap hm0 hPower hSkip hClose hOldV using hGood
  let D:=fun j=>recenterDiskCoordinates D₂ (hf j)
  have hRet(j:ℕ):∃R':MarkedReturnData d p (c (φ j)),
      R'.L.U=((D j).φ∘m j) ''ball 0 1 ∧
      R'.L.V=(D j).φ ''ball 0 (s^d)∧littleFill R'.L=littleFill (R (φ j)).L:=
    actual_moving_physical_return hd hp (R (φ j)) R₀.L.Vopen (D j) hr hρ0 hs.1 hs.2 hρs hω
      (hm j) (hmi j) (hmap j) (hm0 j) (hPower j) (hSkip j) (hOldV j)
  choose R' hU hV hEq using hRet
  have hLim:Tendsto e atTop (𝓝 0):=by
    simpa[e,div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ε)
  have hConv:TendstoUniformlyOn m (fun w=>D₂.ψ (D₁.φ ((s:ℂ)*w))) atTop (closedBall (0:ℂ) r₁):=by
    apply Metric.tendstoUniformlyOn_iff.2
    intro δ hδ
    filter_upwards[hLim.eventually (Iio_mem_nhds hδ)] with j hj
    intro w hw
    rw[dist_eq_norm,norm_sub_rev]
    exact ((hClose j w hw).1).trans_lt hj
  exact ⟨φ,hf,m,R',hφ,hEq,hU,hV,hm,hmi,hmap,hm0,hPower,hClose,hConv⟩


/-- The literal shrink of the original reference source accompanies
the moving returns; it uses exactly the same reference target D₂,
normalizing power, source radius s, and no other K. -/
theorem actual_shrunken_reference_return {d p:ℕ}(hd:2≤d)(hp:0<p){c₀:ℂ}
    (R₀:MarkedReturnData d p c₀)
    (D₁:DiskCoordinates R₀.L.U 0)(D₂:DiskCoordinates R₀.L.V (orbitPoint d c₀ 0 p))
    {ω:ℂ}(hω:‖ω‖=1)
    (hPow:∀w∈ball (0:ℂ) 1,D₂.ψ (orbitPoint d c₀ (D₁.φ w) p)=ω*w^d)
    {s r ρ₀ ρ:ℝ}(hs:s∈Ioo (0:ℝ) 1)(hr:1<r)(hsr:s*r<1)
    (hρ:ρ₀<ρ)(hρ0:0<ρ)(hρs:ρ<s^d)
    (hBound:∀z∈closure R₀.L.U,‖D₂.ψ z‖≤ρ₀):
    let m₀:=fun w=>D₂.ψ (D₁.φ ((s:ℂ)*w))
    DifferentiableOn ℂ m₀ (ball 0 r)∧InjOn m₀ (ball 0 r)∧MapsTo m₀ (ball 0 r) (ball 0 ρ)∧
      D₂.φ (m₀ 0)=0∧
      (∀w∈closedBall (0:ℂ) 1,orbitPoint d c₀ (D₂.φ (m₀ w)) p=D₂.φ (ω*((s:ℂ)*w)^d))∧
      ∃R':MarkedReturnData d p c₀,R'.L.U=(D₂.φ∘m₀) ''ball 0 1∧
        R'.L.V=D₂.φ ''ball 0 (s^d)∧littleFill R'.L=littleFill R₀.L:=by
  dsimp only
  let m₀:=fun w=>D₂.ψ (D₁.φ ((s:ℂ)*w))
  have hScale:MapsTo (fun w:ℂ=>(s:ℂ)*w) (ball 0 r) (ball 0 1):=by
    intro z hz
    rw[mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.1.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) hs.1).trans hsr
  have hSrc(w:ℂ)(hw:w∈ball 0 r):D₁.φ ((s:ℂ)*w)∈R₀.L.U:=D₁.φb.mapsTo (hScale hw)
  have hMap(w:ℂ)(hw:w∈ball 0 r):D₁.φ ((s:ℂ)*w)∈R₀.L.V:=R₀.L.closureIn (subset_closure (hSrc w hw))
  have hm₀:DifferentiableOn ℂ m₀ (ball 0 r):=D₂.ψd.comp
    (D₁.φd.comp ((differentiableOn_const (s:ℂ)).mul differentiableOn_id) hScale) hMap
  have hi₀:InjOn m₀ (ball 0 r):=by
    intro x hx y hy he
    apply mul_left_cancel₀ (show (s:ℂ)≠0 by exact_mod_cast hs.1.ne')
    apply D₁.φb.injOn (hScale hx) (hScale hy)
    exact D₂.ψb.injOn (hMap x hx) (hMap y hy) he
  have hmap₀:MapsTo m₀ (ball 0 r) (ball 0 ρ):=
    fun z hz=>mem_ball_zero_iff.2 ((hBound _ (subset_closure (hSrc z hz))).trans_lt hρ)
  have hOrig(w:ℂ)(hw:w∈ball 0 r):D₂.φ (m₀ w)=D₁.φ ((s:ℂ)*w):=D₂.left _ (hMap w hw)
  have hZero:D₂.φ (m₀ 0)=0:=by rw[hOrig _ (mem_ball_self (by linarith)),mul_zero,D₁.φ0]
  have hPower(w:ℂ)(hw:w∈closedBall (0:ℂ) 1):
      orbitPoint d c₀ (D₂.φ (m₀ w)) p=D₂.φ (ω*((s:ℂ)*w)^d):=by
    have hwR:=closedBall_subset_ball hr hw
    have hF : orbitPoint d c₀ (D₁.φ ((s:ℂ)*w)) p ∈ R₀.L.V := R₀.L.maps (hSrc w hwR)
    rw[hOrig _ hwR,←D₂.left _ hF,hPow _ (hScale hwR)]
  have hSkip:∀w∈ball (0:ℂ) 1,∀j:ℕ,0<j→j<p → orbitPoint d c₀ (D₂.φ (m₀ w)) j≠0:=by
    intro w hw j hj hjp
    have hwR:=ball_subset_ball hr.le hw
    rw[hOrig _ hwR]
    exact R₀.skip _ (hSrc w hwR) j hj hjp
  have hOldV:littleFill R₀.L⊆D₂.φ ''ball 0 (s^d):=by
    intro z hz
    have hzU:=littleFill_subset_U R₀.L hz
    have hzV:=R₀.L.closureIn (subset_closure hzU)
    exact ⟨D₂.ψ z,mem_ball_zero_iff.2 ((hBound z (subset_closure hzU)).trans_lt (hρ.trans hρs)),D₂.left z hzV⟩
  exact ⟨hm₀,hi₀,hmap₀,hZero,hPower,
    actual_moving_physical_return hd hp R₀ R₀.L.Vopen D₂ hr hρ0 hs.1 hs.2 hρs hω hm₀ hi₀ hmap₀ hZero hPower hSkip hOldV⟩

end GeneralMultibrot.ActualPrimitiveMovingPhysicalSubsequence
