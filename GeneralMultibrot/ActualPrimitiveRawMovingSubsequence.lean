module
public import GeneralMultibrot.ActualPrimitiveMovingPhysicalSubsequence
public import GeneralMultibrot.ActualPrimitiveRawMovingReturn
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
open GeneralMultibrot.ActualPrimitiveMovingPhysicalSubsequence
open GeneralMultibrot.ActualPrimitiveRawMovingReturn
namespace GeneralMultibrot.ActualPrimitiveRawMovingSubsequence
set_option maxHeartbeats 3600000

/-- Exact nearby raw components with shrinking C¹ error; no connectedness or trapped orbit premise for nearby parameters. -/
theorem actual_raw_moving_return_subseq {d p:ℕ}(hd:2≤d)(hp:0<p)
    {c:ℕ→ℂ}{c₀:ℂ}(hc:Tendsto c atTop (𝓝 c₀))
    (R₀:MarkedReturnData d p c₀)
    (D₁:DiskCoordinates R₀.L.U 0)(D₂:DiskCoordinates R₀.L.V (orbitPoint d c₀ 0 p))
    {ω:ℂ}(hω:‖ω‖=1)
    (hPow:∀w∈ball (0:ℂ) 1,D₂.ψ (orbitPoint d c₀ (D₁.φ w) p)=ω*w^d)
    {s r r₁ ρ₀ ρ ε:ℝ}(hs:s∈Ioo (0:ℝ) 1)(hr:1<r)(hsr:s*r<1)
    (hr₁:r₁∈Ioo (1:ℝ) r)(hρ:ρ₀<ρ)(hρ0:0<ρ)(hρs:ρ<s^d)(hε:0<ε)
    (hBound:∀z∈closure R₀.L.U,‖D₂.ψ z‖≤ρ₀):
    let m₀:=fun w=>D₂.ψ (D₁.φ ((s:ℂ)*w))
    ∃φ:ℕ→ℕ,∃hf:∀j,orbitPoint d (c (φ j)) 0 p∈R₀.L.V,
      ∃m:ℕ→ℂ→ℂ,∃R':∀j,LittleReturn d (c (φ j)) p,
        StrictMono φ∧
        (∀j,(R' j).U=((recenterDiskCoordinates D₂ (hf j)).φ∘m j) ''ball 0 1)∧
        (∀j,(R' j).V=(recenterDiskCoordinates D₂ (hf j)).φ ''ball 0 (s^d))∧
        (∀j,(0:ℂ)∈(R' j).U)∧
        (∀j,(R' j).U=connectedComponentIn (((criticalIter d (c (φ j)))^[p])⁻¹' (R' j).V) 0)∧
        (∀j,IsPreconnected (R' j).V)∧(∀j,Bornology.IsBounded (R' j).V)∧
        (∀j,IsPreconnected (R' j).Vᶜ)∧
        (∀j z,z∈(R' j).U→∀i:ℕ,0 < i → i<p→(criticalIter d (c (φ j)))^[i] z≠0)∧
        (∀j,DifferentiableOn ℂ (m j) (ball 0 r))∧
        (∀j,InjOn (m j) (ball 0 r))∧
        (∀j,MapsTo (m j) (ball 0 r) (ball 0 ρ))∧
        (∀j,(recenterDiskCoordinates D₂ (hf j)).φ (m j 0)=0)∧
        (∀j w,w∈closedBall (0:ℂ) 1→ orbitPoint d (c (φ j)) ((recenterDiskCoordinates D₂ (hf j)).φ (m j w)) p=
          (recenterDiskCoordinates D₂ (hf j)).φ (ω*((s:ℂ)*w)^d))∧
        (∀j w,w∈closedBall (0:ℂ) r₁→‖m j w-m₀ w‖≤ε/((j:ℝ)+1)∧
          ‖deriv (m j) w-deriv m₀ w‖≤ε/((j:ℝ)+1))∧
        TendstoUniformlyOn m m₀ atTop (closedBall (0:ℂ) r₁):=by
  dsimp only
  let e:=fun (j:ℕ) =>ε/((j:ℝ)+1)
  have he(j:ℕ):0<e j:=by dsimp[e];positivity
  let P:=fun (n j:ℕ) =>∃ hf:orbitPoint d (c j) 0 p∈R₀.L.V,
    let D:=recenterDiskCoordinates D₂ hf
    ∃ m:ℂ→ℂ,
      DifferentiableOn ℂ m (ball (0:ℂ) r)∧InjOn m (ball (0:ℂ) r)∧
      MapsTo m (ball (0:ℂ) r) (ball 0 ρ)∧D.φ (m 0)=0∧
      (∀w∈closedBall (0:ℂ) 1,orbitPoint d (c j) (D.φ (m w)) p=D.φ (ω*((s:ℂ)*w)^d))∧
      (∀w∈ball (0:ℂ) 1,∀i:ℕ,0 < i → i<p→ orbitPoint d (c j) (D.φ (m w)) i≠0)∧
      (∀w∈closedBall (0:ℂ) r₁,‖m w-D₂.ψ (D₁.φ ((s:ℂ)*w))‖≤e n∧
        ‖deriv m w-deriv (fun z=>D₂.ψ (D₁.φ ((s:ℂ)*z))) w‖≤e n)
  have hP(n:ℕ):∀ᶠ j in atTop,P n j:=by
    have hMove:=actual_uniform_moving_source_embedding hd hp R₀ D₁ D₂ hω hPow hs hr hsr hr₁ hρ hρs (he n) hBound
    filter_upwards[hc.eventually hMove] with j hj
    obtain ⟨hf,m,hm,hmi,hmap,hm0,hPower,hSkip,hClose⟩:=hj
    exact ⟨hf,m,hm,hmi,hmap,hm0,hPower,hSkip,hClose⟩
  obtain ⟨φ,hφ,hGood⟩:=actual_choose_subseq_eventual_rows hP
  choose hf m hm hmi hmap hm0 hPower hSkip hClose using hGood
  let D:=fun j=>recenterDiskCoordinates D₂ (hf j)
  have hRet(j:ℕ):∃R':LittleReturn d (c (φ j)) p,
      R'.U=((D j).φ∘m j) ''ball 0 1 ∧
      R'.V=(D j).φ ''ball 0 (s^d)∧0∈R'.U∧
      R'.U=connectedComponentIn (((criticalIter d (c (φ j)))^[p])⁻¹' R'.V) 0∧
      IsPreconnected R'.V∧Bornology.IsBounded R'.V∧IsPreconnected R'.Vᶜ∧
      (∀z∈R'.U,∀i:ℕ,0 < i → i<p→(criticalIter d (c (φ j)))^[i] z≠0):=
    actual_raw_moving_physical_return hd hp R₀.L.Vopen (D j) hr hρ0 hs.1 hs.2 hρs hω
      (hm j) (hmi j) (hmap j) (hm0 j) (hPower j) (hSkip j)
  choose R' hU hV hZero hCC hConn hBoundV hFull hSkipU using hRet
  have hLim:Tendsto e atTop (𝓝 0):=by
    simpa[e,div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ε)
  have hConv:TendstoUniformlyOn m (fun w=>D₂.ψ (D₁.φ ((s:ℂ)*w))) atTop (closedBall (0:ℂ) r₁):=by
    apply Metric.tendstoUniformlyOn_iff.2
    intro δ hδ
    filter_upwards[hLim.eventually (Iio_mem_nhds hδ)] with j hj
    intro w hw
    rw[dist_eq_norm,norm_sub_rev]
    exact ((hClose j w hw).1).trans_lt hj
  exact ⟨φ,hf,m,R',hφ,hU,hV,hZero,hCC,hConn,hBoundV,hFull,hSkipU,hm,hmi,hmap,hm0,hPower,hClose,hConv⟩


end GeneralMultibrot.ActualPrimitiveRawMovingSubsequence
