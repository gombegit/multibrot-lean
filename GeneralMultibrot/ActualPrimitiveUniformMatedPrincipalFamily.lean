/- One common complex parameter ball for the TRUE transported physical
Beltrami seed across a moving sequence of mated reference maps. The
support radius is fixed first; the input ball is chosen from the norm
of the SAME original physical seed. No uniform coefficient convergence
in the moving labels, nor pointwise dependence on the filled sets, is
assumed. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveUniformMatedCap
public import GeneralMultibrot.ActualPrimitiveFixedConformalSeedTransfer
public import GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFull
public import GeneralMultibrot.ActualPrimitiveFixedTowerNormBound
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open scoped ComplexConjugate
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.RigidityGlobalTransfer GeneralMultibrot.RigidityMRMT
open GeneralMultibrot.ActualPrimitiveUniformSmallPrincipal
open GeneralMultibrot.ActualPrimitiveFixedConformalSeedTransfer
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFull
open GeneralMultibrot.ActualPrimitiveFixedTowerNormBound
open GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
open GeneralMultibrot.ActualPrimitiveFixedReferencePrincipal
namespace GeneralMultibrot.ActualPrimitiveUniformMatedPrincipalFamily
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_uniform_mated_principal_family
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
    {d:ℕ}(hd:2≤d){a:ℕ→ℂ}{H:ℕ→ℂ≃ₜℂ}{γ:ℕ→BeltramiCoeff}
    (hH:∀j,IsQCAnalytic (H j) (γ j))
    {h b c:ℝ}(hh:0<h)(hhb:h<b)(hbc:b≤c)(hcd:c<(d:ℝ)*h)
    (hQ:∀j,DifferentiableOn ℂ (conjugateIter d (a j) (H j))
      {z:ℂ|matedGreen d (a j) (H j) z<h})
    {K U:Set ℂ}(hK:IsCompact K)(hU:IsOpen U)(hKU:K⊆U)
    {I:ℕ→ℂ→ℂ}(hI:∀j,DifferentiableOn ℂ (I j) U)(hIinj:∀j,InjOn (I j) U)
    (hIB:∀j,(I j '' K)⊆{z:ℂ|matedGreen d (a j) (H j) z∈Icc b c})
    {R:ℝ}(hSupport:∀j z,matedGreen d (a j) (H j) z≤c→‖z‖≤R)
    {A:Set E}(hA:IsOpen A){q₀:E}(hq₀:q₀∈A)
    {ε:ℝ}(hε:0<ε):
    letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
    ∀{μ:E→C(K,ℂ)},DifferentiableOn ℂ μ A→μ q₀=0→
    ∃r>0,ball q₀ r⊆A∧∀j,∃β:E→BeltramiCoeff,∃D:E→ℂ≃ₜℂ,
      (∀q∈ball q₀ r,IsPrincipalSolution (β q) (D q))∧
      (∀q∈ball q₀ r,(β q).normInf≤‖μ q‖∧∀z,R<‖z‖→(β q).μ z=0)∧
      (∀q∈ball q₀ r,∀z∉{z:ℂ|matedGreen d (a j) (H j) z∈Icc 0 (c/(d:ℝ))∪Icc b c},(β q).μ z=0)∧
      (∀q∈ball q₀ r,∀z,dist (D q z) z<ε)∧
      D q₀=Homeomorph.refl ℂ∧
      (∀q∈ball q₀ r,DifferentiableOn ℂ
        ((D q)∘conjugateIter d (a j) (H j)∘(D q).symm)
        ((D q) '' {z:ℂ|matedGreen d (a j) (H j) z<h}))∧
      AnalyticOnNhd ℂ (fun q:E × ℂ=>(D q.1) q.2)
        (ball q₀ r×ˢ({z:ℂ|matedGreen d (a j) (H j) z∈Icc 0 (c/(d:ℝ))∪Icc b c}ᶜ))∧
      (let K':Set ℂ:=I j '' K
       letI:CompactSpace K':=isCompact_iff_compactSpace.1
         (hK.image_of_continuousOn ((hI j).continuousOn.mono hKU))
       ∃ν:E→C(K',ℂ),DifferentiableOn ℂ ν (ball q₀ r)∧(∀q,‖ν q‖≤‖μ q‖)∧
       (∀q,∀z:K,ν q ⟨I j z,mem_image_of_mem (I j) z.2⟩=
         (deriv (I j) z/conj (deriv (I j) z))*μ q z)∧
       ∀q∈ball q₀ r,Tower (conjugateIter d (a j) (H j))
         {z:ℂ|matedGreen d (a j) (H j) z<h}
         (refRotation (conjugateIter d (a j) (H j))) (seedExt (ν q)) (β q).μ):=by
  letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
  intro μ hμ hμ₀
  obtain ⟨δ,hδ,hStab⟩:=actual_uniform_small_principal R hε
  let η:=min δ (1/2)
  have hη:0<η:=lt_min hδ (by norm_num)
  have hNear:∀ᶠ q in 𝓝 q₀, q∈A∧‖μ q‖<η:=by
    refine Filter.Eventually.and (show ∀ᶠ q in 𝓝 q₀,q∈A from hA.mem_nhds hq₀) ?_
    have hc:ContinuousAt μ q₀:=(hμ q₀ hq₀).differentiableAt (hA.mem_nhds hq₀) |>.continuousAt
    exact hc.norm.tendsto.eventually_mem (Iio_mem_nhds (by simpa[hμ₀] using hη))
  obtain ⟨r,hr,hBall⟩:=Metric.mem_nhds_iff.1 hNear
  have hA':ball q₀ r⊆A:=fun q hq=>(hBall hq).1
  refine ⟨r,hr,hA',?_⟩
  intro j
  let K':Set ℂ:=I j '' K
  have hK':IsCompact K':=hK.image_of_continuousOn ((hI j).continuousOn.mono hKU)
  letI:CompactSpace K':=isCompact_iff_compactSpace.1 hK'
  obtain ⟨ν,hν,hνB,hνEq⟩:=actual_holomorphic_conformal_seed_transfer
    hK hU hKU (hI j) (hIinj j) (hμ.mono hA')
  have hν₀:ν q₀=0:=norm_eq_zero.1 (le_antisymm (by simpa[hμ₀] using hνB q₀) (norm_nonneg _))
  have hνsmall(q:E)(hq:q∈ball q₀ r):‖ν q‖<1:=by
    have hh:‖ν q‖<η:=(hνB q).trans_lt (hBall hq).2
    exact hh.trans_le ((min_le_right _ _).trans (by norm_num))
  obtain ⟨β,F,D,hPr,hHol,hTower,hSupp,hId,hExterior⟩:=
    actual_fixed_mated_green_reference_full hd (a j) (hH j)
      hh hhb hbc hcd (hQ j) hK' (hIB j) isOpen_ball hν hνsmall
  have hP(q:E)(hq:q∈ball q₀ r):IsPrincipalSolution (β q) (D q):=
    (hPr q hq).2.symm ▸ (hPr q hq).1
  have hBound(q:E)(hq:q∈ball q₀ r):(β q).normInf≤‖μ q‖∧∀z,R<‖z‖→(β q).μ z=0:=by
    refine ⟨(actual_fixed_tower_normBound hK' (ν q) (hTower q hq)).trans (hνB q),?_⟩
    intro z hz
    apply hSupp q hq z
    intro hz'
    have hc':0<c:=hh.trans (hhb.trans_le hbc)
    have hle:matedGreen d (a j) (H j) z≤c:=by
      rcases hz' with hz'|hz'
      · refine hz'.2.trans ?_
        exact (div_le_iff₀ (by positivity : 0<(d:ℝ))).2
          (le_mul_of_one_le_right hc'.le (by exact_mod_cast (show 1≤d by omega)))
      · exact hz'.2
    exact (not_le_of_gt hz) (hSupport j z hle)
  have hD(q:E)(hq:q∈ball q₀ r):∀z,dist (D q z) z<ε:=by
    have hNorm:(β q).normInf≤δ:=(hBound q hq).1.trans ((hBall hq).2.le.trans (min_le_left _ _))
    exact hStab _ _ hNorm (hBound q hq).2 (hP q hq)
  have hbase:q₀∈ball q₀ r:=mem_ball_self hr
  have hD₀:D q₀=Homeomorph.refl ℂ:=by
    ext z
    change D q₀ z=z
    rw[show D q₀ z=F q₀ z from congrFun (hPr q₀ hbase).2 z,hId q₀ hbase hν₀]
    rfl
  refine ⟨β,D,hP,hBound,hSupp,hD,hD₀,hHol,?_,ν,hν,hνB,hνEq,hTower⟩
  have hClosed:IsClosed {z:ℂ|matedGreen d (a j) (H j) z∈Icc 0 (c/(d:ℝ))∪Icc b c}:=
    (isClosed_Icc.union isClosed_Icc).preimage (matedGreen_continuous hd (a j) (H j))
  exact AnalyticOnNhd.congr (isOpen_ball.prod hClosed.isOpen_compl)
    hExterior (fun q hq=>(congrFun (hPr q.1 hq.1).2 q.2).symm)

end GeneralMultibrot.ActualPrimitiveUniformMatedPrincipalFamily
