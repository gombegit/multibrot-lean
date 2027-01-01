/- One genuine Tan operating domain contains the measured neighborhoods
of both old charts and the compact new frame. The same actual normalized
polynomial returns converge there after extraction from the actual
common source ultrafilter, not from separately corrected returns. -/
module
public import GeneralMultibrot.ActualPrimitivePhysicalChartSequenceCompact
public import GeneralMultibrot.ActualPrimitiveCompactSubframe
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot GeneralMultibrot.RigidityQuantitative
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitivePhysicalChartSequenceCompact
namespace GeneralMultibrot.ActualPrimitiveCommonPhysicalTanLimit
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_common_physical_tan_limit
    {d:ℕ}(hd:2≤d){U V X₁ X₂:Set ℂ}
    (hU:IsOpen U)(hV:IsOpen V)(hX₁:IsOpen X₁)(hX₂:IsOpen X₂)
    (hX₁c:IsCompact (closure X₁))(hX₂c:IsCompact (closure X₂))
    (hX₁U:closure X₁⊆U)(hX₂V:closure X₂⊆V)
    (hX0:(0:ℂ)∈X₁∪X₂)
    (l:Ultrafilter ℕ)(hl:(l:Filter ℕ)≤atTop)
    {n:ℕ→ℕ}{σ c:ℕ→ℂ}
    (hσ:∀j,(σ j)^(d-1)=(d:ℂ)^(n j))
    (hScale:∀ᶠ j in l,(scalePolynomial d (n j) (σ j)).eval (c j)≠0)
    {G P:ℂ→ℂ}
    (hConvG:TendstoLocallyUniformlyOn (fun j=>actualReturn d (n j) (σ j) (c j)) G l U)
    (hConvP:TendstoLocallyUniformlyOn (fun j=>actualReturn d (n j) (σ j) (c j)) P l V)
    {Good:ℕ→Prop}(hGood:∀ᶠ j in l,Good j):
    let X:=X₁∪X₂
    ∃t:ℕ→ℕ,Tendsto t atTop atTop∧(∀j,Good (t j))∧
    ∃p:Tan d X,
      EqOn (fn p) G (closure X₁)∧EqOn (fn p) P (closure X₂)∧
      ∃q:ℕ→ℂ→Tan d X,
        (∀j,AnalyticAt ℂ (q j) (c (t j)))∧
        (∀j,∀ᶠ z in 𝓝 (c (t j)),EqOn (fn (q j z))
          (actualReturn d (n (t j)) (σ (t j)) z) (closure X))∧
        Tendsto (fun j=>q j (c (t j))) atTop (𝓝 p):=by
  classical
  let X:=X₁∪X₂
  let G':ℂ→ℂ:=fun z=>if z∈U then G z else P z
  have hEq:EqOn G P (U∩V):=fun z hz=>
    tendsto_nhds_unique (hConvG.tendsto_at hz.1) (hConvP.tendsto_at hz.2)
  have hG':EqOn G' G (closure X₁):=fun z hz=>if_pos (hX₁U hz)
  have hP':EqOn G' P (closure X₂):=by
    intro z hz
    by_cases hu:z∈U
    · rw[show G' z=G z from if_pos hu]
      exact hEq ⟨hu,hX₂V hz⟩
    · exact if_neg hu
  have hGUnif:= (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hConvG
    (closure X₁) hX₁U hX₁c
  have hPUnif:= (tendstoLocallyUniformlyOn_iff_forall_isCompact hV).1 hConvP
    (closure X₂) hX₂V hX₂c
  have hEach(k:ℕ):∀ᶠ j in l,
      (∀z∈closure X,dist (actualReturn d (n j) (σ j) (c j) z) (G' z)<1/((k:ℝ)+1))∧
      (scalePolynomial d (n j) (σ j)).eval (c j)≠0∧Good j:=by
    filter_upwards[(Metric.tendstoUniformlyOn_iff.1 hGUnif) (1/((k:ℝ)+1)) (by positivity),
      (Metric.tendstoUniformlyOn_iff.1 hPUnif) (1/((k:ℝ)+1)) (by positivity),hScale,hGood] with j hG hP hS hGood
    refine ⟨?_,hS,hGood⟩
    intro z hz
    rw[show X=X₁∪X₂ from rfl,closure_union] at hz
    rcases hz with h|h
    · rw[hG' h,dist_comm];exact hG z h
    · rw[hP' h,dist_comm];exact hP z h
  have hChoice(k:ℕ):∃j≥k,(∀z∈closure X,
      dist (actualReturn d (n j) (σ j) (c j) z) (G' z)<1/((k:ℝ)+1))∧
      (scalePolynomial d (n j) (σ j)).eval (c j)≠0∧Good j:=
    (((eventually_ge_atTop k).filter_mono hl).and (hEach k)).exists
  choose t ht hT hScaleT hGoodT using hChoice
  have htT:Tendsto t atTop atTop:=tendsto_atTop.2 (fun k=>
    (eventually_ge_atTop k).mono fun j hj=>hj.trans (ht j))
  have hUnif:TendstoUniformlyOn
      (fun j=>actualReturn d (n (t j)) (σ (t j)) (c (t j))) G' atTop (closure X):=by
    rw[Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1:Tendsto (fun j:ℕ=>1/((j:ℝ)+1)) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards[h1.eventually_lt_const hε] with j hj z hz
    rw[dist_comm]
    exact (hT j z hz).trans hj
  have hXc:IsCompact (closure X):=by rw[show X=X₁∪X₂ from rfl,closure_union];exact hX₁c.union hX₂c
  have hXo:IsOpen X:=hX₁.union hX₂
  obtain ⟨p,hp,q,hq,hPhys,hTend⟩:=actual_physical_return_limit_in_common_tan hd hXo hX0 hXc
    (show closure X⊆closure X from subset_rfl) (fun j=>hσ (t j)) hScaleT hUnif.tendstoLocallyUniformlyOn
  refine ⟨t,htT,hGoodT,p,?_,?_,q,hq,hPhys,hTend⟩
  · intro z hz
    exact (hp (closure_mono subset_union_left hz)).trans (hG' hz)
  · intro z hz
    exact (hp (closure_mono subset_union_right hz)).trans (hP' hz)
end GeneralMultibrot.ActualPrimitiveCommonPhysicalTanLimit
