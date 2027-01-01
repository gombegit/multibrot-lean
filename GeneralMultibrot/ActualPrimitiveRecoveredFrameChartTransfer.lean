/- Strict chart recovery from the original genuine compact recovered
frame, including chart domain/target containment from actual Rouché
inverses. This is the geometric transfer between charts at a true
class limit, not mere smallness of the normalized critical value. -/
module
public import GeneralMultibrot.ActualPrimitiveDegreeOnlyRecoveredFrameLimit
public import GeneralMultibrot.ActualPrimitiveFilterFrameConvergence
public import GeneralMultibrot.ActualPrimitiveRecoveredChartStrictReentry
public import GeneralMultibrot.ActualPrimitiveWeakModelChart
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial Bornology TauCeti
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveDegreeOnlyRecoveredFrameLimit
open GeneralMultibrot.ActualPrimitiveFilterFrameConvergence
open GeneralMultibrot.ActualPrimitiveRecoveredChartStrictReentry
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualPrimitiveChartNorm
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.FramedUnicriticalGerm
namespace GeneralMultibrot.ActualPrimitiveRecoveredFrameChartTransfer
set_option maxHeartbeats 4000000

/-- The SAME original maps, which recover the true limiting frame,
converge on its entire conformal source, including the new chart.
The strict chart can be centered at another genuine model; its
narrow overlap is tested by a true compact sup-norm comparison. -/
theorem actual_recovered_frame_transfers_to_chart
    {d:ℕ}(hd:2≤d){n:ℕ→ℕ}{c σ Z a:ℕ→ℂ}{K:Set ℂ}{lo Hi ρ r Bcrit C:ℝ}
    (S:∀j,ScaledSample d (n j) (c j) (σ j) (Z j) (a j) K lo Hi ρ r Bcrit C)
    {l:Filter ℕ}
    (hA:∀j,(scalePolynomial d (n j) (σ j)).eval (c j)≠0)
    (hZ:∀j,Z j=criticalOrbit d (c j) (n j+1))
    (hc:∀j,‖c j‖<4)
    {P:ℂ→ℂ}(L:Frame d P)
    (hf:TendstoLocallyUniformlyOn (fun j=>(S j).f) L.source.φ l (ball 0 1))
    (hg:TendstoLocallyUniformlyOn (fun j=>(S j).g) L.target.φ l (ball 0 1))
    (hω:Tendsto (fun j=>(S j).sample.ω) l (𝓝 L.ω))
    {G:ℂ→ℂ}{K' U:Set ℂ}(X:ModelChart G K' U)
    {Lcap:ℝ}(hCap:max 1 C*Bcrit<Lcap/2)
    {Uplus:Set ℂ}(hUp:IsCompact (closure Uplus))(hUpL:closure Uplus⊆L.U)
    (hQ:closure X.Q⊆L.U)
    (hClose:∀z∈closure X.W,dist (P z) (G z)≤X.R/2)
    (hEnd:P 0∈X.Q):
    ∀ᶠ j in l,c j∈X.openClass d (n j+1) (fun v=>(scalePolynomial d (n j) (σ j)).eval v) Lcap Uplus (a j):=by
  let A j:ℂ:=(scalePolynomial d (n j) (σ j)).eval (c j)
  let F j:=returnMap d (n j) (c j) (σ j)
  obtain ⟨hOpen,hPdiff,hF,hCompact⟩:=actual_filter_return_limit_on_retained_source (F:=F)
    (show 0<d by omega) (fun j=>(S j).fDiff) (fun j=>(S j).fInj)
    L.source.φd L.source.φb.injOn hf L.target.φd hg L.phase hω
    (fun j=>(S j).power)
  have hU:L.source.φ ''ball 0 1=L.U:=L.source.φb.image_eq
  have hP:EqOn (fun z:ℂ=>L.target.φ (L.ω*(invFunOn L.source.φ (ball 0 1) z)^d)) P L.U:=by
    intro z hz
    obtain ⟨w,hw,rfl⟩:=L.source.φb.surjOn hz
    dsimp only
    rw[L.source.φb.injOn.leftInvOn_invFunOn hw,L.power _ hw]
  rw[hU] at hF hCompact
  have hConv:TendstoLocallyUniformlyOn F P l L.U:=hF.congr_right hP
  have hUfit:=hCompact _ hUp hUpL
  have hQfit:=hCompact _ X.Qcompact hQ
  have hW:closure X.W⊆L.U:=X.WQ.trans (subset_closure.trans hQ)
  have hNu:∀ᶠ j in l,∀z∈closure X.W,dist (P z) (F j z)<X.R/4:=
    Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact X.Wcompact).1 (hConv.mono hW))
      (X.R/4) (by linarith [X.Rpos])
  have h0Q:(0:ℂ)∈X.Q:=X.WQ (subset_closure (X.HW (subset_closure X.zero)))
  have h0L:=hQ (subset_closure h0Q)
  have hEndEv:∀ᶠ j in l,F j 0∈X.Q:=(hConv.tendsto_at h0L).eventually (X.Qopen.mem_nhds hEnd)
  have hQb:IsBounded X.Q:=X.Qcompact.isBounded.subset subset_closure
  have hDomain:IsJordanDomain X.Q:=⟨X.Qopen,
    X.QJordan.isConnected_of_isOpen_of_isBounded X.Qopen hQb,hQb,X.QJordan⟩
  have hPath:IsPathConnected X.Q:=X.Qopen.isConnected_iff_isPathConnected.1 hDomain.isConnected
  filter_upwards[hUfit,hQfit,hNu,hEndEv] with j hjU hjQ hjN hjE
  have hSrc(z:ℂ)(hz:z∈(S j).f ''ball 0 1):z/A j∈(S j).sample.source.E:=by
    rw[(S j).sourceImage] at hz
    obtain ⟨w,hw,he⟩:=hz
    have he':A j*w=z:=he
    rw[←he',show A j*w/A j=w by rw[mul_comm,mul_div_cancel_right₀ _ (show A j≠0 from hA j)]]
    exact hw
  have hFitU:∀z∈closure Uplus,z/A j∈(S j).sample.source.E:=fun z hz=>hSrc z (hjU hz)
  have hFitQ:∀z∈closure X.Q,z/A j∈(S j).sample.source.E:=fun z hz=>hSrc z (hjQ hz)
  have hFitT:∀z∈closure X.W,z/A j∈(S j).sample.source.E:=
    fun z hz=>hFitQ z (subset_closure (X.WQ hz))
  have hEndj:A j*Z j∈X.Q:=by
    have he:F j 0=A j*Z j:=by simp[F,returnMap,A,hZ,criticalOrbit]
    exact he ▸ hjE
  have hNear:chartNorm d (n j+1) (fun v=>(scalePolynomial d (n j) (σ j)).eval v)
      G (closure X.W) X.Wcompact X.gcont (c j)≤3*X.R/4:=
    (actual_chart_norm_pointwise d (n j+1) (fun v=>(scalePolynomial d (n j) (σ j)).eval v) G (closure X.W) X.Wcompact X.gcont (c j) (R:=3*X.R/4) (by linarith [X.Rpos])).2 fun z hz=>by
      change dist (F j z) (G z)≤3*X.R/4
      exact (dist_triangle _ (P z) _).trans (by linarith [show dist (F j z) (P z)<X.R/4 by rw[dist_comm];exact hjN z hz,hClose z hz])
  change _∧_∧_∧_∧_∧_∧_
  refine ⟨hA j,hc j,hNear.trans_lt (by linarith [X.Rpos]),?_,?_,?_,?_⟩
  · intro z hz
    have hw:z∈(S j).f ''ball 0 1:=hjU hz
    obtain ⟨w,hw,rfl⟩:=hw
    change ‖A j*(criticalIter d (c j))^[n j+1] ((S j).f w/A j)‖<Lcap/2
    rw[(S j).power w hw]
    apply ((S j).targetBound _ ?_).trans_lt hCap
    apply mem_image_of_mem
    rw[mem_ball_zero_iff,norm_mul,(S j).sample.phase,one_mul,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw) (by omega)
  · intro z hz
    exact mem_ball_zero_iff.1 ((S j).physicalBound ((S j).sample.source.inner (hFitQ z hz)))
  · intro i hi hip z hz
    let D:=(S j).sample.source
    let y:=((criticalIter d (c j))^[i]) (z/A j)
    have hSrc':z/A j∈D.E:=hFitT z hz
    refine ⟨actual_recovered_original_phase_bound hd (hc j) D (S j).physicalBound hSrc' hip.le,?_⟩
    intro he
    have hy:y∈D.E:=by
      have h1:=hFitQ (A j*y) he
      rwa[show A j*y/A j=y by rw[mul_comm,mul_div_cancel_right₀ _ (show A j≠0 from hA j)]] at h1
    exact disjoint_left.1 (D.phase i hi hip) ⟨z/A j,hSrc',rfl⟩ (D.inner hy)
  · exact actual_recovered_link_on_scaled_chart hd (hA j) (hZ j) (S j).sample hPath h0Q hEndj
      (fun z hz=>hFitQ z (subset_closure hz))
end GeneralMultibrot.ActualPrimitiveRecoveredFrameChartTransfer
