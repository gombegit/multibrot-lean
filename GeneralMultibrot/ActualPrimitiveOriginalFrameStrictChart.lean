/- Actual original (not corrected) phase-safe frames enter a strict
OO chart at a genuine compact limit. The link is transferred by
literal inclusion of the true filled compactum in the chart target. -/
module
public import GeneralMultibrot.ActualPrimitiveOriginalMarkedFramePhysical
public import GeneralMultibrot.ActualPrimitiveWeakModelChart
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveCenterRadius GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPrimitiveWeakModelChart GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveChartNorm GeneralMultibrot.ActualPrimitiveOOWeakClosure
namespace GeneralMultibrot.ActualPrimitiveOriginalFrameStrictChart
set_option maxHeartbeats 3000000

theorem actual_original_frame_enters_strict_chart
    {ι:Type*}{l:Filter ι}{d:ℕ}(hd:2≤d)
    {p:ι→ℕ}{c a:ι→ℂ}{A:ι→ℂ→ℂ}
    (hA:∀j,A j (c j)≠0)(hc:∀j,‖c j‖<4)
    (R:∀j,MarkedReturnData d (p j) (c j))
    (hV:∀j,(R j).L.V⊆ball (0:ℂ) 8)
    (hPhase:∀j i,0 < i → i<p j→Disjoint ((criticalIter d (c j))^[i] ''(R j).L.U) (R j).L.V)
    (hLink:∀j W,IsOpen W→littleFill (R j).L⊆W→Linked d (p j) (c j) W (a j))
    {G:ℂ→ℂ}{K U:Set ℂ}(X:ModelChart G K U)
    {Up:Set ℂ}(hUp:IsCompact (closure Up))(hUpU:closure Up⊆U)(hQU:closure X.Q⊆U)
    {L:ℝ}(hL:0<L)(hCap:∀z∈closure Up,‖G z‖≤L/4)
    (hConv:TendstoLocallyUniformlyOn (fun j=>normalizedReturn d (p j) (A j) (c j)) G l U)
    (hFit:∀C:Set ℂ,IsCompact C→C⊆U→
      ∀ᶠ j in l,C⊆(fun z:ℂ=>A j (c j)*z) ''(R j).L.U)
    (hFill:∀ᶠ j in l,(fun z:ℂ=>A j (c j)*z) ''littleFill (R j).L⊆X.Q):
    ∀ᶠ j in l,c j∈X.openClass d (p j) (A j) L Up (a j):=by
  have hW:=X.Wmodel
  have hQj:=hFit _ X.Qcompact hQU
  have hUj:=hFit _ hUp hUpU
  have hWConv:∀ᶠ j in l,∀z∈closure X.W,
      dist (G z) (normalizedReturn d (p j) (A j) (c j) z)<X.R/2:=
    Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact X.Wcompact).1 (hConv.mono hW))
      (X.R/2) (half_pos X.Rpos)
  have hUpConv:∀ᶠ j in l,∀z∈closure Up,
      dist (G z) (normalizedReturn d (p j) (A j) (c j) z)<L/4:=
    Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hUp).1 (hConv.mono hUpU))
      (L/4) (by linarith only [hL])
  filter_upwards[hQj,hUj,hWConv,hUpConv,hFill] with j hjQ hjUp hjW hjUC hjK
  let α:=A j (c j)
  have hα:α≠0:=hA j
  have hSrc {z:ℂ}(hz:z∈(fun z:ℂ=>α*z) ''(R j).L.U):z/α∈(R j).L.U:=by
    obtain ⟨w,hw,rfl⟩:=hz
    rwa[show α*w/α=w by field_simp[hα]]
  have hFitQ:∀z∈closure X.Q,z/α∈(R j).L.U:=fun z hz=>hSrc (hjQ hz)
  have hFitW:∀z∈closure X.W,z/α∈(R j).L.U:=
    fun z hz=>hFitQ z (subset_closure (X.WQ hz))
  have hNear:X.nr d (p j) (A j) (c j)<X.R:=
    ((actual_chart_norm_pointwise d (p j) (A j) G (closure X.W) X.Wcompact X.gcont _ (half_pos X.Rpos).le).2
      (fun z hz=>by rw [dist_comm];exact (hjW z hz).le)).trans_lt (half_lt_self X.Rpos)
  change _∧_∧_∧_∧_∧_∧_
  refine ⟨hα,hc j,hNear,?_,?_,?_,?_⟩
  · intro z hz
    have h:=hjUC z hz
    rw[dist_comm,dist_eq_norm] at h
    calc ‖normalizedReturn d (p j) (A j) (c j) z‖
      ≤‖normalizedReturn d (p j) (A j) (c j) z-G z‖+‖G z‖:=norm_le_norm_sub_add _ _
      _<L/2:=by linarith[hCap z hz]
  · intro z hz
    exact mem_ball_zero_iff.1 (hV j ((subset_closure.trans (R j).L.closureIn) (hFitQ z hz)))
  · intro i hi hip z hz
    let w:=z/α
    let y:=((criticalIter d (c j))^[i]) w
    have hw:w∈(R j).L.U:=hFitW z hz
    have hyV:((criticalIter d (c j))^[p j]) w∈(R j).L.V:=(R j).L.maps hw
    have hy8:‖y‖<8:=by
      by_contra! hy
      have hEsc:=escape hd (r:=1) le_rfl (by linarith[hc j]:‖c j‖≤‖y‖)
        (by linarith:1+1≤‖y‖) (p j-i)
      simp only[one_pow,one_mul] at hEsc
      have he:((criticalIter d (c j))^[p j-i]) y=((criticalIter d (c j))^[p j]) w:=by
        dsimp[y];rw[←iterate_add_apply,Nat.sub_add_cancel hip.le]
      rw[he] at hEsc
      exact not_lt_of_ge (hy.trans hEsc) (mem_ball_zero_iff.1 (hV j hyV))
    refine ⟨hy8,?_⟩
    intro he
    have hU:y∈(R j).L.U:=by
      have hz:=hFitQ (α*y) he
      rwa[show α*y/α=y by field_simp[hα]] at hz
    exact disjoint_left.1 (hPhase j i hi hip) ⟨w,hw,rfl⟩
      ((subset_closure.trans (R j).L.closureIn) hU)
  · apply hLink j
    · exact X.Qopen.preimage (continuous_const.mul continuous_id)
    · intro z hz
      exact hjK ⟨z,hz,rfl⟩
end GeneralMultibrot.ActualPrimitiveOriginalFrameStrictChart
