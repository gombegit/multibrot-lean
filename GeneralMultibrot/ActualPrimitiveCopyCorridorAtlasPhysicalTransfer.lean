/- The same finite frame-atlas fit yields actual original OO membership
and eventual strict re-entry of actual corrected recovered sequences.
No second choice of chart or target compactum. -/
module
public import GeneralMultibrot.ActualPrimitiveCommonCopyCorridorFrameAtlas
public import GeneralMultibrot.ActualPrimitivePhysicalFrameAdapter
public import GeneralMultibrot.ActualPrimitiveRecoveredFrameChartTransfer
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveLinkedPaths GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas GeneralMultibrot.ActualPrimitiveCommonCopyCorridorFrameAtlas
open GeneralMultibrot.ActualPrimitiveWeakModelChart GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveChartNorm GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualPrimitiveDegreeOnlyRecoveredFrameLimit GeneralMultibrot.ActualPrimitiveRecoveredFrameChartTransfer
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
namespace GeneralMultibrot.ActualPrimitiveCopyCorridorAtlasPhysicalTransfer
set_option maxHeartbeats 3000000

theorem actual_copy_corridor_original_fit_is_OO {d p:ℕ}(hd:2≤d){A:ℂ→ℂ}{c a:ℂ}
    (hA:A c≠0)(hc:‖c‖<4)(R:MarkedReturnData d p c)
    (hV:R.L.V⊆ball (0:ℂ) 8)
    (hPhase:∀i,0 < i → i<p→Disjoint ((criticalIter d c)^[i] ''R.L.U) R.L.V)
    (hLink:∀W,IsOpen W→littleFill R.L⊆W→Linked d p c W a)
    (L:Frame d (normalizedReturn d p A c))
    (hImage:L.U=(fun z:ℂ=>A c*z) ''R.L.U)
    (hFill:fill L=(fun z:ℂ=>A c*z) ''littleFill R.L)
    (X:CopyCorridorRoomChart d hd)(hFit:CopyCorridorFits L X):
    c∈X.model.openClass d p A X.cap X.Up a:=by
  obtain ⟨hUp,hQ,hKQ,hNear,hCap⟩:=hFit
  have hSrc:∀z∈L.U,z/A c∈R.L.U:=by
    intro z hz
    rw[hImage] at hz
    obtain ⟨w,hw,rfl⟩:=hz
    rwa[show A c*w/A c=w by field_simp]
  have hFitQ:∀z∈closure X.model.Q,z/A c∈R.L.U:=fun z hz=>hSrc z (hQ hz)
  have hFitW:∀z∈closure X.model.W,z/A c∈R.L.U:=
    fun z hz=>hFitQ z (subset_closure (X.model.WQ hz))
  have hNear':X.model.nr d p A c<X.model.R:=
    ((actual_chart_norm_pointwise d p A X.G (closure X.model.W) X.model.Wcompact X.model.gcont c (half_pos X.model.Rpos).le).2
      (fun z hz=>(hNear z hz).le)).trans_lt (half_lt_self X.model.Rpos)
  change _∧_∧_∧_∧_∧_∧_
  refine ⟨hA,hc,hNear',hCap,?_,?_,?_⟩
  · intro z hz
    exact mem_ball_zero_iff.1 (hV ((subset_closure.trans R.L.closureIn) (hFitQ z hz)))
  · intro i hi hip z hz
    let w:=z/A c
    let y:=((criticalIter d c)^[i]) w
    have hw:w∈R.L.U:=hFitW z hz
    have hyV:((criticalIter d c)^[p]) w∈R.L.V:=R.L.maps hw
    have hy8:‖y‖<8:=by
      by_contra! hy
      have hEsc:=escape hd (r:=1) le_rfl (by linarith:‖c‖≤‖y‖)
        (by linarith:1+1≤‖y‖) (p-i)
      simp only[one_pow,one_mul] at hEsc
      have he:((criticalIter d c)^[p-i]) y=((criticalIter d c)^[p]) w:=by
        dsimp[y];rw[←iterate_add_apply,Nat.sub_add_cancel hip.le]
      rw[he] at hEsc
      exact not_lt_of_ge (hy.trans hEsc) (mem_ball_zero_iff.1 (hV hyV))
    refine ⟨hy8,?_⟩
    intro he
    have hU:y∈R.L.U:=by
      have hz:=hFitQ (A c*y) he
      rwa[show A c*y/A c=y by field_simp] at hz
    exact disjoint_left.1 (hPhase i hi hip) ⟨w,hw,rfl⟩ ((subset_closure.trans R.L.closureIn) hU)
  · apply hLink
    · exact X.model.Qopen.preimage (continuous_const.mul continuous_id)
    · intro z hz
      exact hKQ (hFill.symm ▸ mem_image_of_mem (fun w:ℂ=>A c*w) hz)

theorem actual_copy_corridor_recovered_fit_reenters_OO
    {d:ℕ}(hd:2≤d){n:ℕ→ℕ}{c σ Z a:ℕ→ℂ}{K:Set ℂ}{lo Hi ρ r Bcrit C:ℝ}
    (S:∀j,ScaledSample d (n j) (c j) (σ j) (Z j) (a j) K lo Hi ρ r Bcrit C)
    {l:Filter ℕ}
    (hA:∀j,(scalePolynomial d (n j) (σ j)).eval (c j)≠0)
    (hZ:∀j,Z j=criticalOrbit d (c j) (n j+1))
    (hc:∀j,‖c j‖<4)
    {P:ℂ→ℂ}(L:Frame d P)(h0:(0:ℂ)∈fill L)
    (hf:TendstoLocallyUniformlyOn (fun j=>(S j).f) L.source.φ l (ball 0 1))
    (hg:TendstoLocallyUniformlyOn (fun j=>(S j).g) L.target.φ l (ball 0 1))
    (hω:Tendsto (fun j=>(S j).sample.ω) l (𝓝 L.ω))
    (X:CopyCorridorRoomChart d hd)(hFloor:2*(max 1 C*Bcrit)<X.cap)(hFit:CopyCorridorFits L X):
    ∀ᶠ j in l,c j∈X.model.openClass d (n j+1) (fun v=>(scalePolynomial d (n j) (σ j)).eval v) X.cap X.Up (a j):=by
  obtain ⟨hUp,hQ,hKQ,hNear,hCap⟩:=hFit
  have hP0:P 0∈fill L:=by
    intro k
    rw[←iterate_succ_apply]
    exact h0 (k+1)
  exact actual_recovered_frame_transfers_to_chart hd S hA hZ hc L hf hg hω X.model
    (by linarith) X.Upcompact hUp hQ (fun z hz=>(hNear z hz).le) (hKQ hP0)
end GeneralMultibrot.ActualPrimitiveCopyCorridorAtlasPhysicalTransfer
