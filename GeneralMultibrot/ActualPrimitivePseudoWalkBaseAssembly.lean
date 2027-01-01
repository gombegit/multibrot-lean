/- Corrected-map retained physical walk and normalized source measure.
Literal measurable path geometry stays unchanged; the uniform QR factor
is paid by normalized area and the single Flow energy coefficient.
Recovered new draft, not a checked metric or geometric conclusion. -/
module
public import GeneralMultibrot.ActualPrimitiveWalkRecordAssembly
public import GeneralMultibrot.ActualPrimitivePseudoFullBaseAssembly
public import GeneralMultibrot.ActualPrimitivePseudoNormalizedMeasure
@[expose] public section
/- Exact original draft ActualPrimitivePseudoWalkBaseAssembly.lean; SHA archive retained. -/
section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Classical Finset
open GeneralMultibrot GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitiveCompleteSourceSegment
open GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk GeneralMultibrot.ActualPrimitivePhysicalGapPaths
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.PrimitiveWalkLossFull GeneralMultibrot.ActualPrimitivePseudoFullBaseAssembly
open GeneralMultibrot.ActualPrimitiveWalkBaseData GeneralMultibrot.ActualPrimitiveGapFlowLength
namespace GeneralMultibrot.ActualPrimitivePseudoWalkBaseAssembly
set_option maxHeartbeats 5000000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M:PseudoMarked d p c φ}(O:Outer M)(hd:2≤d)
local notation "n"=>τ*p
local notation "𝒟"=>M.level n
variable {κ w Wout Cerr:ℝ}(A:Arcs p κ w Wout Cerr)
variable {η:ℝ≥0∞}
variable {q:ℕ}{U:Set ℂ}{K:Fin q→Set ℂ}
variable {P:Option (Fin q)→ℂ→ℂ}{h:Option (Fin q)→ℝ}
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)(L:LowSystem H)
    (E:EndExhaustion (U:=U) (K:=K) P h)(e:Fin q≃M.level (τ*p))
variable {Λ:Type}[MeasurableSpace Λ](μ:Measure Λ)[IsFiniteMeasure μ]
variable (hNoAtom:∀ℓ,μ {ℓ}=0)(start:Λ→ZMod p)(g:Λ→ℝ→ℂ)
include hd e start in
def primaryIndex(ℓ:Λ):Fin q:=e.symm ((M.actualTower hd).prim (τ*p) (start ℓ))
variable (W:∀ℓ:Λ,PhysicalWalk (U:=U) (K:=K)
    (e ⁻¹' (range ((M.actualTower hd).prim (τ*p)))) (g ℓ) (primaryIndex (τ:=τ) hd e start ℓ))
variable (proj:Seg H L→Option A.Arc)
variable (hSrc:∀s α,proj s=some α→ A.asrc α=ov (sourceOf H L e s))
    (hTgt:∀s α,proj s=some α→ ∃Y,targetOf H L e s=some Y∧ov Y=A.atgt α)
    (hCard:∀Y α,{s|sourceOf H L e s=Y∧proj s=some α}.encard≤(M.actualTower hd).deg d (τ*p) Y)
variable (hSmooth:∀ℓ,DifferentiableOn ℝ (g ℓ) (Ioo (0:ℝ) 1))
variable (F:Flow μ (η⁻¹ • volume.restrict U) (ENNReal.ofReal κ))
variable (hFpos:∀ℓ t,t∈Ioo (0:ℝ) 1→ g ℓ t∈U→ F.pos (ℓ,t)=g ℓ t)
    (hFvel:∀ℓ t,t∈Ioo (0:ℝ) 1→ g ℓ t∈U→ F.speed (ℓ,t)=‖deriv (g ℓ) t‖ₑ)

/-- The integral along the *affine height normalization* of a
retained physical source gap. All metrics are plane metrics. -/
def normalizedLen (ρ:ℂ→ℝ≥0∞)(ℓ:Λ)(j:Fin ((W ℓ).n)):ℝ≥0∞:=
  ∫⁻t in Ioo (0:ℝ) 1,ρ (g ℓ ((W ℓ).left j+t*((W ℓ).right j-(W ℓ).left j)))*
    ‖deriv (fun u:ℝ=>g ℓ ((W ℓ).left j+u*((W ℓ).right j-(W ℓ).left j))) t‖ₑ

include hSmooth hFpos hFvel in
lemma actual_normalized_walk_len (ℓ:Λ)(j:Fin ((W ℓ).n))(ρ:ℂ→ℝ≥0∞)(hρ:Measurable ρ)
    (hLen:1≤normalizedLen (hd:=hd) (e:=e) (start:=start) (g:=g) (W:=W) ρ ℓ j):
    1≤F.len ρ ℓ (piece e (primaryIndex (τ:=τ) hd e start) g W ℓ j):=by
  have hLR:0<(W ℓ).left j∧(W ℓ).left j<(W ℓ).right j∧(W ℓ).right j<1:=(W ℓ).bounds j
  have hIn(t:ℝ)(ht:t∈Ioo ((W ℓ).left j) ((W ℓ).right j)):g ℓ t∈U:=by
    let s:ℝ:=(t-(W ℓ).left j)/((W ℓ).right j-(W ℓ).left j)
    have hs:0<s:=div_pos (sub_pos.2 ht.1) (sub_pos.2 hLR.2.1)
    have hs1:s<1:= (div_lt_one (sub_pos.2 hLR.2.1)).2 (by linarith [ht.2])
    let z:unitInterval:=⟨s,hs.le,hs1.le⟩
    have hz0:z≠0:=fun he=>hs.ne' (congrArg Subtype.val he)
    have hz1:z≠1:=fun he=>hs1.ne (congrArg Subtype.val he)
    have hEq:(W ℓ).left j+(z:ℝ)*((W ℓ).right j-(W ℓ).left j)=t:=by
      change (W ℓ).left j+(t-(W ℓ).left j)/((W ℓ).right j-(W ℓ).left j)*((W ℓ).right j-(W ℓ).left j)=t
      rw [div_mul_cancel₀ _ (sub_ne_zero.2 hLR.2.1.ne')];ring
    have hm:=((W ℓ).seg j).inner z hz0 hz1
    rw [((W ℓ).seg j).eq z,hEq] at hm
    exact hm.1
  have hPt(t:ℝ)(ht:t∈Ioo ((W ℓ).left j) ((W ℓ).right j)):t∈Ioo (0:ℝ) 1:=⟨hLR.1.trans ht.1,ht.2.trans hLR.2.2⟩
  have hPiece:piece e (primaryIndex (τ:=τ) hd e start) g W ℓ j=Ioo ((W ℓ).left j) ((W ℓ).right j):=by unfold piece;rw [dif_pos j.isLt]
  rw [hPiece]
  exact actual_normalized_gap_to_flow_length F ℓ (hSmooth ℓ) hLR.1.le hLR.2.1 hLR.2.2.le subset_rfl
    (fun t ht=>hFpos ℓ t (hPt t ht) (hIn t ht)) (fun t ht=>hFvel ℓ t (hPt t ht) (hIn t ht)) hρ hLen

variable (hMass:A.horiz-1≤μ.real univ)(hWidth:∀i,w/((d:ℝ)*κ)≤A.lw i)
variable (hEndMetric:∀(Y:M.level (τ*p))(J:Finset A.Arc),(∀α∈J,A.asrc α=ov Y)→
  ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻ y,ρ y^2 ∂(η⁻¹ • (volume:Measure ℂ)))≤ENNReal.ofReal
    ((M.actualTower hd).deg d (τ*p) Y*(A.lw (ov Y)-∑α∈J,A.X α+2*#J+2))∧
    ∀ℓ:Λ,∀j:Fin ((W ℓ).n),e ((W ℓ).src j)=Y→
      (∀α∈J,proj (actualSeg H L E e (primaryIndex (τ:=τ) hd e start) g W ℓ j)≠some α)→
      1≤normalizedLen (hd:=hd) (e:=e) (start:=start) (g:=g) (W:=W) ρ ℓ j)
variable (hSelMetric:∀s:Seg H L,∀α,proj s=some α→
  ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻ y,ρ y^2 ∂(η⁻¹ • (volume:Measure ℂ)))≤ENNReal.ofReal (A.X α+3)∧
    ∀ℓ:Λ,∀j:Fin ((W ℓ).n),actualSeg H L E e (primaryIndex (τ:=τ) hd e start) g W ℓ j=s→
      1≤normalizedLen (hd:=hd) (e:=e) (start:=start) (g:=g) (W:=W) ρ ℓ j)

include hNoAtom hSrc hTgt hCard hSmooth hFpos hFvel hEndMetric in
def actual_walk_leaf_geometry : ActualLeafGeometry (τ:=τ) (M:=M) hd A where
  Seg:=Seg H L
  sSrc:=sourceOf H L e
  sTgt:=targetOf H L e
  proj:=proj
  proj_src:=hSrc
  proj_tgt:=hTgt
  lift_card:=hCard
  Leaf:=Λ
  mLeaf:=inferInstance
  μ:=μ
  finμ:=inferInstance
  noatom:=hNoAtom
  start:=start
  slen:=fun ℓ=>(W ℓ).n
  slen_pos:=fun ℓ=>(W ℓ).pos
  seg:=actualSeg H L E e (primaryIndex (τ:=τ) hd e start) g W
  seg_start:=fun ℓ=>(actual_start H L E e (primaryIndex (τ:=τ) hd e start) g W ℓ).trans (e.apply_symm_apply _)
  chain:=actual_chain H L E e (primaryIndex (τ:=τ) hd e start) g W
  trim:=fun ℓ j hj hN i he=>
    actual_trim H L E e (primaryIndex (τ:=τ) hd e start) g W ℓ j (by omega) hN ⟨i,he.symm⟩
  piece:=piece e (primaryIndex (τ:=τ) hd e start) g W
  piece_meas:=actual_piece_meas e (primaryIndex (τ:=τ) hd e start) g W
  piece_sub:=actual_piece_sub e (primaryIndex (τ:=τ) hd e start) g W
  piece_disj:=actual_piece_disj e (primaryIndex (τ:=τ) hd e start) g W
  UN:=ℂ
  mUN:=inferInstance
  AN:=η⁻¹ • volume.restrict U
  flow:=F
  end_metric:=by
    intro Y J hJ
    obtain ⟨ρ,hρ,hA,hL⟩:=hEndMetric Y J hJ
    refine ⟨ρ,hρ,(lintegral_mono' (show (η⁻¹ • (volume:Measure ℂ).restrict U)≤η⁻¹ • volume from by
        rw [Measure.le_iff']
        intro S
        simp only [Measure.smul_apply, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (Measure.le_iff'.mp Measure.restrict_le_self S) (by positivity)) le_rfl).trans hA,?_⟩
    intro ℓ j hj hY hO
    apply actual_normalized_walk_len (hd:=hd) (e:=e) (μ:=μ) (start:=start) (g:=g) (W:=W) (hSmooth:=hSmooth) (F:=F) (hFpos:=hFpos) (hFvel:=hFvel) ℓ ⟨j,hj⟩ ρ hρ
    have hY':e ((W ℓ).src ⟨j,hj⟩)=Y:= (actualSeg_source H L E e (primaryIndex (τ:=τ) hd e start) g W ℓ j hj).symm.trans hY
    exact hL ℓ ⟨j,hj⟩ hY' hO

include O hNoAtom hSrc hTgt hCard hSmooth hFpos hFvel hEndMetric hMass hWidth hSelMetric in
/-- The literal physical retained walks, exact quotient classes and
genuine physical metric tests assemble the source Base/LeafExtra.
Galois geometry is intentionally *not* asserted by this construction. -/
theorem actual_walk_base_and_extra {D:ℕ}(hD:d^τ≤D):
    ∃B:Base p τ D κ w Wout Cerr,Nonempty (PrimitiveLeafExtra d B):=by
  let G:=actual_walk_leaf_geometry hd A H L E e μ hNoAtom start g W proj hSrc hTgt hCard hSmooth F hFpos hFvel hEndMetric
  let B:=actual_full_base O hd A hD G
  refine ⟨B,⟨⟨?_,hMass,?_,?_⟩⟩⟩
  · exact hWidth
  · intro ℓ Y hY
    obtain ⟨i,hi⟩:=actual_terminal H L E e (primaryIndex (τ:=τ) hd e start) g W ℓ Y hY
    exact ⟨i,hi.symm⟩
  · intro s α hSel
    obtain ⟨ρ,hρ,hArea,hTest⟩:=hSelMetric s α hSel
    refine ⟨ρ,hρ,(lintegral_mono' (show (η⁻¹ • (volume:Measure ℂ).restrict U)≤η⁻¹ • volume from by
        rw [Measure.le_iff']
        intro S
        simp only [Measure.smul_apply, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (Measure.le_iff'.mp Measure.restrict_le_self S) (by positivity)) le_rfl).trans hArea,?_⟩
    intro ℓ j hj hEq
    exact actual_normalized_walk_len (hd:=hd) (e:=e) (μ:=μ) (start:=start) (g:=g) (W:=W) (hSmooth:=hSmooth) (F:=F) (hFpos:=hFpos) (hFvel:=hFvel) ℓ ⟨j,hj⟩ ρ hρ (hTest ℓ ⟨j,hj⟩ hEq)
end GeneralMultibrot.ActualPrimitivePseudoWalkBaseAssembly
end
