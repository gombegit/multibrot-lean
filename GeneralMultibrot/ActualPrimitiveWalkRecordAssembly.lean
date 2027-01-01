/- Actual physical retained walk to literal Base and LeafExtra record assembly. -/
module
public import GeneralMultibrot.ActualPrimitiveRetainedAssemblyRecovery
public import GeneralMultibrot.ActualPrimitiveFullBaseAssembly
public import GeneralMultibrot.PrimitiveWalkLossFullD
public import GeneralMultibrot.ActualPrimitiveOmittedGapChain
@[expose] public section
/- Exact original draft ActualPrimitiveWalkBaseData.lean; SHA archive retained. -/
section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitiveCompleteSourceSegment
open GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk GeneralMultibrot.ActualPrimitivePhysicalGapPaths
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualMarkedCover
open GeneralMultibrot.PrimitiveActualBaseMonodromy GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.PrimitiveWalkLossFull
namespace GeneralMultibrot.ActualPrimitiveWalkBaseData
set_option maxHeartbeats 3000000
variable {q:ℕ}{U:Set ℂ}{K:Fin q→Set ℂ}
variable {P:Option (Fin q)→ℂ→ℂ}{h:Option (Fin q)→ℝ}
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)(L:LowSystem H)
    (E:EndExhaustion (U:=U) (K:=K) P h)

variable {D B Λ:Type}{Prim' : Set D}(e:Fin q≃D)
variable (i:Λ→Fin q)(g:Λ→ℝ→ℂ)
local notation "Prim"=>e ⁻¹' Prim'
variable (W:∀ℓ:Λ,PhysicalWalk (U:=U) (K:=K) (e ⁻¹' Prim') (g ℓ) (i ℓ))

/-- Literal completion and nontriviality of every retained physical gap. -/
def walkSegment (ℓ:Λ)(j:Fin ((W ℓ).n)):GenuineSegment H L:=
  actual_completed_source_segment H L E ((W ℓ).seg j).γ ((W ℓ).seg j).inner
    ((W ℓ).src j) ((W ℓ).tgt j) ((W ℓ).seg j).start ((W ℓ).seg j).finish ((W ℓ).seg j).nontriv

lemma walkSegment_src(ℓ:Λ)(j:Fin ((W ℓ).n)):(walkSegment H L E e i g W ℓ j).src=(W ℓ).src j:=rfl
lemma walkSegment_tgt(ℓ:Λ)(j:Fin ((W ℓ).n)):(walkSegment H L E e i g W ℓ j).tgt=(W ℓ).tgt j:=rfl

def index (ℓ:Λ)(j:ℕ):Fin ((W ℓ).n):=
  if hj:j<(W ℓ).n then ⟨j,hj⟩ else ⟨0,(W ℓ).pos⟩

@[simp] lemma index_eq (ℓ:Λ){j:ℕ}(hj:j<(W ℓ).n):index e i g W ℓ j=⟨j,hj⟩:=dif_pos hj

def actualSeg(ℓ:Λ)(j:ℕ):Seg H L:=
  mk H L (walkSegment H L E e i g W ℓ (index e i g W ℓ j))

def sourceOf(s:Seg H L):D:=e (src H L s)
def targetOf(s:Seg H L):Option D:=(tgt H L s).map e
def piece(ℓ:Λ)(j:ℕ):Set ℝ:=
  if hj:j<(W ℓ).n then Ioo ((W ℓ).left ⟨j,hj⟩) ((W ℓ).right ⟨j,hj⟩) else ∅

@[simp] theorem actualSeg_source (ℓ:Λ)(j:ℕ)(hj:j<(W ℓ).n):
    sourceOf H L e (actualSeg H L E e i g W ℓ j)=e ((W ℓ).src ⟨j,hj⟩):=by
  rw [actualSeg,index_eq e i g W ℓ hj] <;> rfl
@[simp] theorem actualSeg_target (ℓ:Λ)(j:ℕ)(hj:j<(W ℓ).n):
    targetOf H L e (actualSeg H L E e i g W ℓ j)=((W ℓ).tgt ⟨j,hj⟩).map e:=by
  rw [actualSeg,index_eq e i g W ℓ hj] <;> rfl

theorem actual_start (ℓ:Λ):sourceOf H L e (actualSeg H L E e i g W ℓ 0)=e (i ℓ):=by
  rw [actualSeg_source H L E e i g W ℓ 0 (W ℓ).pos,(W ℓ).first]

theorem actual_chain (ℓ:Λ)(j:ℕ)(hj:j+1<(W ℓ).n):
    targetOf H L e (actualSeg H L E e i g W ℓ j)=some (sourceOf H L e (actualSeg H L E e i g W ℓ (j+1))):=by
  have hj':j<(W ℓ).n:=by omega
  rw [actualSeg_target H L E e i g W ℓ j hj',actualSeg_source H L E e i g W ℓ (j+1) hj,
    (W ℓ).chain ⟨j,hj'⟩ ⟨j+1,hj⟩ rfl] <;> rfl

theorem actual_trim (ℓ:Λ)(j:ℕ)(hj:0<j)(hj':j<(W ℓ).n):
    sourceOf H L e (actualSeg H L E e i g W ℓ j)∉Prim':=by
  rw [actualSeg_source H L E e i g W ℓ j hj']
  exact (W ℓ).trim ⟨j,hj'⟩ hj

/-- A terminating retained walk actually reaches the outer
component or another primary source disk. -/
theorem actual_terminal (ℓ:Λ)(Y:D)
    (hY:targetOf H L e (actualSeg H L E e i g W ℓ ((W ℓ).n-1))=some Y):Y∈Prim':=by
  have h:(W ℓ).n-1<(W ℓ).n:=by have:= (W ℓ).pos;omega
  rw [actualSeg_target H L E e i g W ℓ _ h] at hY
  rcases (W ℓ).terminal with hO|⟨j,hP,hEq⟩
  · rw [hO] at hY;cases hY
  · rw [hEq] at hY
    exact Option.some.inj hY ▸ hP

theorem actual_piece_meas (ℓ:Λ)(j:ℕ):MeasurableSet (piece e i g W ℓ j):=by
  unfold piece;split_ifs;exact measurableSet_Ioo;exact MeasurableSet.empty

theorem actual_piece_sub (ℓ:Λ)(j:ℕ):piece e i g W ℓ j⊆Ioo (0:ℝ) 1:=by
  unfold piece
  split_ifs with hj
  · exact Ioo_subset_Ioo ((W ℓ).bounds ⟨j,hj⟩).1.le ((W ℓ).bounds ⟨j,hj⟩).2.2.le
  · exact empty_subset _

theorem actual_piece_disj (ℓ:Λ)(j k:ℕ)(hj:j<(W ℓ).n)(hk:k<(W ℓ).n)(hne:j≠k):
    Disjoint (piece e i g W ℓ j) (piece e i g W ℓ k):=by
  unfold piece;rw [dif_pos hj,dif_pos hk]
  apply disjoint_left.2
  intro u hu hv
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · have hh: (W ℓ).right ⟨j,hj⟩≤(W ℓ).left ⟨k,hk⟩:=(W ℓ).order _ _ hlt
    exact not_lt_of_ge hh (hv.1.trans hu.2)
  · have hh:(W ℓ).right ⟨k,hk⟩≤(W ℓ).left ⟨j,hj⟩:=(W ℓ).order _ _ hlt
    exact not_lt_of_ge hh (hu.1.trans hv.2)
end GeneralMultibrot.ActualPrimitiveWalkBaseData
end

/- Exact original draft ActualPrimitiveWalkBaseAssembly.lean; SHA archive retained. -/
section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Classical Finset
open GeneralMultibrot GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitiveCompleteSourceSegment
open GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk GeneralMultibrot.ActualPrimitivePhysicalGapPaths
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualMarkedCover
open GeneralMultibrot.PrimitiveActualBaseMonodromy GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.PrimitiveWalkLossFull GeneralMultibrot.ActualPrimitiveFullBaseAssembly
open GeneralMultibrot.ActualPrimitiveWalkBaseData GeneralMultibrot.ActualPrimitiveGapFlowLength
namespace GeneralMultibrot.ActualPrimitiveWalkBaseAssembly
set_option maxHeartbeats 5000000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{M:Marked d p c}(O:Outer M)(hd:2≤d)
local notation "n"=>τ*p
local notation "𝒟"=>M.level n
variable {w Wout Cerr:ℝ}(A:Arcs p 1 w Wout Cerr)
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
variable (F:Flow μ (volume.restrict U) (ENNReal.ofReal (1:ℝ)))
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

variable (hMass:A.horiz-1≤μ.real univ)(hWidth:∀i,w/(d:ℝ)≤A.lw i)
variable (hEndMetric:∀(Y:M.level (τ*p))(J:Finset A.Arc),(∀α∈J,A.asrc α=ov Y)→
  ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻ y,ρ y^2)≤ENNReal.ofReal
    ((M.actualTower hd).deg d (τ*p) Y*(A.lw (ov Y)-∑α∈J,A.X α+2*#J+2))∧
    ∀ℓ:Λ,∀j:Fin ((W ℓ).n),e ((W ℓ).src j)=Y→
      (∀α∈J,proj (actualSeg H L E e (primaryIndex (τ:=τ) hd e start) g W ℓ j)≠some α)→
      1≤normalizedLen (hd:=hd) (e:=e) (start:=start) (g:=g) (W:=W) ρ ℓ j)
variable (hSelMetric:∀s:Seg H L,∀α,proj s=some α→
  ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻ y,ρ y^2)≤ENNReal.ofReal (A.X α+3)∧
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
  AN:=volume.restrict U
  flow:=F
  end_metric:=by
    intro Y J hJ
    obtain ⟨ρ,hρ,hA,hL⟩:=hEndMetric Y J hJ
    refine ⟨ρ,hρ,(lintegral_mono' Measure.restrict_le_self le_rfl).trans hA,?_⟩
    intro ℓ j hj hY hO
    apply actual_normalized_walk_len (hd:=hd) (e:=e) (μ:=μ) (start:=start) (g:=g) (W:=W) (hSmooth:=hSmooth) (F:=F) (hFpos:=hFpos) (hFvel:=hFvel) ℓ ⟨j,hj⟩ ρ hρ
    have hY':e ((W ℓ).src ⟨j,hj⟩)=Y:= (actualSeg_source H L E e (primaryIndex (τ:=τ) hd e start) g W ℓ j hj).symm.trans hY
    exact hL ℓ ⟨j,hj⟩ hY' hO

include O hNoAtom hSrc hTgt hCard hSmooth hFpos hFvel hEndMetric hMass hWidth hSelMetric in
/-- The literal physical retained walks, exact quotient classes and
genuine physical metric tests assemble the source Base/LeafExtra.
Galois geometry is intentionally *not* asserted by this construction. -/
theorem actual_walk_base_and_extra {D:ℕ}(hD:d^τ≤D):
    ∃B:Base p τ D 1 w Wout Cerr,Nonempty (PrimitiveLeafExtra d B):=by
  let G:=actual_walk_leaf_geometry hd A H L E e μ hNoAtom start g W proj hSrc hTgt hCard hSmooth F hFpos hFvel hEndMetric
  let B:=actual_full_base O hd A hD G
  refine ⟨B,⟨⟨?_,hMass,?_,?_⟩⟩⟩
  · intro i
    change w/((d:ℝ)*1)≤A.lw i
    simpa using hWidth i
  · intro ℓ Y hY
    obtain ⟨i,hi⟩:=actual_terminal H L E e (primaryIndex (τ:=τ) hd e start) g W ℓ Y hY
    exact ⟨i,hi.symm⟩
  · intro s α hSel
    obtain ⟨ρ,hρ,hArea,hTest⟩:=hSelMetric s α hSel
    refine ⟨ρ,hρ,(lintegral_mono' Measure.restrict_le_self le_rfl).trans hArea,?_⟩
    intro ℓ j hj hEq
    exact actual_normalized_walk_len (hd:=hd) (e:=e) (μ:=μ) (start:=start) (g:=g) (W:=W) (hSmooth:=hSmooth) (F:=F) (hFpos:=hFpos) (hFvel:=hFvel) ℓ ⟨j,hj⟩ ρ hρ (hTest ℓ ⟨j,hj⟩ hEq)
end GeneralMultibrot.ActualPrimitiveWalkBaseAssembly
end
