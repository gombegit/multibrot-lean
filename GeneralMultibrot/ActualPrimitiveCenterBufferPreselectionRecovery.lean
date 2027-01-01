/- RECONSTRUCTED AFTER CLOUD RECOVERY — not kernel checked.
Actual finite center disk buffers must be chosen BEFORE refining the
physical source contours. The only approach hypothesis is the exact
marked target-to-center end neighborhood transport (to be instantiated
by EndTo, not presumed for arbitrary marks). -/
module
public import GeneralMultibrot.PrimitiveFiniteCollars
public import GeneralMultibrot.ActualPrimitiveUniformCoreCutoff
public import GeneralMultibrot.ActualPrimitiveRefinedDiskEquivalence
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.PrimitiveFiniteCollars
open GeneralMultibrot.PrimitiveActualMarkedTower
open GeneralMultibrot.ActualPrimitiveOriginalCoreComponents
open GeneralMultibrot.ActualPrimitiveUniformCoreCutoff GeneralMultibrot.ActualPrimitiveRefinedDiskEquivalence
namespace GeneralMultibrot.ActualPrimitiveCenterBufferPreselectionRecovery
set_option Elab.async false
set_option maxHeartbeats 2600000

/-- True independent finite broad center collars, and their actual
source-end neighborhoods chosen using marked proper end transport. -/
structure Buffer {ι:Type*}(D K:ι→Set ℂ)(g:ℂ→ℂ) where
  E:ι→(ℂ≃ₜℂ)
  r:ι→ℝ
  rpos:∀i,1<r i
  coreEq:∀i,E i '' closedBall 0 1=D i
  disjoint:Pairwise (Disjoint on fun i=>E i ''closedBall 0 (r i))
  V:ι→Set ℂ
  Vopen:∀i,IsOpen (V i)
  Vcore:∀i,K i⊆V i
  inverseV:∀i,∀z∈V i\K i,g z∈E i ''ball 0 (r i)

/-- No quantitative condition on degree/period is needed for the finite
choice of sufficiently fine source contours. The broad collar choice is
made in the actual defining center plane. -/
theorem actual_center_buffer {ι:Type*}[Finite ι](D K:ι→Set ℂ)(g:ℂ→ℂ)
    (hD:∀i,IsCompact (D i))(hDis:Pairwise (Disjoint on D))
    (hChart:∀i,∃E:ℂ≃ₜℂ,E ''closedBall 0 1=D i)
    (hEnd:∀i,∀O:Set ℂ,IsOpen O→D i⊆O→∃V:Set ℂ,
      IsOpen V∧K i⊆V∧∀z∈V\K i,g z∈O):
    Nonempty (Buffer D K g):=by
  classical
  choose E hE using hChart
  obtain ⟨r,hr,hOuter⟩:=actual_disjoint_outer_disks D E hD
    (fun i j hij=>hDis hij) (fun i=>(hE i).symm)
  have hChoice(i:ι):∃V:Set ℂ,IsOpen V∧K i⊆V∧
      ∀z∈V\K i,g z∈E i ''ball 0 (r i):=by
    apply hEnd i _ ((E i).isOpenMap _ isOpen_ball)
    rw [←hE i]
    exact image_mono (closedBall_subset_ball (hr i))
  choose V hVo hVk hInv using hChoice
  exact ⟨⟨E,r,hr,hE,fun i j hij=>hOuter i j hij,V,hVo,hVk,hInv⟩⟩

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{M:ℕ→Marked d p c}
variable (R:RefiningMarks M)(hd:2≤d)
variable [Fintype ↥(Marked.level (M 0) (τ*p))]
variable {T:Type*}[Finite T](L:T→Set ↥(Marked.level (M 0) (τ*p)))
variable (O:∀t:T,↥(L t)→Set ℂ)
variable (hO:∀t i,IsOpen (O t i))
variable (hCore:∀t i,originalCore i.val⊆O t i)
variable (extra:↥(Marked.level (M 0) (τ*p))→Set ℂ)(hExtra:∀Y,IsOpen (extra Y))
variable (hExtraCore:∀Y,originalCore Y⊆extra Y)

def simultaneousNeighborhood (Y:↥(Marked.level (M 0) (τ*p))):Set ℂ:=
  extra Y∩⋂t:T,⋂h:Y∈L t,O t ⟨Y,h⟩

include hO hExtra in
theorem simultaneousNeighborhood_open(Y:↥(Marked.level (M 0) (τ*p))):
    IsOpen (simultaneousNeighborhood L O extra Y):=
  (hExtra Y).inter (isOpen_iInter_of_finite fun t=>isOpen_iInter_of_finite fun h=>hO t ⟨Y,h⟩)

include hCore hExtraCore in
theorem original_subset_simultaneous(Y:↥(Marked.level (M 0) (τ*p))):
    originalCore Y⊆simultaneousNeighborhood L O extra Y:=by
  intro z hz
  exact ⟨hExtraCore Y hz,mem_iInter.2 (fun t=>mem_iInter.2 fun h=>hCore t ⟨Y,h⟩ hz)⟩

include hO hExtra hCore hExtraCore hd R in
/-- Uniform in the finite original label configuration, not a universal
geometric cutoff: every later contour is contained in every preselected
actual buffer of that same original core, including an extra physical
base-domain restriction. -/
theorem actual_all_center_buffers_before_refinement:
    ∃m₀:ℕ,∀m≥m₀,∀Y:↥(Marked.level (M 0) (τ*p)),∀x (hx:x∈originalCore Y),
      closure (refinedDisk R Y x hx m).val⊆extra Y ∧
      ∀t:T,∀h:Y∈L t,closure (refinedDisk R Y x hx m).val⊆O t ⟨Y,h⟩:=by
  classical
  have hN(Y:↥(Marked.level (M 0) (τ*p))):(originalCore Y).Nonempty:=((actual_original_inverse_core R hd Y).2.2.2.1).nonempty
  choose x hx using hN
  choose m₀ hm₀ using fun Y:↥(Marked.level (M 0) (τ*p))=>actual_refined_disk_eventually_inside R hd Y (x Y) (hx Y)
    (simultaneousNeighborhood_open L O hO extra hExtra Y)
    (original_subset_simultaneous L O hCore extra hExtraCore Y)
  let N:=∑Y,m₀ Y
  refine ⟨N,?_⟩
  intro m hm Y y hy
  have hN':m₀ Y≤N:=Finset.single_le_sum (fun i _=>Nat.zero_le (m₀ i)) (Finset.mem_univ Y)
  have hIn:=hm₀ Y m (hN'.trans hm)
  have hEq:refinedDisk R Y y hy m=refinedDisk R Y (x Y) (hx Y) m:=by
    -- Literal same original core => same refined component. This is the
    -- already established finite original/refined equivalence.
    obtain ⟨E,hE,_⟩:=actual_refined_disks_equiv (τ:=τ) R hd m
    rw [(hE Y).2.2.2 y hy,(hE Y).2.2.2 (x Y) (hx Y)]
  rw [←hEq] at hIn
  exact ⟨fun z hz=>(hIn hz).1,fun t h z hz=>mem_iInter.1 (mem_iInter.1 (hIn hz).2 t) h⟩
end GeneralMultibrot.ActualPrimitiveCenterBufferPreselectionRecovery
