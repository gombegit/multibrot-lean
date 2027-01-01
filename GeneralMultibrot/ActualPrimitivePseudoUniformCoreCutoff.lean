/- Uniform finite true corrected source cutoff after ALL core metric
tests are chosen. Each fine source closure lies in its literal
original compact core's prescribed physical neighborhood. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoOriginalCoreComponents
public import GeneralMultibrot.ActualPrimitivePseudoThinLiftCount
public import Mathlib.Topology.Separation.Connected
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualPrimitivePseudoMarkedTower
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked
open GeneralMultibrot.ActualPrimitivePseudoOriginalCoreComponents
open GeneralMultibrot.ActualPrimitivePseudoRegularCover
open GeneralMultibrot.ActualPrimitivePseudoRefinement GeneralMultibrot.ActualPrimitivePseudoThinLiftCount
namespace GeneralMultibrot.ActualPrimitivePseudoUniformCoreCutoff
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M:ℕ→PseudoMarked d p c φ}(R:RefiningPseudoMarks M)(hd:2≤d)
local notation "N₀"=>τ*p
local notation "F"=>(criticalIter d c∘φ)^[N₀]

def pseudoRefinedDisk (Y:(M 0).level N₀)(x:ℂ)(hx:x∈pseudoOriginalCore Y)(m:ℕ): (M m).level N₀:=
  ⟨connectedComponentIn ((M m).pre N₀ ((M 0).over Y)) x,⟨(M 0).over Y,x,core_mem R m ((M 0).over Y) hx.2,rfl⟩⟩

include hd in
/-- The actual nested inverse disks from any given point of the
original compact core converge in the strong upper Hausdorff sense. -/
theorem actual_pseudo_refined_disk_eventually_inside (Y:(M 0).level N₀)(x:ℂ)(hx:x∈pseudoOriginalCore Y)
    {O:Set ℂ}(hO:IsOpen O)(hKO:pseudoOriginalCore Y⊆O):
    ∃m₀,∀m≥m₀,closure (pseudoRefinedDisk R Y x hx m).val⊆O:=by
  let j:=(M 0).over Y
  let A:ℕ→Set ℂ:=fun m=>closure (pseudoRefinedDisk R Y x hx m).val
  have hxM(m:ℕ):x∈(M m).pre N₀ j:=core_mem R m j hx.2
  have hC0:(pseudoRefinedDisk R Y x hx 0).val=Y.val:=by
    obtain ⟨i,z,hz,hY⟩:=Y.property
    have hOv:(M 0).over Y=i:=((M 0).actual_over_iff hd Y i).2 (by rw [hY];exact (M 0).actual_iterate_component_onto hd N₀ i z hz)
    change connectedComponentIn ((M 0).pre N₀ ((M 0).over Y)) x=Y.val
    rw [hOv,hY]
    exact (connectedComponentIn_eq (hY ▸ hx.1)).symm
  have hN(m:ℕ):A (m+1)⊆(pseudoRefinedDisk R Y x hx m).val:=actual_pseudo_refinement_closed_component hd (R.refine_closed m) j (hxM (m+1))
  have hNest:Antitone A:=antitone_nat_of_succ_le (fun m=>(hN m).trans subset_closure)
  have hAc(m:ℕ):IsCompact (A m):=((M m).level_geometry hd N₀ (pseudoRefinedDisk R Y x hx m)).2.1.isCompact_closure
  have hQ:(⋂m,A m)=pseudoOriginalCore Y:=by
    ext z;constructor
    · intro hz
      have hY:z∈Y.val:=hC0 ▸ hN 0 (mem_iInter.1 hz 1)
      have hK:F z∈(M 0).K j:=by
        rw [←R.exact_core j]
        exact mem_iInter.2 fun m=>(show MapsTo F (pseudoRefinedDisk R Y x hx m).val ((M m).B j) from connectedComponentIn_subset _ _).closure
          (iterate_proper (c:=c) (φ:=φ) hd N₀).continuous (mem_iInter.1 hz m)
      exact ⟨hY,hK⟩
    · intro hz;apply mem_iInter.2;intro m
      have hSub:∀i,(M m).B i⊆(M 0).B i:=fun i=>B_antitone R i (Nat.zero_le m)
      have hEq:(pseudoRefinedDisk R Y x hx 0).val∩(M m).pre N₀ j=(pseudoRefinedDisk R Y x hx m).val:=
        actual_pseudo_refinement_component_intersection hd hSub N₀ j (hxM m)
      exact subset_closure (hEq ▸ ⟨hC0.symm ▸ hz.1,core_mem R m j hz.2⟩)
  have hExist:∃m,A m⊆O:=by
    by_contra! hn
    let B:ℕ→Set ℂ:=fun m=>A m\O
    have hBnon(m:ℕ):(B m).Nonempty:=by
      by_contra he
      apply hn m
      intro z hz
      by_contra hnz
      exact he ⟨z,hz,hnz⟩
    have hBc(m:ℕ):IsCompact (B m):=(hAc m).diff hO
    have hBN(m:ℕ):B (m+1)⊆B m:=fun z hz=>⟨hNest (Nat.le_succ m) hz.1,hz.2⟩
    obtain ⟨z,hz⟩:=IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed B hBN hBnon (hBc 0) (fun m=>(hBc m).isClosed)
    have hzQ:z∈pseudoOriginalCore Y:=hQ ▸ mem_iInter.2 (fun m=>(mem_iInter.1 hz m).1)
    exact (mem_iInter.1 hz 0).2 (hKO hzQ)
  obtain ⟨m₀,hm₀⟩:=hExist
  exact ⟨m₀,fun m hm=>(hNest hm).trans hm₀⟩

include hd in
/-- Every genuine refined inverse disk is precisely the corresponding
component of the OLD actual disk intersected with the smaller
preimage. The old compact core is contained in the refined component,
so the same core's selected anchor can always be used. -/
theorem actual_pseudo_refined_disk_has_old_core (m:ℕ)(W:(M m).level N₀):
    ∃Y:(M 0).level N₀,(M 0).over Y=(M m).over W∧(∀x (hx:x∈pseudoOriginalCore Y),pseudoRefinedDisk R Y x hx m=W):=by
  obtain ⟨i,z,hz,hW⟩:=W.property
  have hOv:(M m).over W=i:=((M m).actual_over_iff hd W i).2 (by rw [hW];exact (M m).actual_iterate_component_onto hd N₀ i z hz)
  have hSub:∀j,(M m).B j⊆(M 0).B j:=fun j=>B_antitone R j (Nat.zero_le m)
  let Y:(M 0).level N₀:=⟨connectedComponentIn ((M 0).pre N₀ i) z,⟨i,z,hSub i hz,rfl⟩⟩
  have hYov:(M 0).over Y=i:=((M 0).actual_over_iff hd Y i).2 ((M 0).actual_iterate_component_onto hd N₀ i z (hSub i hz))
  refine ⟨Y,hYov.trans hOv.symm,?_⟩
  intro x hx
  have hxW:x∈W.val:=by
    have he:=actual_pseudo_refinement_component_intersection hd hSub N₀ i hz
    rw [hW,←he]
    exact ⟨hx.1,core_mem R m i (hYov ▸ hx.2)⟩
  apply Subtype.ext
  change connectedComponentIn ((M m).pre N₀ ((M 0).over Y)) x=W.val
  rw [hYov,hW]
  exact (connectedComponentIn_eq (hW ▸ hxW)).symm

include R hd in
/-- Uniform genuine source cutoff over ALL original finite inverse
disks. No uniform constant in period is asserted or needed: the
physical contours can be chosen after this finite configuration is
fixed. The actual preimage partition has no omitted components. -/
theorem actual_pseudo_uniform_refined_source_cutoff [Fintype ((M 0).level N₀)]
    (O:(M 0).level N₀→Set ℂ)(hO:∀Y,IsOpen (O Y))(hKO:∀Y,pseudoOriginalCore Y⊆O Y):
    ∃m₀,∀m≥m₀,∀W:(M m).level N₀,∃Y:(M 0).level N₀,(M 0).over Y=(M m).over W∧closure W.val⊆O Y:=by
  have hNon(Y:(M 0).level N₀):(pseudoOriginalCore Y).Nonempty:=(actual_pseudo_original_inverse_core R hd Y).2.2.2.1.nonempty
  choose x hx using hNon
  choose m₀ hm₀ using fun Y:(M 0).level N₀=>actual_pseudo_refined_disk_eventually_inside R hd Y (x Y) (hx Y) (hO Y) (hKO Y)
  let n:=∑Y,m₀ Y
  refine ⟨n,?_⟩
  intro m hm W
  obtain ⟨Y,hY,hW⟩:=actual_pseudo_refined_disk_has_old_core R hd m W
  have hn:m₀ Y≤n:=Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ Y)
  exact ⟨Y,hY,(hW (x Y) (hx Y)) ▸ hm₀ Y m (hn.trans hm)⟩


theorem actual_pseudo_refined_end_degree (m:ℕ)(W:(M m).level N₀)(Y:(M 0).level N₀)
    (hY:(M 0).over Y=(M m).over W)(hSame:∀x (hx:x∈pseudoOriginalCore Y),pseudoRefinedDisk R Y x hx m=W):
    ((M m).actualTower hd).deg d N₀ W=((M 0).actualTower hd).deg d N₀ Y:=by
  obtain ⟨x,hx⟩:=((actual_pseudo_original_inverse_core R hd Y).2.2.2.1).nonempty
  let i:=(M 0).over Y
  have hX0:x∈(M 0).pre N₀ i:=(M 0).Ksub i hx.2
  have hXm:x∈(M m).pre N₀ i:=core_mem R m i hx.2
  have hSub:∀j,(M m).B j⊆(M 0).B j:=fun j=>B_antitone R j (Nat.zero_le m)
  have hCV:(actualPseudoValues (criticalIter d c∘φ) N₀).Finite:=(Set.finite_Icc 1 N₀).image _
  obtain ⟨y,hy,hReg⟩:=((M 0).Kconn i).isPreconnected.infinite_of_nontrivial (R.core_nontriv i) |>.exists_notMem_finite hCV
  have hyM:y∈(M m).B i:=core_mem R m i hy
  have he:=actual_pseudo_refinement_degree hd hSub N₀ i hXm hyM hReg
  have hW:⟨connectedComponentIn ((M m).pre N₀ i) x,⟨i,x,hXm,rfl⟩⟩=W:=hSame x hx
  have hYeq:(⟨connectedComponentIn ((M 0).pre N₀ i) x,⟨i,x,hX0,rfl⟩⟩:(M 0).level N₀)=Y:=by
    obtain ⟨j,z,hz,hYZ⟩:=Y.property
    have hij:i=j:=((M 0).actual_over_iff hd Y j).2 (by rw [hYZ];exact (M 0).actual_iterate_component_onto hd N₀ j z hz)
    apply Subtype.ext
    change connectedComponentIn ((M 0).pre N₀ i) x=Y.val
    rw [hij,hYZ]
    exact (connectedComponentIn_eq (show x∈connectedComponentIn ((M 0).pre N₀ j) z from hYZ ▸ hx.1)).symm
  rwa [hW,hYeq] at he

/-- The original disk whose compact core anchors a refined disk is
unique. Both original and new contours are literal true components. -/
theorem actual_pseudo_refined_end_anchor (m:ℕ)(W:(M m).level N₀):
    ∃Y:(M 0).level N₀,(M 0).over Y=(M m).over W∧
      (∀x (hx:x∈pseudoOriginalCore Y),pseudoRefinedDisk R Y x hx m=W)∧
      ((M m).actualTower hd).deg d N₀ W=((M 0).actualTower hd).deg d N₀ Y:=by
  obtain ⟨Y,hY,hS⟩:=actual_pseudo_refined_disk_has_old_core R hd m W
  exact ⟨Y,hY,hS,actual_pseudo_refined_end_degree R hd m W Y hY hS⟩

include R in
/-- Uniform physical neighborhoods of original inverse compact
ends, then genuine shared sufficiently thin contour. The same
fine disk has the same exact local degree as its original core. -/
theorem actual_pseudo_uniform_refined_end_with_degree [Fintype ((M 0).level N₀)]
    (O:(M 0).level N₀→Set ℂ)(hO:∀Y,IsOpen (O Y))(hKO:∀Y,pseudoOriginalCore Y⊆O Y):
    ∃m₀,∀m≥m₀,∀W:(M m).level N₀,∃Y:(M 0).level N₀,(M 0).over Y=(M m).over W∧closure W.val⊆O Y∧
      ((M m).actualTower hd).deg d N₀ W=((M 0).actualTower hd).deg d N₀ Y:=by
  have hNon(Y:(M 0).level N₀):(pseudoOriginalCore Y).Nonempty:=(actual_pseudo_original_inverse_core R hd Y).2.2.2.1.nonempty
  choose x hx using hNon
  choose m₀ hm₀ using fun Y:(M 0).level N₀=>actual_pseudo_refined_disk_eventually_inside R hd Y (x Y) (hx Y) (hO Y) (hKO Y)
  let q:=∑Y,m₀ Y
  refine ⟨q,?_⟩
  intro m hm W
  obtain ⟨Y,hY,hS,hD⟩:=actual_pseudo_refined_end_anchor R hd m W
  have hn:m₀ Y≤q:=Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ Y)
  exact ⟨Y,hY,(hS (x Y) (hx Y)) ▸ hm₀ Y m (hn.trans hm),hD⟩


end GeneralMultibrot.ActualPrimitivePseudoUniformCoreCutoff
