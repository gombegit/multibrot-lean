/-
Private general-degree Multibrot. Closed excluded sides of a genuine
degree-d raw strip are pairwise disjoint, and their intersections with
the actual connected filled Julia set are connected. These are the
exact finite-sector facts needed by AL6.5; no local connectivity.
-/
module
public import GeneralMultibrot.ActualPhaseABushNoBypass
public import GeneralMultibrot.ActualJuliaConnectivity
public import Mathlib.Topology.Connected.Clopen

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualFixedSectorComplements GeneralMultibrot.ActualHybridAttachmentInjection
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualInverseSectorEveryVertex
noncomputable section
namespace GeneralMultibrot.ActualExcludedClosedPieces
set_option maxHeartbeats 1700000

/-- A finite disjoint closed cover of a nonempty preconnected set
contains that set in one member. This is the exact connected angular
interval argument, not a selection of one arbitrary sample. -/
theorem finite_disjoint_closed_cover_one {ι E:Type*} [Finite ι] [TopologicalSpace E]
    {D:ι→Set E} (hClosed:∀i,IsClosed (D i)) (hDis:Pairwise (fun i j=>Disjoint (D i) (D j)))
    {R:Set E} (hR:IsPreconnected R) (hNe:R.Nonempty) (hCov:R⊆⋃i,D i) :
    ∃i,R⊆D i := by
  classical
  obtain ⟨x,hx⟩:=hNe
  obtain ⟨i,hi⟩:=mem_iUnion.1 (hCov hx)
  let E':=⋃j∈({i}:Set ι)ᶜ,D j
  have hE':IsClosed E':=(Set.toFinite _).isClosed_biUnion fun j _=>hClosed j
  have hCover:R⊆D i∪E':=by
    intro z hz
    obtain ⟨j,hj⟩:=mem_iUnion.1 (hCov hz)
    by_cases he:j=i
    · exact Or.inl (he ▸ hj)
    · exact Or.inr (mem_iUnion₂.2 ⟨j,he,hj⟩)
  have hDis':Disjoint (D i) E':=by
    refine disjoint_left.2 ?_
    intro z hz he
    obtain ⟨j,hj,hzj⟩:=mem_iUnion₂.1 he
    exact disjoint_left.1 (hDis (Ne.symm hj)) hz hzj
  have hChoice: R⊆D i∨R⊆E':=(isPreconnected_iff_subset_of_disjoint_closed.1 hR)
    (D i) E' (hClosed i) hE' hCover (by rw [hDis'.inter_eq,inter_empty])
  exact ⟨i,hChoice.resolve_right (fun he=>disjoint_left.1 hDis' hi (he hx))⟩

/-- Two closed pieces with singleton intersection, whose union is
preconnected, are individually preconnected. -/
theorem closed_piece_connected_of_singleton_glue {E:Type*} [TopologicalSpace E]
    {U V:Set E} {p:E} (hU:IsClosed U) (hV:IsClosed V) (hUnion:IsPreconnected (U∪V))
    (hBoth:U∩V={p}) :IsPreconnected V := by
  apply (isPreconnected_iff_subset_of_disjoint_closed).2
  intro A B hA hB hCover hDis
  have hp:p∈U∩V:=by rw [hBoth];exact rfl
  have hpCov:=hCover hp.2
  rcases hpCov with hpA|hpB
  · have hCover':U∪V⊆(U∪(V∩A))∪(V∩B):=by
      rintro z (hz|hz)
      · exact Or.inl (Or.inl hz)
      · exact (hCover hz).elim (fun h=>Or.inl (Or.inr ⟨hz,h⟩)) (fun h=>Or.inr ⟨hz,h⟩)
    have hDis':Disjoint (U∪(V∩A)) (V∩B):=by
      refine disjoint_left.2 ?_
      rintro z (hz|hz) hz'
      · have ez:z∈({p}:Set E):=hBoth ▸ (show z∈U∩V from ⟨hz,hz'.1⟩)
        have e:p∈V∩(A∩B):=⟨hp.2,hpA,(mem_singleton_iff.1 ez) ▸ hz'.2⟩
        rw [hDis] at e;exact e
      · have e:z∈V∩(A∩B):=⟨hz.1,hz.2,hz'.2⟩
        rw [hDis] at e;exact e
    have e:U∪V⊆U∪(V∩A)∨U∪V⊆V∩B:=(isPreconnected_iff_subset_of_disjoint_closed.1 hUnion) _
      _ (hU.union (hV.inter hA)) (hV.inter hB) hCover' (by rw [hDis'.inter_eq,inter_empty])
    have e':U∪V⊆U∪(V∩A):=e.resolve_right (fun h=>disjoint_left.1 hDis' (Or.inl hp.1) (h (Or.inl hp.1)))
    left
    intro z hz
    rcases e' (Or.inr hz) with h|h
    · have ez:z∈({p}:Set E):=hBoth ▸ (show z∈U∩V from ⟨h,hz⟩)
      exact (mem_singleton_iff.1 ez).symm ▸ hpA
    · exact h.2
  · have hCover':U∪V⊆(U∪(V∩B))∪(V∩A):=by
      rintro z (hz|hz)
      · exact Or.inl (Or.inl hz)
      · exact (hCover hz).elim (fun h=>Or.inr ⟨hz,h⟩) (fun h=>Or.inl (Or.inr ⟨hz,h⟩))
    have hDis':Disjoint (U∪(V∩B)) (V∩A):=by
      refine disjoint_left.2 ?_
      rintro z (hz|hz) hz'
      · have ez:z∈({p}:Set E):=hBoth ▸ (show z∈U∩V from ⟨hz,hz'.1⟩)
        have e:p∈V∩(A∩B):=⟨hp.2,(mem_singleton_iff.1 ez) ▸ hz'.2,hpB⟩
        rw [hDis] at e;exact e
      · have e:z∈V∩(A∩B):=⟨hz.1,hz'.2,hz.2⟩
        rw [hDis] at e;exact e
    have e:U∪V⊆U∪(V∩B)∨U∪V⊆V∩A:=(isPreconnected_iff_subset_of_disjoint_closed.1 hUnion) _
      _ (hU.union (hV.inter hB)) (hV.inter hA) hCover' (by rw [hDis'.inter_eq,inter_empty])
    have e':U∪V⊆U∪(V∩B):=e.resolve_right (fun h=>disjoint_left.1 hDis' (Or.inl hp.1) (h (Or.inl hp.1)))
    right
    intro z hz
    rcases e' (Or.inr hz) with h|h
    · have ez:z∈({p}:Set E):=hBoth ▸ (show z∈U∩V from ⟨h,hz⟩)
      exact (mem_singleton_iff.1 ez).symm ▸ hpB
    · exact h.2

/-- The closed exterior excluded side of a single actual ray pair
intersects the genuine filled Julia set in a connected continuum. -/
theorem actual_excluded_closed_piece_connected {d:ℕ} (hd:2≤d) {c b:ℂ}
    (hc:c∈multibrotSet d) {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hA:A∈landingAngles d hd c b) (hB:B∈landingAngles d hd c b) :
    IsPreconnected (filledJuliaSet d c∩(inside hd c b A B)ᶜ) := by
  let K:=filledJuliaSet d c
  let G:=cut hd c b A B
  let U:=inside hd c b A B
  let W:=outside hd c b A B
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by simp only [physicalStrip_eq_angle_ray];exact hB
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  obtain ⟨hUo,hWo,hDis,hCov,_,_⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hP:K∩closure U ∪ K∩Uᶜ=K:=by
    ext z;constructor
    · exact fun h=>h.elim (fun e=>e.1) (fun e=>e.1)
    · intro hz
      by_cases hu:z∈U
      · exact Or.inl ⟨hz,subset_closure hu⟩
      · exact Or.inr ⟨hz,hu⟩
  have hBoth:(K∩closure U)∩(K∩Uᶜ)={b}:=by
    ext z
    constructor
    · rintro ⟨⟨hz,hzCl⟩,⟨_,hnU⟩⟩
      rcases CutTopology.closure_comp hLine.1 _ hzCl with hzU|hzG
      · exact (hnU hzU).elim
      · exact hLine.2 ▸ (show z∈K∩G from ⟨hz,hzG⟩)
    · intro hz
      have e:z=b:=hz
      subst z
      have hbK:b∈K∩G:=hLine.2.symm ▸ (show b∈({b}:Set ℂ) from rfl)
      have hbCl:b∈closure U:=pair_landing_in_sector_closure hd hc hAB hB1 hA hB
      exact ⟨⟨hbK.1,hbCl⟩,⟨hbK.1,fun he=>connectedComponentIn_subset _ _ he hbK.2⟩⟩
  have hKc:IsClosed K:=isClosed_filledJuliaSet hd c
  have hConn:IsPreconnected (K∩closure U ∪ K∩Uᶜ):=hP.symm ▸ (connected_filledJulia_and_boundary hd hc).1.isPreconnected
  exact closed_piece_connected_of_singleton_glue (hKc.inter isClosed_closure) (hKc.inter hUo.isClosed_compl) hConn hBoth

/-- Closed excluded sides in an actual raw strip remain pairwise
disjoint. Their boundaries are distinct genuine landed stars; any
closed-side intersection outside these boundaries would contradict
the already verified open excluded-side separation. -/
theorem actual_raw_closed_excluded_disjoint {d m:ℕ} (hd:2≤d) {c y:ℂ}
    (hc:c∈multibrotSet d) {A B H:ℝ} {C W:Set ℂ} (M:MarkedStrip hd c m y A B H C W) :
    Pairwise (fun i j:Fin d=>Disjoint (inside hd c (M.x i) (M.L i) (M.R i))ᶜ
      (inside hd c (M.x j) (M.L j) (M.R j))ᶜ) := by
  let U:=fun i:Fin d=>inside hd c (M.x i) (M.L i) (M.R i)
  let V:=fun i:Fin d=>outside hd c (M.x i) (M.L i) (M.R i)
  let G:=fun i:Fin d=>cut hd c (M.x i) (M.L i) (M.R i)
  have hG(i:Fin d):IsClosed (G i):=by
    have h:=M.pair_gap i
    exact (actual_closed_pair_line hd hc
      (by simp only [physicalStrip_eq_angle_ray];exact h.1.1)
      (by simp only [physicalStrip_eq_angle_ray];exact h.1.2.1)).1
  have hVo(i:Fin d):IsOpen (V i):=(hG i).isOpen_compl.connectedComponentIn
  have hCl(i:Fin d):(U i)ᶜ=closure (V i):=by
    have h:=M.pair_gap i
    have hA1:(M.L i)+1∈landingAngles d hd c (M.x i):=by simpa using landingAngles_add_int h.1.1 1
    have e:=opposite_sector_compl_closure hd hc h.2 (by linarith [h.1.2.2.1]:M.L i+1<M.R i+1) h.1.2.1 hA1
    change inside hd c (M.x i) (M.L i+1) (M.R i+1)=(closure (inside hd c (M.x i) (M.R i) (M.L i+1)))ᶜ at e
    rw [show (M.L i)+1=M.L i+(1:ℤ) by norm_num] at e
    have e1:inside hd c (M.x i) (M.L i+1) (M.R i+1)=U i:=by simpa using inside_shift hd c (M.x i) (M.L i) (M.R i) 1
    have e2:inside hd c (M.x i) (M.R i) (M.L i+1)=V i:=inside_swap hd c (M.x i) (M.L i) (M.R i)
    have e':U i=(closure (V i))ᶜ:=by
      simpa only [Int.cast_one,e1,e2] using e
    rw [e',compl_compl]
  have hGD:Pairwise (fun i j=>Disjoint (G i) (G j)):=by
    intro i j hij
    have hI:=M.pair_gap i
    have hJ:=M.pair_gap j
    exact (star_disjoint hd hc (fun he=>hij (M.injective_x he))).mono
      (union_subset (ray_sub_star hd hI.1.1) (ray_sub_star hd hI.1.2.1))
      (union_subset (ray_sub_star hd hJ.1.1) (ray_sub_star hd hJ.1.2.1))
  intro i j hij
  change Disjoint (U i)ᶜ (U j)ᶜ
  rw [hCl i,hCl j]
  refine disjoint_left.2 ?_
  intro z hzI hzJ
  have hNot (r s:Fin d) (hne:r≠s) (hzr:z∈closure (V r)) :z∉V s:=by
    intro hzs
    obtain ⟨w,hw⟩:=mem_closure_iff_nhds.1 hzr (V s) ((hVo s).mem_nhds hzs)
    exact disjoint_left.1 (M.disjoint_excluded hne) hw.2 hw.1
  have hzGi:z∈G i:=(CutTopology.closure_comp (hG i) _ hzI).resolve_left (hNot j i (Ne.symm hij) hzJ)
  have hzGj:z∈G j:=(CutTopology.closure_comp (hG j) _ hzJ).resolve_left (hNot i j hij hzI)
  exact disjoint_left.1 (hGD hij) hzGi hzGj

end GeneralMultibrot.ActualExcludedClosedPieces
