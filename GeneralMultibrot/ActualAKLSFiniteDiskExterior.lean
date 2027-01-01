/- Exterior of finitely many disjoint physical closed disks is
connected and every actual boundary contour is approached from
that common exterior. Janiszewski is used for the actual compact
full disk images, not abstract graph sides. -/
module
public import GeneralMultibrot.ActualAKLSContactContourNesting

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open TauCeti GeneralMultibrot.ActualAKLSContactContourNesting
namespace GeneralMultibrot.ActualAKLSFiniteDiskExterior
set_option maxHeartbeats 4500000

theorem actual_finite_disjoint_full_complement {ι:Type*}
    (S:Finset ι)(D:ι→Set ℂ)(hC:∀i∈S,IsCompact (D i))
    (hFull:∀i∈S,IsPreconnected (D i)ᶜ)
    (hDis:∀i∈S,∀j∈S,i≠j→Disjoint (D i) (D j)):
    IsPreconnected (⋃i∈S,D i)ᶜ:=by
  classical
  induction S using Finset.induction_on with
  | empty=>simpa using (isPreconnected_univ:IsPreconnected (Set.univ:Set ℂ))
  | @insert i S hi ih=>
    have hSub:∀j∈S,j∈insert i S:=fun j hj=>Finset.mem_insert_of_mem hj
    have hUnion:IsCompact (⋃j∈S,D j):=S.isCompact_biUnion (fun j hj=>hC j (hSub j hj))
    have hDis':Disjoint (D i) (⋃j∈S,D j):=by
      apply disjoint_left.2
      intro z hz hU
      obtain ⟨j,hj⟩:=mem_iUnion.1 hU
      obtain ⟨hjS,hzD⟩:=mem_iUnion.1 hj
      exact disjoint_left.1 (hDis i (Finset.mem_insert_self _ _) j (hSub j hjS)
        (fun he=>hi (he.symm ▸ hjS))) hz hzD
    have hPrev:IsPreconnected (⋃j∈S,D j)ᶜ:=ih (fun j hj=>hC j (hSub j hj))
      (fun j hj=>hFull j (hSub j hj)) (fun j hj l hl=>hDis j (hSub j hj) l (hSub l hl))
    have hNow:=hFull i (Finset.mem_insert_self _ _)
    have hI:IsCompact (D i):=hC i (Finset.mem_insert_self _ _)
    rw [Finset.set_biUnion_insert]
    let V:=(D i∪⋃j∈S,D j)ᶜ
    by_cases hn:V.Nonempty
    · obtain ⟨x,hx⟩:=hn
      have hXV:V⊆connectedComponentIn V x:=by
        intro y hy
        have hX:x∈(D i)ᶜ∧x∈(⋃j∈S,D j)ᶜ:=by simpa [V] using hx
        have hY:y∈(D i)ᶜ∧y∈(⋃j∈S,D j)ᶜ:=by simpa [V] using hy
        exact janiszewski hI.isClosed hUnion.isClosed hI.isBounded hUnion.isBounded
          (by rw [disjoint_iff_inter_eq_empty.1 hDis'];exact isPreconnected_empty)
          (hNow.subset_connectedComponentIn hX.1 subset_rfl hY.1)
          (hPrev.subset_connectedComponentIn hX.2 subset_rfl hY.2)
      change IsPreconnected V
      rw [subset_antisymm hXV (connectedComponentIn_subset _ _)]
      exact isPreconnected_connectedComponentIn
    · change IsPreconnected V
      rw [not_nonempty_iff_eq_empty.1 hn]
      exact isPreconnected_empty

theorem actual_finite_disk_exterior {ι:Type*}[Fintype ι]
    (A:ι→ℂ≃ₜℂ)(hDis:Pairwise (fun i j=>Disjoint (closedDisk (A i)) (closedDisk (A j)))):
    let X:=(⋃i,closedDisk (A i))ᶜ
    IsOpen X∧IsConnected X∧¬IsBounded X∧∀i,contour (A i)⊆closure X:=by
  let C:=⋃i,closedDisk (A i)
  let X:=Cᶜ
  have hK(i:ι):IsCompact (closedDisk (A i)):=(isCompact_closedBall _ _).image (A i).continuous
  have hC:IsCompact C:=isCompact_iUnion hK
  have hXo:IsOpen X:=hC.isClosed.isOpen_compl
  have hFull(i:ι):IsPreconnected (closedDisk (A i))ᶜ:=by
    change IsPreconnected ((A i) '' closedBall (0:ℂ) 1)ᶜ
    rw [←(A i).image_compl]
    exact (TauCeti.isPathConnected_compl_closedBall (by simp [Complex.rank_real_complex]) (0:ℂ) 1).isConnected.isPreconnected.image _ (A i).continuous.continuousOn
  have hPre:IsPreconnected X:=by
    have h:=actual_finite_disjoint_full_complement Finset.univ (fun i=>closedDisk (A i))
      (fun i _=>hK i) (fun i _=>hFull i) (fun i _ j _ h=>hDis h)
    simpa [X,C] using h
  have hUb:¬IsBounded X:=fun he=>NormedSpace.unbounded_univ ℝ ℂ
    (by rw [←union_compl_self C];exact hC.isBounded.union he)
  have hXn:X.Nonempty:=by
    by_contra hn;exact hUb (not_nonempty_iff_eq_empty.1 hn ▸ isBounded_empty)
  refine ⟨hXo,⟨hXn,hPre⟩,hUb,?_⟩
  intro i z hz
  let E:=⋃j: {j:ι // j≠i},closedDisk (A j.1)
  have hE:IsCompact E:=isCompact_iUnion (fun j=>hK j.1)
  have hzE:z∉E:=by
    intro he
    obtain ⟨j,hj⟩:=mem_iUnion.1 he
    have hzi:z∈closedDisk (A i):=by
      change z∈A i '' sphere (0:ℂ) 1 at hz
      exact image_mono sphere_subset_closedBall hz
    exact disjoint_left.1 (hDis j.2) hj hzi
  have hApproach:z∈closure ((closedDisk (A i))ᶜ):=by
    change z∈A i '' sphere (0:ℂ) 1 at hz
    rw [closure_compl]
    change z∉interior ((A i) '' closedBall (0:ℂ) 1)
    rw [←(A i).image_interior,interior_closedBall _ one_ne_zero]
    obtain ⟨p,hp,rfl⟩:=hz
    rintro ⟨w,hw,he⟩
    have hw':w=p:=(A i).injective he
    exact (not_lt_of_ge (mem_sphere_zero_iff_norm.1 hp).ge) (mem_ball_zero_iff.1 (hw' ▸ hw))
  have hLoc:z∈closure ((closedDisk (A i))ᶜ∩Eᶜ):=
    hE.isClosed.isOpen_compl.closure_inter ⟨hApproach,hzE⟩
  apply closure_mono _ hLoc
  intro p hp hpC
  obtain ⟨j,hj⟩:=mem_iUnion.1 hpC
  by_cases h:j=i
  · exact hp.1 (h ▸ hj)
  · exact hp.2 (mem_iUnion.2 ⟨⟨j,h⟩,hj⟩)

end GeneralMultibrot.ActualAKLSFiniteDiskExterior
