/- A true physical thin obstacle produced as a full inverse
component is one member of the actual complete selected fine
island palette, not a newly chosen symbolic island. The two
test obstacles have distinct indices by physical disjointness. -/
module
public import GeneralMultibrot.ActualDLSewnFineIslandFamily
@[expose] public section
noncomputable section
open Set Function Topology
namespace GeneralMultibrot.ActualDLPrescribedThinIslandIndex
set_option maxHeartbeats 1300000

theorem actual_prescribed_inverse_island_index {F:ℂ→ℂ}{K:Set ℂ}{p:ℕ}{B:Fin p→Set ℂ}
    (hB:Pairwise fun i j=>Disjoint (B i) (B j))
    {ι:Type*}(Q:ι→Set ℂ)(k:ι→Fin p)
    (hAll:(⋃i,Q i)=K∩F⁻¹'(⋃j,B j))
    (hComp:∀i,∀z∈Q i,Q i=connectedComponentIn (F⁻¹'B (k i)) z)
    {E:Set ℂ}{j:Fin p}(hEn:E.Nonempty)(hEK:E⊆K)
    (hE:∀z∈E,E=connectedComponentIn (F⁻¹'B j) z):
    ∃i:ι,Q i=E∧k i=j:=by
  obtain ⟨z,hz⟩:=hEn
  have hzB:F z∈B j:=connectedComponentIn_subset (F⁻¹'B j) z (hE z hz ▸ hz)
  have hzU:z∈⋃i,Q i:=hAll.symm ▸ ⟨hEK hz,mem_iUnion.2 ⟨j,hzB⟩⟩
  obtain ⟨i,hi⟩:=mem_iUnion.1 hzU
  have hzB':F z∈B (k i):=connectedComponentIn_subset (F⁻¹'B (k i)) z (hComp i z hi ▸ hi)
  have hk:k i=j:=by
    by_contra hn
    exact disjoint_left.1 (hB hn) hzB' hzB
  have he:Q i=E:=by rw[hComp i z hi,hk,←hE z hz]
  exact ⟨i,he,hk⟩

theorem actual_two_prescribed_thin_island_indices {F:ℂ→ℂ}{K:Set ℂ}{p:ℕ}{B:Fin p→Set ℂ}
    (hB:Pairwise fun i j=>Disjoint (B i) (B j))
    {ι:Type*}(Q:ι→Set ℂ)(k:ι→Fin p)
    (hAll:(⋃i,Q i)=K∩F⁻¹'(⋃j,B j))
    (hComp:∀i,∀z∈Q i,Q i=connectedComponentIn (F⁻¹'B (k i)) z)
    (E:Fin 2→Set ℂ)(j:Fin 2→Fin p)(hEn:∀i,(E i).Nonempty)(hEK:∀i,E i⊆K)
    (hE:∀i,∀z∈E i,E i=connectedComponentIn (F⁻¹'B (j i)) z)
    (hDis:Disjoint (E 0) (E 1)):
    ∃s:Fin 2→ι,s 0≠s 1∧∀i,Q (s i)=E i∧k (s i)=j i:=by
  choose s hs using fun i=>actual_prescribed_inverse_island_index hB Q k hAll hComp (hEn i) (hEK i) (hE i)
  refine ⟨s,?_ ,hs⟩
  intro he
  obtain ⟨z,hz⟩:=hEn 0
  have hEq:E 0=E 1:=by rw[←(hs 0).1,he,(hs 1).1]
  exact disjoint_left.1 hDis hz (hEq ▸ hz)

end GeneralMultibrot.ActualDLPrescribedThinIslandIndex
