/- Construct the marked low radius system for the exact original
physical old and refined finite obstacle families. The designated
sewn compact cap is contained in its actual holomorphic physical
neighborhood. The clamping homotopy stays in that same neighborhood. -/
module
public import GeneralMultibrot.ActualDLFiniteOldHoleClamp
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualDLOldHoleClamp GeneralMultibrot.ActualDLFiniteOldHoleClamp
open GeneralMultibrot.ActualPrimitiveCycleNeighborhoods
namespace GeneralMultibrot.ActualDLGlobalOldHoleClamp
set_option maxHeartbeats 2400000

theorem actual_global_old_hole_clamp {p:ℕ}{V L O:Set ℂ}{K:Fin p→Set ℂ}
    (hV:IsOpen V)(hL:L⊆⋃i,K i)
    (hK:∀i,IsCompact (K i))(hKc:∀i,IsPreconnected (K i))
    (hKf:∀i,IsPreconnected (K i)ᶜ)(hKn:∀i,(K i).Nontrivial)
    (hKV:∀i,K i⊆V)(hKDis:Pairwise fun i j=>Disjoint (K i) (K j))
    (hMeet:∀i,(K i∩L).Nonempty)(i₀:Fin p)(hO:IsOpen O)(hKO:K i₀⊆O):
    ∃C:OldClamp V L K,closure (C.D i₀)⊆O:=by
  classical
  obtain ⟨W,hWo,_,_,_,hKW,hWV,hWD⟩:=actual_disjoint_full_neighborhoods hV hK hKc hKf hKn hKV (fun i j h=>hKDis h)
  let W':Fin p→Set ℂ:=fun i=>W i∩(if i=i₀ then O else univ)
  have hW'o(i:Fin p):IsOpen (W' i):=(hWo i).inter (by split_ifs;exact hO;exact isOpen_univ)
  have hKW'(i:Fin p):K i⊆W' i:=by
    intro z hz
    refine ⟨hKW i hz,?_⟩
    split_ifs with he
    · exact hKO (he ▸ hz)
    · trivial
  have hW'D:Pairwise fun i j=>Disjoint (W' i) (W' j):=fun i j h=>(hWD i j h).mono inter_subset_left inter_subset_left
  choose φ θ E using fun i=>exterior_pair_exists (hK i) (hKc i) (hKf i) (hKn i)
  have hr(i:Fin p):∃r:ℝ,1<r∧closure (roundInside (K i) (θ i) r)⊆W' i:=by
    obtain ⟨s,hs,hLo⟩:=(E i).low (hW'o i) (hKW' i)
    let r:ℝ:=(1+Real.exp s)/2
    have hsE:1<Real.exp s:=Real.one_lt_exp_iff.2 hs
    have hr1:1<r:=by dsimp[r];linarith
    have hrE:r<Real.exp s:=by dsimp[r];linarith
    refine ⟨r,hr1,?_⟩
    rw[(actual_round_disk_jordan (hK i) (hKc i) (hKn i).nonempty (E i) hr1).2.2.1]
    intro z hz
    by_cases h:z∈K i
    · exact hKW' i h
    · have ht:‖θ i z‖≤r:=by simpa [closedOrdinaryDisk,ordinaryNorm,h] using hz
      rw[←(E i).right z h]
      exact hLo _ ((E i).theta_maps h) (ht.trans_lt hrE)
  choose R hR hRW using hr
  choose a ha using hMeet
  obtain ⟨C,hC⟩:=actual_finite_old_hole_clamp hL hK hKc a ha φ θ E R hR
    (fun i=>(hRW i).trans (inter_subset_left.trans (hWV i)))
    (fun i j h=>(hW'D h).mono (hRW i) (hRW j))
  refine ⟨C,?_⟩
  rw[hC]
  exact (hRW i₀).trans (show W' i₀⊆O by dsimp[W'];simp)

end GeneralMultibrot.ActualDLGlobalOldHoleClamp
