/- Canonical enlarged primary source in the actual corrected plane;
the only outer containment is the true corrected inverse-host
inclusion. No Green identity and no original connected parameter. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoThinSourceHoles
public import GeneralMultibrot.ActualPrimitiveCycleIndex
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualPrimitivePseudoMarkedTower
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualPrimitivePseudoEnlargedPrimary
set_option autoImplicit false
set_option maxHeartbeats 3300000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M M':PseudoMarked d p c φ}
local notation "N₀"=>τ*p
local notation "F₀"=>(criticalIter d c∘φ)^[N₀]

theorem actual_pseudo_enlarged_primary (O:Outer M')(hd:2≤d)
    (hO:F₀⁻¹'O.U⊆O.U)
    (hK:∀i:ZMod p,M.K i=M'.K i)
    (hB:∀i:ZMod p,closure (M.B i)⊆M'.B i)
    (i:ZMod p):
    let U:=M'.primary N₀ i
    closure (M.primary N₀ i)⊆U∧IsOpen U∧IsSimplyConnected U∧IsBounded U∧
      M.K i⊆U∧
      U\M.K i⊆physicalDomain O.U (fun j:Fin p=>M.K (ZMod.finEquiv p j)):=by
  intro U
  have hN:((N₀:ℕ):ZMod p)=0:=by push_cast;simp
  have hOld:MapsTo F₀ (M.primary N₀ i) (M.B i):=by
    have h:=M.primary_pre N₀ i
    rw [hN,add_zero] at h
    exact h
  have hCore:M.K i⊆U:=by rw [hK i];exact M'.core_primary N₀ i
  have hPre:closure (M.primary N₀ i)⊆M'.pre N₀ (i+(N₀:ZMod p)):=by
    have hh:closure (M.primary N₀ i)⊆M'.pre N₀ i:=fun z hz=>hB i ((hOld.closure (iterate_proper (c:=c) (φ:=φ) hd N₀).continuous) hz)
    simpa [hN,Nat.cast_mul] using hh
  have hNewPoint:M'.point i∈closure (M.primary N₀ i):=
    subset_closure (M.core_primary N₀ i ((hK i).symm ▸ M'.point_mem i))
  have hPrc:IsPreconnected (M.primary N₀ i):=isPreconnected_connectedComponentIn
  have hCl:closure (M.primary N₀ i)⊆U:=hPrc.closure.subset_connectedComponentIn hNewPoint (by simpa only [Nat.cast_mul] using hPre)
  let D:M'.level N₀:=⟨U,M'.primary_mem N₀ i⟩
  obtain ⟨hUo,hUb,hUf,hUc⟩:=M'.level_geometry hd N₀ D
  have hUne:U.Nonempty:=⟨M'.point i,M'.core_primary N₀ i (M'.point_mem i)⟩
  have hUfull:TauCeti.filledHull U=U:=TauCeti.filledHull_eq_self hUf (by
    intro hb
    have hB:IsBounded U:=hUb
    exact NormedSpace.unbounded_univ ℝ ℂ (by simpa only[union_compl_self] using hB.union hb))
  have hUs:=TauCeti.isSimplyConnected_of_filledHull_subset hUo ⟨hUne,hUc⟩ hUfull.le
  refine ⟨hCl,hUo,hUs,hUb,hCore,?_⟩
  have hImage:MapsTo F₀ U (M'.B i):=by have h:=M'.primary_pre N₀ i;rw [hN,add_zero] at h;exact h
  intro z hz
  constructor
  · exact hO (O.inside i (hImage hz.1))
  · intro hz'
    obtain ⟨j,hj⟩:=mem_iUnion.1 hz'
    let l:=ZMod.finEquiv p j
    by_cases hli:l=i
    · exact hz.2 (hli ▸ hj)
    · have hjK:z∈M'.K l:=(hK l) ▸ hj
      have hFj:F₀ z∈M'.B l:=by
        have h:=M'.core_pre N₀ l hjK
        simpa only [PseudoMarked.pre,mem_preimage,hN,add_zero] using h
      exact disjoint_left.1 (M'.Bdisj hli) hFj (hImage hz.1)

end GeneralMultibrot.ActualPrimitivePseudoEnlargedPrimary
