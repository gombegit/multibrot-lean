/- Actual simultaneous centered compact-collapse family for prescribed
disjoint full compact continua and arbitrary open buffers. All closed
physical hosts are truly disjoint; the chosen marks are the literal
phase orbit points. Reconstructed proof draft, kernel check pending. -/
module
public import GeneralMultibrot.ActualPrimitiveRoundCollapseData
public import GeneralMultibrot.ActualPrimitiveRelativeFiniteCollapse
public import GeneralMultibrot.CanonicalFanNeighborhood
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualPrimitiveRoundHost
open GeneralMultibrot.ActualPrimitiveLocalCollapse
open GeneralMultibrot.ActualPrimitiveRoundCollapseData
open GeneralMultibrot.ActualPrimitiveRelativeFiniteCollapse
namespace GeneralMultibrot.ActualPrimitiveRelativeFamilyBuild
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

/-- Every finite family of actual full compact phases can be collapsed
in simultaneously disjoint closed Jordan hosts, inside prescribed
open buffers and with literal prechosen marked value. -/
theorem actual_relative_collapse_family {n:ℕ}(K O:Fin n→Set ℂ)(x:Fin n→ℂ)
    (hK:∀i,IsCompact (K i))(hC:∀i,IsPreconnected (K i))
    (hFull:∀i,IsPreconnected (K i)ᶜ)(hN:∀i,(K i).Nontrivial)
    (hDis:Pairwise (Disjoint on K))(hO:∀i,IsOpen (O i))
    (hKO:∀i,K i⊆O i)(hx:∀i,x i∈K i):
    ∃U:Fin n→Set ℂ,∃F:Family U K,
      (∀i,closure (U i)⊆O i)∧(∀i,F.mark i=x i):=by
  have hs (i j:Fin n):∃A B:Set ℂ,IsOpen A∧IsOpen B∧K i⊆A∧K j⊆B∧
      (i≠j→Disjoint A B):=by
    by_cases he:i=j
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,subset_univ _,subset_univ _,
        fun hn=>False.elim (hn he)⟩
    · obtain ⟨A,B,hA,hB,hA',hB',hAB⟩:=normal_separation (hK i).isClosed (hK j).isClosed (hDis he)
      exact ⟨A,B,hA,hB,hA',hB',fun _=>hAB⟩
  choose A B hA hB hA' hB' hAB using hs
  let V(i:Fin n):Set ℂ:=O i∩((⋂j,A i j)∩(⋂j,B j i))
  have hV(i:Fin n):IsOpen (V i):=(hO i).inter
    ((isOpen_iInter_of_finite (hA i)).inter (isOpen_iInter_of_finite (fun j=>hB j i)))
  have hKV(i:Fin n):K i⊆V i:=fun z hz=>⟨hKO i hz,mem_iInter.2 (fun j=>hA' i j hz),mem_iInter.2 (fun j=>hB' j i hz)⟩
  have hVD:Pairwise (Disjoint on V):=by
    intro i j hij
    exact (hAB i j hij).mono (fun z hz=>mem_iInter.1 hz.2.1 j) (fun z hz=>mem_iInter.1 hz.2.2 i)
  have hOne(i:Fin n):∃U:Set ℂ,∃D:Data U (K i),closure U⊆V i∧D.x=x i:=by
    obtain ⟨φ,θ,E⟩:=exterior_pair_exists (hK i) (hC i) (hFull i) (hN i)
    obtain ⟨ρ,hρ,hLow⟩:=E.low (hV i) (hKV i)
    let r:ℝ:=(1+Real.exp ρ)/2
    have hExp:1<Real.exp ρ:=Real.one_lt_exp_iff.2 hρ
    have hr:1<r:=by dsimp[r];linarith
    have hr':r<Real.exp ρ:=by dsimp[r];linarith
    obtain ⟨D,hD⟩:=actual_round_collapse_data (hK i) (hC i) (hN i).nonempty E hr (hx i)
    refine ⟨roundInside (K i) θ r,D,?_,hD⟩
    rw[(actual_round_disk_jordan (hK i) (hN i).nonempty E hr).2.2.1]
    intro z hz
    by_cases h:z∈K i
    · exact hKV i h
    · have hN':‖θ z‖≤r:=by
        change radius (K i) θ z≤r at hz
        rwa[radius,if_neg h] at hz
      have he:=hLow (θ z) (E.theta_maps h) (hN'.trans_lt hr')
      rwa[E.right z h] at he
  choose U D hU hX using hOne
  let F:Family U K:=⟨D,fun i j h=>(hVD h).mono (hU i) (hU j)⟩
  exact ⟨U,F,fun i=>(hU i).trans inter_subset_left,hX⟩

end GeneralMultibrot.ActualPrimitiveRelativeFamilyBuild
